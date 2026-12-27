"""Sequential, dependency-ordered Lean build and axiom audit. Python 3.9+."""

import argparse
import os
from pathlib import Path
import re
import subprocess
import time


def run(command, environment):
    process = subprocess.run(
        command, env=environment, capture_output=True, encoding="utf-8",
        errors="replace",
    )
    if process.stderr:
        print(process.stderr, end="", flush=True)
    if process.stdout:
        print(process.stdout, end="", flush=True)
    process.check_returncode()
    return process.stdout


def source(module):
    return Path(*module.split(".")).with_suffix(".lean")


def dependencies(module):
    with source(module).open(encoding="utf-8-sig") as stream:
        for line in stream:
            if not line.startswith("import "):
                break
            name = line.split()[1]
            if name == "BlankFour" or name.startswith("BlankFour."):
                yield name


def ordered():
    found = {}

    def visit(module):
        if module in found:
            return
        deps = list(dependencies(module))
        if module == "BlankFour.Data.Tree":
            deps.sort(key=lambda name: source(name).stat().st_size)
        for item in deps:
            visit(item)
        found[module] = deps

    visit("Audit")
    return found


def main():
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("--lean", default="lean", help="path to a Lean 4.19.0 executable")
    args.add_argument("--build-dir", type=Path, default=Path(".lake/build/lib/lean"))
    args.add_argument("--reuse", action="store_true", help="reuse local artifacts newer than inputs")
    options = args.parse_args()
    os.chdir(Path(__file__).resolve().parent)
    env = dict(os.environ, LEAN_PATH=str(options.build_dir.resolve()), LEAN_NUM_THREADS="1")
    version = run([options.lean, "--short-version"], env).strip()
    if version != "4.19.0":
        raise SystemExit("Use the Lean version from lean-toolchain (4.19.0).")
    start = time.monotonic()
    modules = ordered()
    files = {}
    for i, (module, imports) in enumerate(modules.items(), 1):
        path = source(module)
        target = options.build_dir / path.with_suffix(".olean")
        files[module] = target
        if options.reuse and module != "Audit" and target.is_file():
            inputs = [path] + [files[dep] for dep in imports]
            if all(item.stat().st_mtime_ns <= target.stat().st_mtime_ns for item in inputs):
                continue
        print(f"[{i}/{len(modules)}] {module}", flush=True)
        target.parent.mkdir(exist_ok=True, parents=True)
        before = time.monotonic()
        report = run([options.lean, "-j1", "-o", str(target), str(path)], env)
        print(f"    {time.monotonic()-before:.1f} s", flush=True)
        if "declaration uses 'sorry'" in report:
            raise SystemExit(f"Unfinished proof in {module}")
        if module == "Audit":
            checked = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", report)
            expected = path.read_text(encoding="utf-8").count("#print axioms")
            count = len(checked) + report.count("does not depend on any axioms")
            if count != expected:
                raise SystemExit(f"Expected {expected} axiom reports, received {count}")
            for line in checked:
                axioms = {a.strip() for a in line.split(",")}
                extra = axioms - {"propext", "Quot.sound", "Classical.choice"}
                if extra:
                    raise SystemExit(f"Unexpected axioms: {sorted(extra)}")
            print(f"Audited {count} declarations. Only standard Lean axioms occur.")
    print(f"Verified in {(time.monotonic()-start)/60:.1f} minutes.")


if __name__ == "__main__":
    main()
