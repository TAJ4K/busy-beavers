"""Reconstruct and compare the search certificates, grammars, and catalogues."""

import argparse
import os
from pathlib import Path
import re
import subprocess

from catalog import catalog, pairs


def read(path):
    return path.read_text(encoding="utf-8-sig")


def require(same, name):
    if not same:
        raise SystemExit(f"Mismatch in {name}")


def compare(checked_in, generated):
    text = read(checked_in)
    replica = read(generated)
    if text != replica:
        pos = next((i for i, (a, b) in enumerate(zip(text, replica)) if a != b),
                   min(len(text), len(replica)))
        raise SystemExit(f"Mismatch at character {pos} in {checked_in}")


def main():
    tools = Path(__file__).resolve().parent
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("--root", type=Path, default=tools.parent)
    options = args.parse_args()
    root = options.root.resolve()
    out = root / ".tools" / "reproduced"
    out.mkdir(parents=True, exist_ok=True)
    for name in ("search", "grammars"):
        exe = out / (name + (".exe" if os.name == "nt" else ""))
        subprocess.run(["rustc", "--edition=2021", "-O", "-Ccodegen-units=1",
                        "-Cdebug-assertions=yes", name + ".rs", "-o", str(exe)],
                       check=True, cwd=tools)
        log = subprocess.run([str(exe), str(out)], check=True, cwd=tools,
                             capture_output=True, encoding="utf-8")
        (out / (name + ".log")).write_text(log.stdout, encoding="utf-8")
        if log.stderr:
            print(log.stderr)
        print("\n".join(log.stdout.splitlines()[:9]))
    data = Path("BlankFour/Data")
    sources = sorted(p.relative_to(root) for p in (root / data).glob("*.lean"))
    generated = sorted(p.relative_to(out) for p in (out / data).glob("*.lean"))
    require(sources == generated, "certificate file names")
    for path in sources + [Path("BlankFour/Longer.lean")]:
        compare(root / path, out / path)
    print(f"Matched all {len(sources)} certificate sources and the longer-score list.")
    index = read(root / "BlankFour/Index.lean")
    codes = re.findall(r"0x[0-9a-f]+", index)
    require(int(codes[0], 16) == int(read(out / "mask.txt"), 16), "time mask")
    require(codes[1:] == read(out / "wild.txt").splitlines(), "exception list")
    scores = [(int(t), int(m, 16)) for t, m, *_ in
              (row.split() for row in read(out / "scores.txt").splitlines())]
    require(scores == pairs(read(root / "BlankFour/Scores.lean")), "witness list")
    for filename, expected in catalog(root):
        require(read(root / filename) == expected, filename)
    print("Matched the score mask, exceptions, witnesses and both CSV files.")


if __name__ == "__main__":
    main()
