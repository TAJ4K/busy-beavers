"""Render the packed witness tables as CSV. Uses only Python's standard library."""

import argparse
import csv
import io
from pathlib import Path
import re


HIGH = [(66345, 0xDFF1186797), (32779477, 0xF6A39BEFB7)]


def pairs(text):
    return [(int(t), int(m, 16)) for t, m in re.findall(r"\((\d+), (0x[0-9a-f]+)\)", text)]


def instructions(code):
    return [(code >> (5 * k)) & 31 for k in range(8)]


def program(code):
    cells = []
    for a in instructions(code):
        if not a:
            cells.append("---")
        else:
            assert 16 <= a < 32
            cells.append(f"{a & 1}{'LR'[(a >> 1) & 1]}{'ABCD'[(a - 16) >> 2]}")
    return "_".join("".join(cells[i:i + 2]) for i in range(0, 8, 2))


def replay(t, code):
    # An independent convenience check for scores covered by direct replay.
    # The formal proof of the two longest scores uses timed inductions.
    if t > 2566:
        assert (t, code) in HIGH
        return
    table = instructions(code)
    state = head = 0
    marks = set()
    for step in range(1, t + 1):
        a = table[2 * state + (head in marks)]
        assert a >= 16, (t, code, step, "undefined")
        if a & 1:
            marks.add(head)
        else:
            marks.discard(head)
        head += 1 if a & 2 else -1
        state = (a - 16) >> 2
        assert (not marks) == (step == t), (t, code, step, "wrong first return")


def schedule(t):
    # Same cases as BlankFour/After.lean, excluding time zero.
    if t in (171, 172, 976):
        return [t]
    if t in (199, 217, 2510, 2566):
        return [t, t + 1, t + 2]
    if t in (229, 232, 66345):
        return [t, t + 4]
    if t == 319:
        return [t, t + 7]
    return [t, t + 1]


def catalog(root):
    source = root / "BlankFour"
    scores = pairs((source / "Scores.lean").read_text(encoding="utf-8")) + HIGH
    longer = pairs((source / "Longer.lean").read_text(encoding="utf-8"))
    high = sorted([(t, m) for t, m in longer if t > 169] + HIGH)
    assert len(scores) == len(dict(scores)) == 148
    assert len(high) == 23 and set(high).issuperset((t, m) for t, m in scores if t > 169)
    for filename, rows in (("Witnesses.csv", scores), ("HighScores.csv", high)):
        text = io.StringIO()
        writer = csv.writer(text, lineterminator="\n")
        header = ["first_blank", "program", "packed_code", "working_instructions"]
        if filename == "HighScores.csv":
            header += ["labelled_tables", "all_positive_blank_times"]
        writer.writerow(header)
        for t, m in rows:
            replay(t, m)
            row = [t, program(m), f"0x{m:x}", sum(bool(a) for a in instructions(m))]
            if filename == "HighScores.csv":
                row += [12, " ".join(map(str, schedule(t)))]
            writer.writerow(row)
        yield filename, text.getvalue()


def main():
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("--check", action="store_true")
    args.add_argument("--root", type=Path, default=Path(__file__).resolve().parents[1])
    options = args.parse_args()
    for filename, data in catalog(options.root):
        path = options.root / filename
        if options.check:
            if path.read_text(encoding="utf-8") != data:
                raise SystemExit(f"Mismatch in {path}")
        else:
            path.write_bytes(data.encode("utf-8"))
        print(f"{filename}  {data.count(chr(10)) - 1} programs")


if __name__ == "__main__":
    main()
