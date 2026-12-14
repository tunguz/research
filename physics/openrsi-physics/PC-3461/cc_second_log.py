"""Check task coverage of the saved second-edge logs, independently of the ODE tests."""

from fractions import Fraction as F
from pathlib import Path

if not __debug__:
    raise RuntimeError("Assertions are required")


def sectors(left, right, reverse):
    items = []
    high = right
    while high > left:
        low = 0 if high <= F(1, 2**20) else max(left, high / 2)
        count = 32 if high >= F(1, 128) else 8
        length = (high - low) / count
        for j in range(count):
            items.append((high - (j + 1) * length, high - j * length))
        high = low
    return items[::-1] if reverse else items


def main():
    parts = {
        104: sectors(F(0), F(1, 256), True),
        8: sectors(F(1, 8192), F(1, 4096), True),
        32: sectors(F(1, 4096), F(1, 256), True),
        160: sectors(F(1, 256), F(1, 8), False),
    }
    for count, tasks in parts.items():
        assert len(tasks) == count
    assert parts[104][64:] == parts[8] + parts[32]
    completed = []
    boxes = steps = 0
    for line in Path(__file__).with_name("cc_second_replay.txt").read_text().splitlines():
        row = line.split()
        assert row[1] == "task" and row[3] == "at" and row[5] == "+/-"
        assert row[7:9] == ["pass", "boxes"] and row[10] == "steps"
        count = int(row[0].split("/")[1])
        left, right = parts[count][int(row[2])]
        # Task IDs give the exact dyadic sectors. The printed coordinates
        # use ten significant decimal digits, checked as diagnostics only.
        assert format(float((left + right) / 2), ".10g") == row[4]
        assert format(float((right - left) / 2), ".10g") == row[6]
        completed.append((left, right))
        boxes += int(row[9])
        steps += int(row[11])
    assert len(completed) == 264
    x = 0
    for left, right in sorted(completed):
        assert x == left < right
        x = right
    assert x == F(1, 8)
    print(f"PASS all {len(completed)} sectors on [0,1/8], {boxes} boxes and {steps} trial steps.")


if __name__ == "__main__":
    main()
