"""Replay four order-three angular panels. Run with Python 3 and clang++."""

from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
PANELS = [(32, 1328), (34, 1364), (33, 1379), (48, 1362)]
FLAGS = [
    "-std=c++20", "-O3", "-ffp-contract=off", "-fno-fast-math",
    "-frounding-math", "-pthread", "-DPC3461_TWO_SCALED",
    "-DPC3461_THREE_SHORT", "-DPC3461_THREE_FLUX", "-DPC3461_THREE_CROSS",
    "-DPC3461_THREE_EARLY", "-DPC3461_THREE_ENERGY", "-DPC3461_THREE_LATE",
]


def driver():
    text = (HERE / "middle.cpp").read_text()
    # Use the existing interval tests, loop bounds and root intervals.
    # Replace only grid dimensions, step, splitting and tilt heuristics.
    for old, new, count in [
        ("lengthFactor = .31, wWeight = 108", "lengthFactor = .26, wWeight = 1024", 1),
        ("i < 30;", "i < 40;", 1),
        ("double h = 1. / 4096;", "double h = 1. / 16384;", 1),
        ("std::round(x * 2048.) / 2048.", "std::round(x * 65536.) / 65536.", 1),
        ("g1 <= 128", "g1 <= 2048", 1),
        ("q1 <= 128", "q1 <= 2048", 1),
        (".5) / 128, 1. / 256)", ".5) / 2048, 1. / 4096)", 2),
    ]:
        if text.count(old) != count:
            raise ValueError(f"unexpected solver source around {old!r}")
        text = text.replace(old, new)
    return text


def main():
    with tempfile.TemporaryDirectory() as temp:
        exe = Path(temp) / "pilot"
        subprocess.run(
            ["clang++", *FLAGS, "-x", "c++", "-", "-o", exe],
            input=driver(), text=True, cwd=HERE, check=True,
        )
        for i, j in PANELS:
            box = [i, i + 1, j, j + 1]
            line = subprocess.check_output(
                [exe, "1", *map(str, box), ".00390625", ".0078125"], text=True
            )
            tag, *values = line.split()
            indices = list(map(int, values))
            if tag != "PASS" or indices[:5] != box + [56]:
                raise ValueError(line)
            print(tag, *indices, flush=True)


if __name__ == "__main__":
    main()
