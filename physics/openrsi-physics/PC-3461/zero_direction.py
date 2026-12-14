"""Replay the fixed-c test on D_0=0 in ZERO_DIRECTION.md."""

from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

from middle_flow import compile_cpp


def source():
    here = Path(__file__).resolve().parent
    original = (here / "verify_tail_faces.cpp").read_bytes()
    if (
        sha256(original).hexdigest()
        != "cf1d497c3b6946efc0f17b41dfcac74381a6ef5e319d40f9beea1b621efa73b3"
    ):
        raise RuntimeError("The reference face flow in TAIL_FACES.md has changed")
    s = original.decode()

    def sub(a, b):
        nonlocal s
        if s.count(a) != 1:
            raise RuntimeError(f"Expected one occurrence of {a!r}")
        s = s.replace(a, b)

    # Keep the standard exit sections and all four state variables.
    sub("struct Box {", "struct Box {\n  bool weighted=false;")
    sub(
        "  if (u.dmode) {\n    I r0",
        """  if (u.weighted && u.rel>=0) {
    // Integrate a bound for (2048 L)^(1/4) delta log L.
    assert(u.vertex && k==1);
    I den=1-h*(I(all.a[3])+e.a[3])/4;
    I src=root(root(2048*(I(all.a[2])+e.a[2])))*(I(all.b[3])+e.b[3]);
    if(den.lo()<=0)throw Bad{};
    out.rel=((u.rel+h*src)/den).mag();
  }
  if (u.dmode) {
    I r0""",
    )
    s = (
        s[: s.index("Box axis(")]
        + (here / "zero_direction.cpp").read_text()
        + s[s.index("MI eigenA()") :]
    )
    sub(
        "    nc++;",
        """    nc++;
    if(j.r.hi()<.60 || j.t.lo()>.50)return true;
    I vol0=8*j.r*j.r*j.r*j.t*(j.pair==1?j.t:I(1.));
    if(vol0.lo()>.380001)return true;""",
    )
    sub(
        "    if (ur <= .2 && vt <= .5) {",
        "    if(j.r.lo()<.55)dor=true; else if (ur <= .2 && vt <= .5) {",
    )
    sub("pair < 6; pair++", "pair < 2; pair++")
    sub("if (!nA || !nD)", "if (!nA || nD)")
    sub("PASS six face sectors", "PASS two fixed-direction sectors")
    return s


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=8)
    parser.add_argument("--source", type=Path)
    args = parser.parse_args()
    if args.source:
        with args.source.open("x") as out:
            out.write(source())
    else:
        with TemporaryDirectory(prefix="pc3461-zero-") as tmp:
            path = Path(tmp) / "face.cpp"
            binary = path.with_suffix("")
            path.write_text(source())
            compile_cpp(path, binary)
            run([binary, str(args.jobs)], check=True)
