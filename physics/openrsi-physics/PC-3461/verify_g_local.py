"""Replay the two scalar bounds for G_LOCAL.md and G_VERTEX.md."""

from hashlib import sha256
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

from middle_flow import compile_cpp
import verify_jet_vertices
import verify_jet_separation


def source():
    s = verify_jet_vertices.source()
    if sha256(s.encode()).hexdigest() != (
        "4ce0812635473417d7be4740e919d7fe80e6a0d84cb37506e3f0febff8101c8b"
    ):
        raise ValueError("Review the changed scalar vertex solver")
    # The only change is the input box. Halve the dominant-jet unit to
    # 1/1024 and take the other two full intervals from 0 to 2^-24.
    old = "I small(0x1p-21,0x1p-21), large((a+b)/1024.,(b-a)/1024.);"
    new = "I small(0x1p-25,0x1p-25), large((a+b)/2048.,(b-a)/2048.);"
    if s.count(old) != 1:
        raise ValueError(old)
    return s.replace(old, new)


def ratio_source():
    """Bound the affine displacement on the remaining small-g box."""
    s = verify_jet_separation.source()
    if (
        sha256(s.encode()).hexdigest()
        != "3535dd4d1721d84f7e4981487d8aadb2931c662c7359e368b9762212c9d1224c"
    ):
        raise ValueError("Changed scalar jet solver")
    old = "if(N && ((6144*B).lo()>1 || (16*N*P*D*D).lo()>1))"
    if s.count(old) != 1:
        raise ValueError(old)
    return s.replace(
        old, "if((8388608*B).lo()>1 || (250*N*g*g*(127*g+64*D)).hi()<31*127)"
    )


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    with TemporaryDirectory(prefix="pc3461-g-local-") as d:
        p = Path(d) / "local.cpp"
        binary = p.with_suffix("")
        s = source()
        print("C++ SHA-256", sha256(s.encode()).hexdigest(), flush=True)
        p.write_text(s)
        compile_cpp(p, binary)
        result = run([binary, "g", "0", "1023"], text=True, stdout=-1)
        if result.returncode:
            raise RuntimeError(f"Failed scalar exclusion: {result.stdout}")
        status, *counts = result.stdout.split()
        nodes, germs, steps, drops, cuts, depth = map(int, counts)
        assert status == "PASS" and min(map(int, counts)) >= 0
        assert nodes == 2 * drops - 1 and cuts == 0
        assert drops <= germs <= nodes and drops <= steps <= 128 * germs
        print("g 0 1023", status, *counts)
    verify_jet_separation.replay(ratio_source(), [(16, 0, 6, 512, 11)])


if __name__ == "__main__":
    main()
