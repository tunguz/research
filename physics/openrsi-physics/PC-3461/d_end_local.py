"""Replay the D bounds of D_END_LOCAL.md via the polynomial scalar flow."""

from hashlib import sha256

import verify_jet_separation as jets


def source():
    s = jets.source()
    if sha256(s.encode()).hexdigest() != (
        "3535dd4d1721d84f7e4981487d8aadb2931c662c7359e368b9762212c9d1224c"
    ):
        raise ValueError("Changed jet solver")

    def sub(old, new):
        nonlocal s
        if s.count(old) != 1:
            raise ValueError(old)
        s = s.replace(old, new)

    sub("  int N = 0;", "  int N = 0,Pmax=0;")
    sub("u.N = N;", "u.N = N;u.Pmax=p;")
    sub("I((P+p)/256.,(P-p)/256.)", "I(P/2048.,P/2048.)")
    sub("I(G/256.,G/256.)", "I(G/2048.,G/2048.)")
    sub(
        "if(N && ((6144*B).lo()>1 || (16*N*P*D*D).lo()>1))",
        "if((8388608*B).lo()>1 || (32*P*D*D).lo()>1 || "
        "((1024*D).lo()>N && (1024*D).hi()<Pmax))",
    )
    return s


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    jets.replay(source(), [(64, 2048, 48, 512, 768), (64, 1664, 48, 512, 1024)])
