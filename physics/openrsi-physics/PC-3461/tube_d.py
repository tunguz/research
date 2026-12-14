"""Replay the double-end cover for the intermediate-band proof."""

import tube


def source():
    # X and t now denote the two ratios to the affine double-end jet.
    # Keep the coefficient and residual arithmetic unchanged.
    b = tube.source()
    i = b.index("constexpr double tilt")
    j = b.index("T power(", i)
    b = (
        b[:i]
        + """
I actual(Input a){
  I m=a.m;
  return a.t*sq(1-2*m)*(1-m)/(2*m*m*m);
}
I logarithm(I v);
I angleBound(Input a){
  return (I(0,.167)*logarithm(a.t)-logarithm(a.X))/(-logarithm(actual(a)));
}
"""
        + b[j:]
    )
    b = b.replace("I center(x.x, 0x1p-46);", "I center(x.x);")
    i = b.index("    if (k == 1)")
    b = (
        b[:i]
        + """    if(k==2)return y*y;
    if(k==-2)return inv(y*y);
    if(k==-1)return inv(y);
"""
        + b[i:]
    )
    b = b.replace(
        "u.slope = X * direction(X, t, m) / t;",
        "u.slope=X*direction(X*root(2*m/(1-m)),t,m)/S;",
    )
    i = b.index("  auto v = [&](double k)")
    b = (
        b[:i]
        + """  auto v = [&](double k){return power(u,S,k,0,1,0);};
  auto M=[&](double k){return power(u,m,k,0,0,1);};
  auto B=[&](double k){return power(u,1-m,k,0,0,-1);};
  auto D=[&](double k){return power(u,1-2*m,k,0,0,-2);};
  T g=prod(D(1),prod(x(1),v(.5)));
  T l=prod(prod(B(2),D(-1)),prod(x(-3),v(-.5)));
  Acc zeta;
  zeta.add(8.,prod(prod(M(3),B(-2)),prod(x(3),v(-.5))));
  T j=zeta.finish(1.,u);
"""
        + b[b.index("  JT y[32]", i) :]
    )
    b = b.replace("deg = 15", "deg = 18").replace("0x1p-39", "0x1p-45")
    b = b.replace(
        "d > 8 ? .03125 : d > 3 ? .0625 : d > 1.3 ? .125 : .25",
        "d > 3 ? .03125 : d > 1.75 ? .0625 : d > .85 ? .125 : .25",
    )
    b = b.replace("++work > 105", "++work > 220").replace(
        "maximum(u.s) > 1.e4", "maximum(u.s) > 1.e16"
    )
    b = b.replace("start(j,dir,16,.25)", "start(j,dir,18,.25)")
    b = b.replace("struct Test {", tube.read("tube_cross.cpp") + "struct Test {")
    b = b.replace("if (cone(u, c))", "if (cross(u,c) || cone(u, c))")
    return b[: b.index("bool cover(Input")] + tube.read("tube_d.cpp")


def tiles():
    central = [(i, j, k) for k in range(32) for i in (-1, 0) for j in (0, -1)]
    sides = [(i, j, 0) for i in range(-32, 32) if i not in (-1, 0) for j in (0, -1)]
    return central + sides


if __name__ == "__main__":
    tube.main(__doc__, source, tiles())
