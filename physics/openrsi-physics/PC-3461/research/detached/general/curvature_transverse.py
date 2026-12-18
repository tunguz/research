"""Test the transverse fixed-curvature direction on the g>0 limiting faces."""

from pathlib import Path
import argparse
import subprocess
import tempfile


def source(first=None, stop=4, lower=1, upper=64):
    standard = first is None
    if standard:
        first = 0
    if not (0 <= first < stop <= 4 and 1 <= lower < upper <= 64):
        raise ValueError("Use sectors within [0,4) and angular indices within [1,64).")
    root = Path(__file__).resolve().parents[3]
    s = (root / "verify_tail_faces.cpp").read_text()

    def patch(old, new):
        nonlocal s
        if s.count(old) != 1:
            raise ValueError(f"Could not uniquely locate {old!r}")
        s = s.replace(old, new)

    def section(start, end, new):
        patch(s[s.index(start) : s.index(end, s.index(start))], new)

    # Append J as a fifth coordinate. Every base solution has J=0.
    # We keep k=1 and never use double or vertex cones.
    section("bool frameD(", "// Frame selection", "")
    section("  if (!u.dmode ||", "  MI a = invert", "  chooseFrame(w.b);\n")
    section(
        "  double f = 1;\n  if (!u.vertex", "  Box w = enclose", "  double f = 1;\n"
    )
    section("MI eigenA()", "Box split(", "")
    section("bool doubleTest(", "struct Driver", "")
    section("      if (!weak && allowA", "      if (u.t >", "")
    section("bool edges()", "struct Task", "")
    section("  if (!edges())", "  std::vector<Task>", "")
    section(
        "  if (!nA || !nD)",
        "\n}\n#endif",
        """  if (argc!=2 || nA || nD || tasks.size() != COUNT) return 1;
  std::printf("PASS g>0 transverse (%zu angular intervals, %ld accepted axis boxes).\\n",
              tasks.size(), leaves);""",
    )
    a, b, c = (
        s.index("using V ="),
        s.index("// Axis jet arithmetic"),
        s.index("Box split("),
    )

    def five(t):
        return (
            t.replace(" < 4;", " < 5;")
            .replace(", 4>;", ", 5>;")
            .replace(", b] = u.", ", b, j5] = u.")
            .replace(", h] = u.", ", h, j4] = u.")
        )

    s = (
        s[:a]
        + five(s[a:b])
        + s[b:c]
        + five(s[c : s.index("struct Cover")])
        + s[s.index("struct Cover") :]
    )
    patch(
        "    term(3, 1, x, 0, y, 3);",
        """    term(3, 1, x, 0, y, 3);
    term(4, 1, x, 1, y, 4);
    term(4, 1, x, 3, y, 4);""",
    )
    patch(
        "    b[3] += x.b[2];",
        """    b[3] += x.b[2];
    a[0] += x.a[4] / 4;
    b[0] += x.b[4] / 4;
    a[3] += x.a[4] / 2;
    b[3] += x.b[4] / 2;""",
    )
    patch("    Acc x[7]{};", "    Acc x[9]{};")
    patch(
        "      x[6].prod(b[0], c[3]);",
        """      x[6].prod(b[0], c[3]);
      x[7].prod(b[1], c[4]);
      x[8].prod(b[3], c[4]);""",
    )
    patch(
        "    double f = h / (n + 1);",
        """    if (k != 1) throw Bad{};
    r.add(-.25,a[n][4]);
    b.add(.5,a[n][4]);
    Acc J;
    J.add(-1,x[7]); J.add(-1,x[8]);
    double f = h / (n + 1);
    a[n+1][4] = J.finish(f,u);""",
    )
    patch(
        "  return t.lo() > stableNorm(y, t, m, b, k) || (-t).lo() > stableNorm(y, t, m, b, k);",
        "  return t.lo() > max(stableNorm(y,t,m,b,k),8*j5.mag());",
    )

    # The state derivative columns remain the original face ones.
    # The fifth component vanishes for these. A second AD evaluation
    # with an extra input in the raw curvature direction gives the tangent.
    patch("using J4 = std::array<D, 4>;", "using J4 = std::array<D, 5>;")
    patch(
        "int pair, double x, D r, D t) {",
        "int pair, double x, D r, D t, D angle=0., bool tilted=false) {",
    )
    patch(
        "  D g[124]",
        """  P = P + angle;
  D0 = D0 + 2*(1-r*g0)*angle;
  D g[124]""",
    )
    patch("  double gt, qt;", "  double gt, qt, yt;")
    patch("    double yt = wide(", "    yt = wide(")
    patch(
        "  return convert(pair / 2, x, r, qs, rs, gs, ds);",
        """  if(!tilted) return convert(pair / 2, x, r, qs, rs, gs, ds);
  D ys{},ws{};
  for (int j=0; j<=N; ++j) {ys=ys+Y[j]; ws=ws+W[j];}
  grow(ys,yt); grow(ws,wtW);
  D G=r*gs,F=ds/(x*gs),C=ys/gs,q0=x*qs,dQ=rs;
  D L=2*(1-G)+dQ*F+q0*(C-F*F);
  D LX=(4*G-2)*F+2*dQ*(C-F*F)+q0*(r*ws-3*C*F+2*F*F*F);
  D q=root(q0/2.),R=dQ/(4*q),H=q*LX/L,p=H+3*q*F;
  D J=2*r*r*r*g0*P*D0/(G*G*G*L*L);
  return {R,p,L,H,J};""",
    )
    section(
        "  double rel = -1.;",
        "  return enclose(u, e);",
        """  Box u{};
  End e{};
  u.r[1]=j.r.r;u.r[2]=j.t.r;
  u.s[0]=1.;
  u.vertex=vertex;
  e.rel=-1;
  auto tangent = v;
  bool active = j.r.lo()>0;
  if(active) try {
    tangent=initial(N,pair,x,AD(j.r),AD(j.t),AD(0.,1.,0.,0.),true);
    for(auto y:tangent) y.u.check();
  } catch(Bad&){active=false;}
  if(!active){
    for(int i=0;i<5;i++)tangent[i].u=double(i==4);
    u.dmode=true; // dummy angle used only with state exclusion
  }
  for(int i=0;i<5;i++){
    c[i].check(); v[i].u.check(); v[i].v.check();
    if(!vertex && i==2)c[i]=c[i]-1.;
    e.c[i]=c[i].x;
    e.e[i]=wide(c[i].r+j.r.r*v[i].u.r+j.t.r*v[i].v.r);
    e.b[1][i]=v[i].u.x; e.b[2][i]=v[i].v.x;
    e.b[0][i]=tangent[i].u.x; e.d[i]=tangent[i].u.r;
  }
  *splitratio=j.r.r*norm(e.b[1])/(1.e-60+j.t.r*norm(e.b[2]));
  double best=0; int k=0,l=1;
  for(int i=0;i<4;i++) for(int q=i+1;q<4;q++){
    double d=abs(e.b[1][i]*e.b[2][q]-e.b[1][q]*e.b[2][i]);
    if(d>best){best=d;k=i;l=q;}
  }
  int d=3; for(int i=0;i<4;i++) if(i!=k && i!=l)e.b[d++][i]=1.;
""",
    )
    patch("        Driver d;", "        Driver d; d.weak=u.dmode; u.dmode=false;")
    patch(
        "for (int pair = 0; pair < 6; pair++)",
        f"for (int pair = {first}; pair < {stop}; pair++)",
    )
    omit = "      if (pair == 2 && a < 0.03125) continue;\n" if standard else ""
    patch(
        "      tasks.push_back(Task{Jet{pair",
        f"      if (64*a < {lower} || 64*b > {upper}) continue;\n"
        + omit
        + "      tasks.push_back(Task{Jet{pair",
    )
    count = (stop - first) * (upper - lower) - int(standard)
    patch("tasks.size() != COUNT", f"tasks.size() != {count}")
    patch(
        "      tasks[i].run();",
        r"""      auto &z=tasks[i];
      z.run();
      std::printf("pair %d t=%.8g nc%ld ne%ld nj%ld OK%d\n",z.j.pair,z.j.t.x,z.c.nc,z.c.ne,z.c.nj,z.done);
      fflush(stdout);""",
    )
    return s


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--source", action="store_true")
    parser.add_argument(
        "--rows",
        nargs=4,
        type=int,
        default=(),
        metavar=("FIRST", "STOP", "LOWER", "UPPER"),
        help="Use FIRST <= sector < STOP and LOWER/64 <= theta <= UPPER/64",
    )
    args = parser.parse_args()
    if args.source:
        print(source(*args.rows))
    else:
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "face"
            subprocess.run(
                [
                    "clang++",
                    "-x",
                    "c++",
                    "-",
                    "-std=c++20",
                    "-O3",
                    "-ffp-contract=off",
                    "-fno-fast-math",
                    "-frounding-math",
                    "-pthread",
                    "-o",
                    str(path),
                ],
                text=True,
                input=source(*args.rows),
                check=True,
            )
            subprocess.run([str(path), str(args.jobs)], check=True)
