"""Verify all T4=0 charts over the algebraic closure of F3."""

import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

from flint import nmod_mpoly_ctx

# Coordinates a, b, e, g, h on the r=1 chart of T4=0.
# The remaining coordinates are i=b^2+e and d=h^2-e^2-e-1.
EXCEPTIONAL = (
    (0, 0, 0, 0, 1),
    (0, 0, 0, 0, 2),
    (0, 1, 0, 0, 2),
    (0, 2, 2, 2, 2),
    (1, 2, 2, 1, 1),
    (2, 0, 1, 1, 1),
    (2, 2, 2, 0, 0),
)
RING = nmod_mpoly_ctx.get(tuple("abrdeghi"), 3, ordering="degrevlex")
A, B, R, D, E, G, H, I = RING.gens()


def equations(walks):
    """Collapse Frobenius before forming the chart equations."""
    rows = {}
    for n in range(4, 31, 2):
        rows[n] = RING.from_dict(
            {tuple(map(int, m)): int(v) % 3 for m, v in walks[n].to_dict().items() if int(v) % 3}
        )
    if rows[6] != (I - B**2 - E) ** 3 or rows[18] != rows[6] ** 3:
        raise ArithmeticError("unexpected sixth or eighteenth trace")
    if rows[4].compose(A, B, R, D, E, G, H, B**2 + E) != E**2 - H**2 + R**2 * (D + E) + R**4:
        raise ArithmeticError("unexpected fourth equation")
    for n in (12, 24, 30):
        p = RING.from_dict(
            {tuple(int(j) // 3 for j in m): int(q) for m, q in rows[n].to_dict().items()}
        )
        if p**3 != rows[n]:
            raise ArithmeticError(f"trace {n} is not a cube")
        rows[n] = p
    return rows


def chart(rows, variables, weights, substitutions, *, line=False):
    x = [RING.constant(1) * substitutions.get(name, v) for name, v in zip("abrdegh", RING.gens())]
    x.append(x[1] ** 2 + x[4])
    polys = []
    for n in (4, 12, 8, 24, 10, 30, 14, 16, 20, 22, 26, 28):
        f = rows[n].compose(*x)
        if not f.is_zero():
            polys.append(str(f).replace(" + 2*", "-").replace(" + ", "+"))
    src = [
        f"ring R=3,({','.join(variables)}),wp({','.join(weights)});",
        "option(redSB);",
        "ideal M=" + ",\n".join(polys) + ";",
        "ideal G=std(M);",
    ]
    if line:
        src.append("ideal J=a-h,b,e,g;")
        for a, b, e, g, h in EXCEPTIONAL:
            src.append(f"J=intersect(J,ideal(a-{a},b-{b},e-{e},g-{g},h-{h}));")
        # J is the intersection of the radical ideals of the claimed components.
        # Check M ⊂ J and q^27 ∈ M for each displayed generator q of J.
        # K is the list in the paper. Verify K and J generate the same ideal.
        src += [
            "J=std(J);",
            'if(size(G)!=131 || size(J)!=11){ ERROR("unexpected basis size"); }',
            "ideal K=g+b*h+b-e,e^2+b*h-e*h+b,b*e-b*h+e*h-b-e,"
            "a*e-b*h-e*h-b-e,b^2+b*h-e*h+e,a*b+b*h+b,"
            "e*h^2-a^2+a*h-b*h+e*h-b,b*h^2-a^2+a*h-b*h+e*h+b+e,"
            "a*h^2-h^3-a^2+a*h-b*h+e*h-a-b+e+h,a^2*h-h^3-a^2+a*h-a+h,"
            "a^3-h^3-a+h;",
            'if(size(reduce(K,J)) || size(reduce(J,std(K)))){ ERROR("wrong ideal"); }',
            'if(size(reduce(M,J))){ ERROR("a predicted component is absent"); }',
            "int k,m;poly q;",
            "for(k=1;k<=size(K);k++){",
            "  q=K[k];",
            "  for(m=1;m<=3;m++){ q=reduce(q^3,G); }",
            '  if(q!=0){ ERROR("unverified radical containment"); }',
            "}",
        ]
    else:
        src.append('if(reduce(poly(1),G)!=0){ ERROR("expected unit ideal"); }')
    return "\n".join(src + ['print("OK");', "quit;"]) + "\n"


def charts(rows):
    # At r=0 the T4 equation gives (h-e)(h+e)=0.
    # If b=e=0 the cube root of T12 reduces to g^2. All higher
    # equations vanish there. The other charts use weighted scaling.
    zero = RING.constant(0)
    x = (A, zero, zero, D, zero, G, zero, zero)
    if rows[12].compose(*x) != G**2:
        raise ArithmeticError("unexpected r=b=e=h=0 restriction")
    if any(p.compose(A, zero, zero, D, zero, zero, zero, zero) for p in rows.values()):
        raise ArithmeticError("missing base plane")
    for sign in (1, -1):
        yield (
            f"r0_b1_{sign}",
            chart(rows, "adeg", "1222", {"r": 0, "b": 1, "h": sign * E}),
        )
        yield (
            f"r0_b0_e1_{sign}",
            chart(rows, "adg", "122", {"r": 0, "b": 0, "e": 1, "h": sign}),
        )
    yield (
        "r1_zero",
        chart(
            rows,
            "abegh",
            "11121",
            {"r": 1, "d": H**2 - E**2 - E - 1},
            line=True,
        ),
    )


def verify(walks, binary, *, include_line=True):
    inputs = list(charts(equations(walks)))
    if [name for name, _ in inputs] != [
        "r0_b1_1", "r0_b0_e1_1", "r0_b1_-1", "r0_b0_e1_-1", "r1_zero",
    ]:
        raise ValueError("missing chart")
    with TemporaryDirectory() as tmp:
        for name, source in inputs:
            if name == "r1_zero" and not include_line:
                continue
            print("Checking", name, flush=True)
            path = Path(tmp) / (name + ".sing")
            path.write_text(source)
            run = subprocess.run(
                [binary, "-q", str(path)], check=True, text=True, capture_output=True
            )
            if run.stderr.strip() or run.stdout.strip() != "OK":
                raise ArithmeticError((name, run.stdout, run.stderr))
