"""Replay the finite fixed-K calculation from 21/512 through 7/160."""

from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor, as_completed
from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

import effective_band
from halfline_vertex import compile_cpp, section, sub
from effective_shadow import margins

HERE = Path(__file__).resolve().parent
MASK = "13bc6b80659178ed92ff24662ea3b60ae05b4b5c78112209b51bac60cd57d209"
DIGEST = "66b571680e08636072e167cb11defba2a56037d81a5fef8c805cb68438631ee7"
# Bounds for 2^16 K. The last 4/5 of a unit is overlap with the old proof.
FINE_DIGEST = "af05000e3d4a86c3948a7d573152c6d2ee1449642e3d56eb85917bc2e94f083d"
EXPECTED = {
    "upper": (
        (5512, 2373076, 431388, 757906, 102859841, 19),
        "039fa6dedcd960d5a6d3139583c130e92cea3ee32685db995bfffab71f5e40a6",
    ),
    "wide": (
        (6648, 15696848, 2591584, 5260164, 747990594, 26),
        "553bc94598bcd74125350aa0dcbd0c246a9cb2c57e0ae9aee7ad30ead1d93ea6",
    ),
    "short": (
        (246, 27110, 6, 13672, 971288, 21),
        "45099ebed49966fb4451a86575a753dc0b95ff81f5bdbabb75914694cb135630",
    ),
    "medium": (
        (54, 27772, 2328, 11585, 1086861, 21),
        "4c7b0b5a26a5d247271c3c4881318f78c4822c86c6950df4b2cb1ee69d4e3679",
    ),
    "fine": (
        (5888, 5606906, 692140, 2114257, 270163086, 17),
        "ea81fde895e9b05e15ed69f4eb0bdff940fd5c703e120c167b5155205756f924",
    ),
}


def source():
    s = effective_band.source("K")
    assert sha256(s.encode()).hexdigest() == effective_band.HASH["K"]
    # Use K itself as the third Taylor variable. Both tested directions
    # have zero third component, as in the old angular chart.
    s = sub(s, "R.plus(R.point(.0438893), input(rad,2),-1)", "input(rad,2)")
    s = sub(s, "bool trial(I g,", "double rule,weights[3];\nbool trial(I g,")
    s = sub(s, "I kv=.0438893-s;", "I kv=s;\n  assert(kv.lo()>.04&&kv.hi()<.04378);")
    s = sub(s, "kv.hi()<.04375", "kv.hi()<.02")
    s = sub(s, "P.lo()>.75?.125:.375", "P.lo()>.75?.25:.375")
    s = sub(
        s,
        "if (r.hi() < -.75",
        "if ((r.hi()<1 && (G*G*G*F+(57./64+3*r/8)*(G*G*G*L-cap)).lo()>0x1p-64)||r.hi() < -.75",
    )
    s = sub(
        s,
        "    q = advance(q, v > 8",
        "    q = advance(q, (v < 1.5 && abs(q.c[0])<.25 && abs(q.c[2])<.10) ? .4375:v > 8",
    )
    # Split weights only. The cone checks still use interval bounds.
    s = sub(
        s,
        "    if (maximum(q.r)",
        """    if(k>=5 && maximum(q.r)<.04){
      double x=0;
      for(int j=0;j<3;j++){
        auto &a=q.a[j];
        weights[j]=abs(a[4])+.15*(abs(a[0])+abs(a[1])+abs(a[2])+abs(a[3]))+1.;
        x=max(x,weights[j]);
      }
      weights[0]=max(weights[0],.008*x);weights[1]=max(weights[1],.006*x);
    }
    if (maximum(q.r)""",
    )
    s = sub(
        s,
        " int k=0;\n try{",
        " int k=0;\n weights[0]=1;weights[1]=.72;weights[2]=16;\n try{",
    )
    s = sub(s, "if(lev>48||cells>95000)", "if(lev>48||cells>budget)")
    s = sub(s, "bool cover(I g,", "int budget;\nbool cover(I g,")
    s = section(
        s,
        " double h=max(g.r, P.r*.72);",
        " double x=a.x;",
        """ double q0=g.r*weights[0],q1=P.r*weights[1],q2=s.r*weights[2];
 if(rule>0){q0=g.r;q1=.72*P.r;q2=rule*s.r;}
 else if(rule<0){q0=g.r;q1=.72*P.r;q2=std::clamp(2*weights[2]/(weights[0]+weights[1]),12.,90.)*s.r;}
 I &a=q2>max(q0,q1)?s:q0>=q1?g:P;
""",
    )
    s = (
        s[: s.index("int main(int argc,")]
        + r"""int main(int argc,char**argv){
 using namespace raw;
 assert(argc==4);
 assert(std::fegetround()==FE_TONEAREST);
 volatile double half=std::numeric_limits<double>::min()/2;
 assert(half>0.&&half+half==std::numeric_limits<double>::min());
 budget=atoi(argv[2]);rule=atof(argv[3]);
 int i,j,a,b;
 while(scanf("%d%d%d%d",&i,&j,&a,&b)==4){
  C=surf[0];g0=P0=0;
  I g((i+.5)/256.,1./512),P((j+.5)/128.,1./256);
  cells=proved=excluded=steps=depth=0;
  bool ok=cover(g,P,I((a+b)/131072.,(b-a)/131072.));
  printf("%d %d %ld %ld %ld %ld %d %d\n",i,j,cells,proved,excluded,steps,depth,!ok);
  fflush(stdout);
 }
}"""
    )
    s = sub(s, 'printf("FAIL', 'fprintf(stderr,"FAIL')
    assert sha256(s.encode()).hexdigest() == DIGEST
    return s


def rows():
    data = (HERE / "accelerate_guards_fine.tsv").read_bytes()
    assert sha256(data).hexdigest() == MASK
    return [tuple(map(int, line.split())) for line in data.splitlines()]


def keys(lo, hi):
    # K=2gPD, so the denominator of the product at a fine corner is 2^23.
    return sorted(
        {
            (i, j)
            for i, j, x, y in rows()
            if i * j * x <= 128 * hi and (i + 1) * (j + 1) * y >= 128 * lo
        }
    )


def refined_source():
    s = sub(
        source(),
        "  I g((i+.5)/256.,1./512),P((j+.5)/128.,1./256);",
        "  I g((i+.5)/2048.,1./4096),P((j+.5)/1024.,1./2048);",
    )
    assert sha256(s.encode()).hexdigest() == FINE_DIGEST
    return s


def plan():
    # A record (a,i,j) chooses an 8x8 base grid for this slice of
    # the tile. The input list controls subdivision only.
    data = (HERE / "accelerate_band.tsv").read_text().splitlines()
    fine = [tuple(map(int, r.split())) for r in data]
    assert fine == sorted(set(fine)) and len(fine) == 92
    special = {(i, j) for a, i, j in fine}
    low = set(keys(2688, 2816))
    assert len(special) == 28 and special <= low and len(low) == 6676
    high = keys(2816, 2868)
    assert len(high) == 5512
    parts = {
        "upper": [(2816, 2868, i, j) for i, j in high],
        "wide": [(2688, 2816, i, j) for i, j in sorted(low - special)],
        "short": [],
        "medium": [],
        "fine": [],
    }
    assert all(a == 2784 or a in range(2688, 2784, 8) for a, i, j in fine)
    for i, j in sorted(special):
        a = 2688
        while a < 2816:
            b = a + (8 if a < 2784 else 16)
            if (a, i, j) in fine:
                parts["fine"].extend(
                    (a, b, 8 * i + u, 8 * j + v) for u in range(8) for v in range(8)
                )
            else:
                parts["short" if a < 2784 else "medium"].append((a, b, i, j))
            a = b
        assert a == 2816
    assert list(map(len, parts.values())) == [5512, 6648, 246, 54, 5888]
    return parts


RULE = {"upper": -1, "wide": -1, "medium": 62.5, "short": 40, "fine": 48}


def check():
    margins()
    assert Q(2688, 65536) == Q(21, 512) < Q(2816, 65536) == Q(11, 256)
    assert Q(2816, 65536) < Q(7, 160) < Q(2868, 65536)
    assert Q(21, 512) / 22 > Q(1, 1024) and Q(21, 512) / 8 > Q(1, 1024)
    assert 2 + 480 * Q(7, 16) * Q(5, 7) < 200 and 2 * 5**2 > 7**2
    assert Q(21, 512) > Q(1, 4) ** 2 / 2
    assert 10**6 * (21 * 10**12 + 2100 * 600) < 711 * 10**18 * Q(11, 64) ** 2
    assert 10**6 * (21 * 10**12 + 2100 * 600) < 43 * 10**18 * Q(49, 100)
    m = Q(149, 300)
    assert 3 * m - 1 == Q(49, 100) and 8 * m**3 * (1 - m) ** 2 * (1 - 2 * m) > Q(
        7, 16384
    )
    parts = plan()
    assert set(EXPECTED) == set(parts) == set(RULE)
    assert tuple(map(sum, zip(*(t[:5] for t, h in EXPECTED.values())))) == (
        18348,
        23731712,
        3717446,
        8157584,
        1123071670,
    )
    for name, roots in parts.items():
        (n, c, p, e, t, d), record = EXPECTED[name]
        assert n == len(roots) and c == 2 * (p + e) - n and t <= 480 * c and d <= 49
        assert len(record) == 64
        scale = 8 if name == "fine" else 1
        assert len(set(roots)) == len(roots)
        assert all(
            0 < i < 128 * scale and 0 < j < 352 * scale and 2688 <= a < b <= 2868
            for a, b, i, j in roots
        )
    return parts


def verify(roots, lines, name=None):
    results = {}
    for line in lines:
        a, b, i, j, c, p, e, t, d, f = map(int, line.split())
        key = (a, b, i, j)
        assert key not in results and f == 0
        assert (
            c == 2 * (p + e) - 1
            and c >= 1
            and min(p, e, t, d) >= 0
            and t <= 480 * c
            and d <= 49
        )
        results[key] = (c, p, e, t, d)
    assert set(results) == set(roots) and len(roots) == len(results)
    values = list(results.values())
    totals = (
        len(values),
        *map(sum, zip(*(v[:4] for v in values))),
        max(v[-1] for v in values),
    )
    digest = sha256(
        "".join(
            " ".join(map(str, (*k, *results[k]))) + "\n" for k in sorted(roots)
        ).encode()
    ).hexdigest()
    print(name or "benchmark", totals, digest, flush=True)
    if name is not None:
        assert (totals, digest) == EXPECTED[name]
    return totals, digest


def solve(exe, roots, workers, rule, name):
    def run_batch(chunk):
        inputs = "".join(f"{i} {j} {a} {b}\n" for a, b, i, j in chunk)
        result = run(
            [exe, "48", "140000", str(rule)],
            text=True,
            input=inputs,
            capture_output=True,
            check=True,
        )
        assert not result.stderr, result.stderr
        records = result.stdout.splitlines()
        assert len(records) == len(chunk)
        lines = []
        for (a, b, i, j), line in zip(chunk, records):
            assert list(map(int, line.split()[:2])) == [i, j]
            lines.append(f"{a} {b} " + line)
        return lines

    # Expensive roots are scattered across batches. Sort before hashing.
    batches = (len(roots) + 3) // 4
    with ThreadPoolExecutor(workers) as pool:
        print("Replaying", name or "benchmark", "with weight", rule, flush=True)
        pending = [pool.submit(run_batch, roots[j::batches]) for j in range(batches)]
        lines = []
        milestone = 500
        for item in as_completed(pending):
            lines.extend(item.result())
            if len(lines) >= milestone:
                print("Received", len(lines), "of", len(roots), "records", flush=True)
                milestone += 500
    verify(roots, lines, name)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=4)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--algebra", action="store_true")
    mode.add_argument("--source", choices=["base", "fine"])
    mode.add_argument("--benchmark", action="store_true")
    mode.add_argument("--part", choices=RULE)
    args = parser.parse_args()
    if not __debug__ or args.jobs < 1:
        parser.error("Assertions and a positive worker count are required.")
    code = {"base": source(), "fine": refined_source()}
    parts = check()
    if args.source:
        print(code[args.source], end="")
    elif args.algebra:
        print(
            sum(map(len, parts.values())),
            "roots, mask, bounds and sources checked. No interval replay.",
        )
    else:
        with TemporaryDirectory() as folder:
            for kind, text in code.items():
                path = Path(folder) / (kind + ".cpp")
                path.write_text(text)
                exe = path.with_suffix("")
                compile_cpp(path, exe)
                if args.benchmark:
                    for rule in (62.5, -1):
                        solve(exe, parts["upper"][::100], args.jobs, rule, None)
                    break
                for name, roots in parts.items():
                    if (kind == "fine") != (name == "fine") or (
                        args.part and args.part != name
                    ):
                        continue
                    solve(exe, roots, args.jobs, RULE[name], name)
