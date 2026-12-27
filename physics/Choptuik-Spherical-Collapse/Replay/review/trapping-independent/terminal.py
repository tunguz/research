"""Exact restriction and binding of raw positive clock faces.

No trapping solution, mesh, or enclosures are inputs.  The phase partition,
time multiplier and packet identities are checked against signed flow data.
The two upstream continuum tube bounds are hypotheses.  Only the standard
library is required.  All polynomials use ascending powers of the local
phase coordinate lambda in [-1,1] and Chebyshev coefficients in 2*y-1.
"""
from fractions import Fraction
from functools import lru_cache
from hashlib import sha256
from itertools import chain
from math import comb, factorial, inf, isfinite, lcm, nextafter
from pathlib import Path
import gzip
import json
import struct

CLOCK = 2**24
UNIT = 2**104
WIDTH = 193
PREF = Path(__file__).resolve().parents[1]/"escape-independent"
LOG_TUBE = Fraction(277, 10**6)
M_TUBE = Fraction(262, 10**6)
PACK = struct.Struct("<" + str(2*9*WIDTH*2) + "d")


def need(ok, message):
    if not ok:
        raise ValueError(message)


def packet(clock, g, n, parts, k):
    tag = str(k//parts) if k%parts == 0 else str(k)+"_2"
    return Path(clock)/str(g)/tag/f"{n-1:04}.gz"


def read_face(content):
    fields = json.loads(content)
    need(len(fields) == 7 and all(1 <= len(f) <= 17 and
         all(len(row) <= WIDTH and all(type(x) is int for x in row)
             for row in f) for f in fields[:2]), "node coefficient format")
    return fields[:2]


def proposed_speed(L):
    # Read only the axial jet of the proposed density in the last slab.
    # This is a proposal for a dyadic parameter, never an error bound.
    dx = sum((-1)**(k+1)*2*k*k*c for k, c in enumerate(L[0]))
    dt = sum((-1)**k*c for k, c in enumerate(L[1]))
    raw = Fraction(1000*CLOCK*dt, dx)
    proposal = round(raw)
    need(0 < proposal < 4*CLOCK and abs(raw-proposal) < Fraction(1,1000),
         "axial speed proposal")
    return proposal


def groups(clock):
    """Read closed phase intervals from the signed transfer and the rest from raw data."""
    transfer = (PREF/"reset/transfer.json").read_bytes()
    need(sha256(transfer).hexdigest() ==
         "ebb7f281fce6a5aee55837f3d49e48172baba5ce16f52b8f1bd70fd42d4483b1",
         "signed transfer")
    records = []
    endpoint = Fraction(22)
    for g, step in enumerate(json.loads(transfer)["steps"]["positive"]):
        low, high = map(Fraction, step["x"])
        need(low < high == endpoint, "phase partition")
        endpoint = low
        files = sorted(int(p.stem) for p in (Path(clock)/str(g)/"0").glob("*.gz"))
        n = len(files)
        need(n > 0 and files == list(range(n)), ("slab sequence", g))
        parts = 2 if packet(clock,g,n,2,1).is_file() else 1
        ids = []
        speed = []
        for k in range(8*parts+1):
            compressed = packet(clock,g,n,parts,k).read_bytes()
            ids.append(sha256(compressed).hexdigest())
            if k in (0,8*parts):
                speed.append(proposed_speed(read_face(gzip.decompress(compressed))[0]))
        records.append(dict(group=g, x=[str(low),str(high)], N=n,
                            speeds=speed, patches=parts, face_sha256=ids))
    need(len(records)==47 and endpoint==Fraction(7,32) and
         sum(m["patches"] for m in records)==66, "phase coverage")
    return records


# Integral of T_k(2y-1) over the unit interval is 1/(1-k^2) for even k.
MOM_DEN = lcm(*(abs(1-k*k) for k in range(0,WIDTH,2)))
MOM = tuple(MOM_DEN//(1-k*k) if k%2 == 0 else 0 for k in range(WIDTH))


def prepare(clock, record):
    """Extract t=1 faces and precompute exact moments independently for each node."""
    g, n, parts = record["group"], record["N"], record["patches"]
    digests = record["face_sha256"]
    need(parts in (1,2) and len(digests)==8*parts+1, "terminal patches")
    nodes = []
    for k, digest in enumerate(digests):
        path = packet(clock,g,n,parts,k)
        compressed = path.read_bytes()
        need(sha256(compressed).hexdigest()==digest, path)
        values = []
        for field in read_face(gzip.decompress(compressed)):
            row = [0]*WIDTH
            for power in field:
                for i, value in enumerate(power):
                    row[i] += value
            values.append(row)
        moment = sum(a*b for a,b in zip(MOM,values[0]))
        nodes.append((values[0],values[1],moment))
    def columns(start):
        L,M,E = zip(*nodes[start:start+9])
        return (tuple(zip(*L)),tuple(zip(*M)),E)
    return [columns(8*p) for p in range(parts)]


@lru_cache(maxsize=16384)
def restriction(parts,j,d):
    """Return patch, common denominator, and transposed cardinal coefficients."""
    need(type(j) is int and type(d) is int and 0 <= j < d, "leaf")
    p = parts*j//d
    need((j+1)*parts <= (p+1)*d, "leaf crosses a patch seam")
    # Normalized patch node coordinate t=(a+b*lambda)/d belongs to [0,8].
    a,b = 4*parts*(2*j+1)-8*p*d, 4*parts
    den = factorial(8)*d**8
    basis = []
    for i in range(9):
        v = [(-1)**i*comb(8,i)]
        for k in range(9):
            if k != i:
                v = [(a-k*d)*x+b*y for x,y in zip(v+[0],[0]+v)]
        basis.append(v)
    matrix = tuple(zip(*basis))
    # Exact polynomial identity on a full basis of the input space.
    for s in range(9):
        target = [factorial(8)*d**(8-s)*comb(s,r)*a**(s-r)*b**r
                  for r in range(s+1)] + [0]*(8-s)
        need([sum(c*i**s for i,c in enumerate(row)) for row in matrix]==target,
             "phase coefficient map")
    return p,den,matrix


def dot(row, col):
    return (row[0]*col[0]+row[1]*col[1]+row[2]*col[2]+row[3]*col[3]+
            row[4]*col[4]+row[5]*col[5]+row[6]*col[6]+row[7]*col[7]+row[8]*col[8])


def bracket(n,d):
    if n==0:
        return (0.,0.)
    t = n/d
    a,b = t.as_integer_ratio()
    if a*d == n*b:
        return (t,t)
    if a*d > n*b:
        other = nextafter(t,-inf)
        c,e = other.as_integer_ratio()
        need(c*d <= n*e, "lower binary64 endpoint")
        return (other,t)
    other = nextafter(t,inf)
    c,e = other.as_integer_ratio()
    need(c*d >= n*e, "upper binary64 endpoint")
    return (t,other)


def payload(data,j,d):
    """Little-endian pairs ordered by field L/M, phase power, radial degree."""
    p,den,matrix = restriction(len(data),j,d)
    denom = den*UNIT
    return PACK.pack(*chain.from_iterable(
        bracket(dot(row,col),denom)
        for field in data[p][:2] for row in matrix for col in field))


def density(data,j,d):
    """Rigorous density lower bound, conditional on the signed log tube."""
    p,den,matrix = restriction(len(data),j,d)
    powers = [dot(row,data[p][2]) for row in matrix]
    # Substitute lambda=2u-1 then bound by the smallest Bernstein ordinate.
    coef = [2**i*sum((-1)**(k-i)*comb(k,i)*powers[k]
                      for k in range(i,9)) for i in range(9)]
    floor = min(sum(Fraction(coef[i]*comb(k,i),comb(8,i)) for i in range(k+1))
                for k in range(9))
    need(floor>0, "nonpositive density integral")
    return floor*(1-LOG_TUBE)/(den*UNIT*MOM_DEN)


def verified(file, expected):
    raw = file.read_bytes()
    need(sha256(raw).hexdigest()==expected, ("input hash",str(file)))
    return raw


def signed_identity(clock, records):
    """Hash the quantities also recoverable from the upstream signed node streams."""
    identity = []
    for r in records:
        g,n,parts = r["group"],r["N"],r["patches"]
        speeds = r["speeds"]
        for k,digest in enumerate(r["face_sha256"]):
            body = gzip.decompress(verified(packet(clock,g,n,parts,k),digest))
            num = speeds[0]*(8*parts-k)+speeds[1]*k
            identity.append([g,n,k,parts,str(Fraction(num,8*parts*CLOCK)),
                             sha256(body).hexdigest()])
    return identity


def verify_sequences(stage,pins,records):
    """Check every suffix node and patch of a fresh signed build, including all splits."""
    nodes = {}
    for raw in verified(stage/"build1/nodes.ndjson",pins["build1/nodes.ndjson"]).splitlines():
        if raw.startswith(b'["stage4-clock/'):
            key,step,num,den,digest,*other = json.loads(raw)
            need(key not in nodes and step==500, ("signed node",key))
            nodes[key] = (Fraction(num,den),digest)
    charts = {}
    for raw in verified(stage/"extend/extension.ndjson",pins["extend/extension.ndjson"]).splitlines():
        if raw.startswith(b'["p') and raw[3:4].isdigit():
            key,ids,*other = json.loads(raw)
            need(key not in charts and len(ids)==9, ("suffix extension",key))
            charts[key] = ids
    identity = []
    for r in records:
        g,n,parts = r["group"],r["N"],r["patches"]
        lo,hi = r["speeds"]
        width = 1
        for idx in range(n):
            current = 2 if f"p{g}.1:{idx}" in charts else 1
            need(width <= current <= parts, ("phase refinement",g,idx))
            width = current
            ids = []
            for k in range(8*width+1):
                name = packet(Path("stage4-clock"),g,idx+1,width,k).as_posix()
                speed,digest = nodes.pop(name)
                need(speed*CLOCK==lo+(hi-lo)*Fraction(k,8*width), ("node speed",name))
                ids.append(digest)
                if idx == n-1:
                    identity.append([g,n,k,width,str(speed),digest])
            for p in range(width):
                key = f"p{g}.{p}:{idx}"
                need(charts.pop(key)==ids[p*8:p*8+9], ("patch order",key))
        need(width==parts, ("last chart",g))
    need(not nodes and not charts, "unconsumed suffixes")
    return identity


def identity_digest(items):
    return sha256(json.dumps(items,separators=(",",":")).encode()).hexdigest()


def bind(clock,records,stage=None):
    """Bind the input cover to the signed-flow certificate, optionally with a rebuild.

    The pinned compact identity is the SHA-256 of the canonical list of 575
    [group,slab_count,ordinal,patch_count,rational_speed,node_body_hash]
    entries extracted by verify_sequences, in group then phase order.
    """
    need(groups(clock)==records, "clock data changed")
    identity = signed_identity(clock,records)
    digest = identity_digest(identity)
    need(len(identity)==575 and digest==
         "4d71c76ea53d96f77d5fa8a06337fdfaed450af9358bd3194db142681c75b203",
         "signed terminal identities")
    flow = PREF/"flow"
    receipt = json.loads(verified(flow/"receipt.json",
        "d9fa537317f577fee2215e4db2ac53c3e6ad4fa5b7ca95098f861216d45aa9c1"))
    if stage is not None:
        need(verify_sequences(Path(stage),receipt["sha256"],records)==identity,
             "full signed identity")
    def sign_input(name):
        return json.loads(verified(flow/(name+".json"),receipt["outputs"][name]),
                          parse_float=Fraction)
    launch = sign_input("launches")["positive"]
    transfer = json.loads(verified(PREF/"reset/transfer.json",
        "ebb7f281fce6a5aee55837f3d49e48172baba5ce16f52b8f1bd70fd42d4483b1"))
    need(len(launch)==len(transfer["computed"]["positive"])==47, "launch count")
    for budget,used in zip(launch,transfer["computed"]["positive"]):
        need(0 < Fraction(used) <= Fraction(budget), "launch budget")
    # Enclose the decimal and the binary64 dyadic it represents.
    def low(x):
        return Fraction(bracket(x.numerator,x.denominator)[0])
    def high(x):
        return Fraction(bracket(x.numerator,x.denominator)[1])
    expected = {(g,i) for g in range(47) for i in range(4 if g<22 else 8)}
    for row in sign_input("paths"):
        if row["tag"] != "p":
            continue
        g,i = row["group"],row["bin"]
        need((g,i) in expected, "positive bin")
        expected.remove((g,i))
        bins = 4 if g<22 else 8
        need(row["bins"]==bins and bins%records[g]["patches"]==0 and
             row["sub"]==[2,4] and row["launch"]==launch[g] and
             row["status"]=="PASS", ("path summary",g,i))
        log,m = row["final"]
        need(0 <= low(log) <= high(log) < LOG_TUBE and
             0 <= low(m) <= high(m) < M_TUBE, ("terminal errors",g,i))
        peak = row["peak"]
        need(low(peak[9])>Fraction(1,61) and high(peak[11])<979,
             ("core regularity",g,i))
    need(not expected, "missing positive bins")
    return dict(positive_bins=288, terminal_nodes=575, patches=66,
                identity_sha256=digest)
