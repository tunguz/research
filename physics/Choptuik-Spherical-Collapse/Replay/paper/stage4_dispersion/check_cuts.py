"""Exact scalar checks from the negative reset data to the weak cone.

Uses released bounds (in particular physical gains, signed sweep maxima
and joint strip flags) plus the transfer supplement's logged late guards.
Does not execute or import any solver. The summary fields cannot certify
the interval operations or reconstruct the joint strip tests cell by cell.
"""
import csv
from fractions import Fraction as Q
import gzip
from hashlib import sha256
from itertools import pairwise
import json
from math import factorial
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PIN = "5bbc350f364fd3769761092dfc55d79a1ff6d15ed0edfa7c7e403baf98b4d4aa"
TRACE_PIN = "4f45ba4d9765c1c671a4c3748fa4217dcb4cf7639da389729c0f446d17bd6c82"
PREFIX = "review/escape-independent/"
EDGES = tuple(Q(i, 64) for i in (15, 20, 24, 32, 48, 64, 96, 128, 192,
                                  256, 384, 512, 768, 1024, 1536))
STEP, B, CAP, OFFSET = map(Q, (".0000151", "8.2e-38", "3.63e-6", "2e-25"))
STRIPS = [[0,470,0,202], [470,490,124,178], [490,500,150,169], [500,510,165,162],
          [510,520,180,155], [520,525,197,144], [525,530,208,137], [530,536,221,128]]


def check(condition, what):
    if not condition:
        raise ValueError(what)


def numbers(row):
    a = tuple(map(Q, row))
    check(a and min(a) >= 0, "unsigned bounds")
    return a


def binary(token):
    """Exact nearest-even binary64 from shortest round-trip JSON numbers."""
    x = Q(token)
    if not x:
        return x
    e = abs(x.numerator).bit_length() - x.denominator.bit_length()
    e -= int(abs(x) < Q(2)**e)
    check(-1022 <= e < 1023, "normal endpoint")
    spacing = Q(2)**(e-52)
    return spacing * round(x/spacing)


def pinned(path, pin):
    payload = (ROOT / path).read_bytes()
    check(sha256(payload).hexdigest() == pin, path)
    return payload


def inputs():
    raw = pinned("review/chain-audit/evidence.sha256", PIN)
    pins = {k: h for h, k in (line.split(maxsplit=1) for line in raw.decode().splitlines())}

    def read(key):
        return json.loads(pinned(key, pins[key]), parse_float=binary, parse_constant=Q)

    data = {k: read(PREFIX+k+".json") for k in (
        "weight", "window/certificate", "window/profiles", "boundary/edge",
        "reset/transfer", "reset/proposal", "reset/groups", "flow/predecessor",
        "flow/cut_negative", "flow/paths", "flow/launches", "flow/receipt")}
    spectral = read("review/spectral-independent/certificate.json")
    data["spectral"] = spectral["dominant"]
    data["section"] = read("review/retention-independent/certificate.json")["section"]
    receipt = data["flow/receipt"]
    for key in ("paths", "predecessor", "cut_negative", "launches"):
        check(pins[PREFIX+"flow/"+key+".json"] == receipt["outputs"][key], key)
    for key in ("reset/proposal", "reset/transfer"):
        links = data[key]["inputs"]
        for path, h in links.items():
            if path.startswith("review/"):
                check(pins[path] == h, path)
        for i in range(9):
            name = f"stage4-late/{-453000000*i}/cut.json"
            check(links["tmp/"+name] == receipt["sha256"][name], name)
    for key, h in data["window/certificate"]["sha256"].items():
        check(h == pins["review/"+key], key)
    hashes = data["window/profiles"]["hashes"]
    check(hashes["trial"] == spectral["evidence"]["trial/certificate.json"], "trial")
    check(hashes["weight"] == pins[PREFIX+"weight.json"], "weight")
    for key, stem in (("base", "ray_initial"), ("mode", "refined_mode"),
                      ("quadratic", "quadratic_profile")):
        path = "plan/centre_cone/results/bondi_stage4_"+stem+".json"
        check(hashes[key] == data["reset/proposal"]["inputs"][path], stem)
    return data


def edge_estimates(edge):
    """Use the enclosed collar jets and Fourier sample/strip bounds as inputs."""
    c, delta, delta1 = Q("1e-50"), Q("4e-86"), Q("4e-54")
    r, p = 1+2*c, Q("4e-90")
    f, df = (tuple(map(Q, edge["turn"][k])) for k in ("f", "fy"))
    w, dw = numbers(edge["direction"]["collar"])
    check(f[0] <= f[1] and df[0] <= df[1] and p*w <= delta and p*dw <= delta1 and
          0 <= Q(edge["turn"]["fyy"]) < 10**34, "collar")
    cancel = max(abs(7*x/2+y) for x, y in zip(f, df))
    check(max(map(abs, f)) < Q(".1831") and max(map(abs, df)) < Q(".660") and
          cancel < Q(".01821"), "endpoint cancellation")
    slope = 2*c*10**34 + delta1
    change = 2*c*(Q(".660")+slope)+delta
    check(r**4*(cancel+7*change/2+2*c*Q(".660")+r*slope) < Q(".019") and
          delta < Q(".019")*c/(1+c), "collar slope")
    e10 = sum(Q(10**j, factorial(j)) for j in range(24))
    check(2*Q(".019")/5+Q(".184")/(e10-1) < Q(".0077"), "initial contact")

    face = edge["face"]
    h, n = face["band"], face["steps_per_half"]
    check((h, n) == (4600, 32768), "Fourier grid")
    # pi < 22/7, exp(u) exceeds any Taylor partial sum for u>0,
    # and 1-exp(-1/80) > 1/81.
    loss = (Q(22*h, 14*n))**2/2
    growth = sum(Q(h+1, 80)**j/factorial(j) for j in range(96))
    for k in ("Q", "q", "k"):
        sample, cost = numbers((face["grid_errors"][k], face["strip"]["costs"][k]))
        tail = 2*cost*81/growth
        check(loss < 1 and (sample+tail)/(1-loss)+tail < Q("2e-14"), "Fourier tail")


def window(data):
    d = data["spectral"]
    m, (lo, hi) = Q(d["trial"]), numbers(d["mu"])
    eta = Q("1.12e-15")
    check(1 < lo < m < hi < 24/EDGES[0] and
          max(numbers((d["overlap_error"], data["section"]["eta_error"]))) < eta, "window")
    cap = 24*STEP
    w = data["window/certificate"]["negative"]
    check(Q(w["parameter"]) == Q("-3.39e-90") and
          (1+eta)*abs(Q(w["parameter"]))*hi**43 < cap-Q("2.93e-7") and
          (1-eta)*Q("1e-90")*lo**44 > cap, "first exit")
    check(0 <= Q(w["seed"]) < Q(".00734") < Q(".015"), "seed")
    early = w["edges"][0]
    pads = tuple(map(Q, ("1.7e-7", "8.5e-8", "1.1e-6")))
    names = ("Q", "q", "k")
    check(early["through_n_minus"] == 4 and
          all(0 <= Q(early[k]) < p for k, p in zip(names, pads)), "early tolerances")
    edge = data["boundary/edge"]
    edge_estimates(edge)
    start = edge["initial"]
    check(Q(start["max_parameter"]) >= abs(Q(w["parameter"])) and
          0 <= Q(start["mass"]) < Q(".1522") and 0 <= Q(start["divided"]) < Q(".0077"),
          "initial data")
    face = edge["face"]
    left, right = numbers(face["padded"]["k"])
    rows = face["padded"]["rows"]
    check(Q(".26958") < left < right < Q(".50332") and face["thresholds"] == STRIPS and
          0 <= Q(face["critical"]["q"]) < Q(".340")-pads[1] and
          face["steps_per_half"] == 32768 <= sum(r[0] for r in rows), "padded strips")
    for i, ((count, n, W), (a, b, floor, top)) in enumerate(zip(rows, STRIPS, strict=True)):
        if right*1000 < a or left*1000 > b:
            check([count, n, W] == [0, None, None], "unused strip")
        else:
            check(count > 0 and Q(n)*1000 >= floor and Q(W)*1000 <= top, ("strip", i))
    bounds = data["window/profiles"]["bounds"]
    weight = data["weight"]
    check(len(weight) == 129 and min(weight)*41 > 10000 and max(weight) < 5300 and
          max(128*abs(x-y) for x, y in pairwise(weight)) < 680000 and
          0 < Q(bounds["embedding"]) < 105 and 0 <= 41*Q(bounds["base"]) < B and
          0 <= Q(d["tangent"]) < Q("1.85e-17"), "profile bounds")
    return lo, m, hi


def responses(data, graph):
    """Maxima from all terminal cells, with full-domain continuation and clock guards."""
    name = "graph" if graph else "negative"
    raw = data["flow/predecessor" if graph else "flow/cut_negative"]
    d = numbers(raw["domain"])  # sweep statistics 8..23
    prop = data["reset/proposal"][name]
    column = data["reset/transfer"]["columns"][name]
    check(len(d) == 16 and d[0] < Q(raw["guard"]) == Q(column["guard"]) and
          d[1] > Q(".218") and d[2] < 13 and d[3] < 30 and d[4] < 7 and
          d[5] < Q(".192") and d[6] < Q(".332") and
          0 < d[8] <= d[7] < Q(".508201" if graph else ".511289") and d[9] == 0,
          name+" path or joint strip")
    if graph:
        check(Q(raw["radius"]) == CAP and Q(raw["d"]) == OFFSET and
              4*OFFSET > Q("8e-13")**2, "predecessor domain")
    keys = ["constant", "normalized"] + (["forcing"] if graph else []) + ["input"]
    whole, terminal, gains = [], [], []
    peaks = numbers(raw["peaks"])
    check(len(peaks) == 8 and not any(peaks[2*len(keys):]), "unused columns")
    for i, key in enumerate(keys):
        a, b = (numbers(x) for x in raw[key])
        u, v = peaks[2*i:2*i+2]
        check(len(a) == len(b) == 1024 and max(a) <= u and max(b) <= v, "terminal cells")
        terminal.append(max(max(a), max(b)))
        whole.append(max(u, v))
        gains.append(Q(column["gain"][key]))
    guards = prop["guards"]
    margin = Q("1e-7" if graph else "9e-6")
    low, high = numbers(guards["window"])
    first, last = numbers(prop["clock_interval"])
    check(min(gains) >= 0 and guards == column["guards"] and
          Q(guards["L_min"]) > Q(".218") and Q(guards["E_min"]) > Q(".298") and
          Q(guards["speed"]) > Q("3.30") and
          Q(".512") <= low < low+margin < first <= last < high-margin < high <= Q(".516"),
          "moving section")

    def bound(r, h, clock):
        check(0 < r <= (CAP if graph else 1) and 0 <= h <= Q("1e-11"), "input cap")
        weights = (1, r, r*r+OFFSET, h) if graph else (1, r, h)
        path, end, cost = (sum(x*y for x, y in zip(weights, row, strict=True))
                           for row in (whole, terminal, gains))
        check(path < min(Q(raw["guard"]), Q("1e-9")) and 0 <= clock and
              end+clock < margin*Q(guards["speed"]), name+" guard")
        return path, end, cost
    bound(CAP if graph else Q(1), Q("1e-11"), 0 if graph else Q(prop["clock"]))
    return bound


def budgets(data):
    """Bound reset errors without rounding or using stored iterates as inputs."""
    lo, m, hi = window(data)
    pred, cut = responses(data, True), responses(data, False)
    prop = data["reset/proposal"]
    g, c = prop["graph"], prop["negative"]
    wave, time = numbers(g["wave"]), numbers(g["clock"])
    check(len(wave) == len(time) == g["order"] == 10 and c["order"] == 14, "Taylor degrees")
    a, b = numbers(g["W"])
    tw, tc, j = numbers(g[k] for k in ("numerator_tail", "clock_tail", "clock_gain"))
    w0, t0, j0 = numbers(c[k] for k in ("wave", "clock", "clock_gain"))
    transfer = data["reset/transfer"]
    caps = numbers(data["flow/launches"]["negative"])
    rows = zip(pairwise(EDGES), transfer["steps"]["negative"], transfer["computed"]["negative"],
               data["reset/groups"]["negative"], caps, strict=True)
    # lo and hi are the actual multiplier endpoints. Using these tighter
    # limits absorbs the final decimal rounding in the stored reset fields.
    for interval, step, printed, budget, cap in rows:
        check(numbers(step["x"]) == interval and len(step["predecessors"]) == 4, "phase group")
        v = STEP*interval[1]
        r = v/lo**4
        h = B + 105*Q("1.85e-17")*r + Q(".015")*r*r
        for stored in step["predecessors"]:
            check(r < CAP and h+B < Q("1e-11"), "strict predecessor input")
            ratio = r/Q(".00075")
            tail = ratio**10/(1-ratio)
            loss = tc*tail + sum(x*r**i for i, x in enumerate(time))
            path, end, cost = pred(r, h+B, loss)
            h = cost + tw*tail + sum(x*r**i for i, x in enumerate(wave)) + j*loss
            current = (r, path, end, loss, h)
            check(all(x <= y for x, y in zip(current, numbers(stored), strict=True)), "reset step")
            r *= m
        drift = v*max((m/lo)**4-1, 1-(m/hi)**4)
        h += B + drift*(a+(r+v)*b)
        check(h <= Q(step["input"]) < Q("1e-11"), "cut input")
        price = cut(interval[1]/24, h, t0)[2] + 41*w0+j0*t0 + 41*Q("1e-14")
        check(0 < price <= Q(printed) <= Q(budget) <= cap and
              Q(printed)/cap < Q(".733103"), "launch budget")
    return caps


def guards():
    raw = pinned("paper/stage4_transfer/strict-guards.csv.gz", TRACE_PIN)
    rows = csv.reader(gzip.decompress(raw).decode("ascii").splitlines())
    check(next(rows) == ["branch", "group", "bin", "chart", "part", "parts", "subdivisions",
                         "return_code", "guard", "max_error"], "guard header")
    return (row for row in rows if row[0] == "m")


def hex_number(token):
    """Positive normal hexadecimal dyadic emitted by float.hex()."""
    sig, exponent = token.split("p")
    check(len(sig) == 17 and sig.startswith("0x1.") and -1022 <= int(exponent) <= 1023,
          "guard encoding")
    return Q(int("1"+sig[4:], 16))*Q(2)**(int(exponent)-52)


def late(data, caps, trace):
    release = data["flow/paths"]
    paths = [row for row in release if row["tag"] == "m"]
    check(len(caps) == 14 and len(paths) == 112, "negative path count")
    first, last, chart_count = Q(1), Q(0), 0
    best_q = best_w = usage = (Q(0), None)
    for index, row in enumerate(paths):
        group, tile = divmod(index, 8)
        key = group, tile
        check((row["group"], row["bin"]) == key and row["bins"] == 8 and
              Q(row["launch"]) == caps[group] and row["sub"] == [2,4] and
              row["retries"] == 0 and row["status"] == "PASS" and row["miss"] is None, key)
        p, f, e = (numbers(row[k]) for k in ("peak", "final", "edge"))
        check(len(p) == 22 and len(f) == 2 and len(e) == 4 and
              f[0] <= p[0] and f[1] <= p[1] and max(p[:2]) == p[8] and
              p[9] > Q(1,20) and p[10] < 35 and p[11] < 83 and p[12] < 7, "path chart")
        check(p[13] < Q(".199137") and p[14] < Q(".339005") and
              0 < p[16] <= p[15] < Q(".518263") and p[17] == 0, "late joint strip")
        check(0 < e[0] <= p[18] and 0 < e[1] <= p[19] <= p[11] and
              0 < p[20] <= e[2] <= e[3] <= p[21] < 1, "terminal enclosure")
        lo, hi = EDGES[group:group+2]
        a, b = (Q(3,16), Q(3,8)) if group == 0 else (lo, hi)
        check(0 <= a <= lo < hi <= b <= 24, "prefix covers group")
        sub = a/(b-a), 24/(b-a)
        check(all(v.denominator == 1 for v in sub), "prefix restriction")
        n = 320 if group < 3 else 275 if group < 5 else 230
        peak = Q(0)
        for j in range(120+n):
            chart, (part, parts), split = ((f"mstart0:{j}", sub, 2) if j < 120
                                          else (f"m{group}:{j-120}", (tile, 8), 4))
            expected = ["m", group, tile, chart, part, parts, split, 0]
            line = next(trace, [])
            check(len(line) == 10 and line[:8] == list(map(str, expected)), "guard schedule")
            bound, err = map(hex_number, line[-2:])
            check(0 < err < bound, "strict guard")
            peak = max(peak, err)
            usage = max(usage, (err/bound, (group, tile, chart)))
            chart_count += 1
        check(peak == p[8], "guard peak")
        tau = Q(120+4*n, 500)
        # Taylor with positive order-12 remainder, then the eighth power.
        factor = sum((-tau/8)**j/factorial(j) for j in range(12))
        check(0 < factor < 1, "attenuation")
        first, last = min(first, e[2]), max(last, e[3])
        best_q = max(best_q, (e[0], key))
        best_w = max(best_w, (e[3]*e[1]/factor**8, key))
    check(next(trace, None) is None and chart_count == 42080, "late schedule")
    check(usage[0] <= Q(".647370705174"), "guard fraction")
    check(Q(".01055762036") < first <= last < Q(".048638187"), "radius")
    check(best_q[0] < Q(".108707047") and best_w[0] < Q(".79315664"), "weak cut")
    return chart_count, first, last, best_q, best_w, usage


def outward(x, lower=False):
    k = x*10**12//1 if lower else -(-x*10**12//1)
    return f"{k//10**12}.{k%10**12:012d}"


def main():
    data = inputs()
    count, first, last, q, w, usage = late(data, budgets(data), guards())
    print("14 closed groups, 56 predecessor applications and 112 negative paths")
    print(count, "accepted slabs. Largest error/guard <=", outward(usage[0]), "at", usage[1])
    print(outward(first, lower=True), "<= R_w/R_c <=", outward(last))
    print("Core |Q| <=", outward(q[0]), "at", q[1])
    print("R_w sup|w| <=", outward(w[0]), "at", w[1])
    print("PASS given the flow, reset, strip and upstream enclosures.")


if __name__ == "__main__":
    main()
