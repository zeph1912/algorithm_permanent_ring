"""Construct the two integer witnesses from the recorded exploratory grid.

The solver is used only to suggest points. This reconstruction makes the
nearby decimal and guard-unit choices explicit. All calculations below,
including the vertex search and decimal rounding tests, are rational.
"""
import argparse
from fractions import Fraction as F
from itertools import combinations
from math import ceil, floor, prod
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "implementation"))
from charges import LOG2, log_interval


def log2_bounds(q):
    a, b = log_interval(q)
    return min(y / x for x in LOG2 for y in (a, b)), max(y / x for x in LOG2 for y in (a, b))


def two_to_minus(w, places, up=False):
    """Round 2^(-w) to the specified grid, using certified log comparisons."""
    scale = 10**places

    def below(q):
        a, b = log2_bounds(q)
        if b < -w:
            return True
        if a > -w:
            return False
        raise ArithmeticError("ambiguous rounding boundary")

    lo, hi = 0, scale
    while hi - lo > 1:
        mid = (lo+hi)//2
        if below(F(mid, scale)):
            lo = mid
        else:
            hi = mid
    if up or below(F(2*lo+1, 2*scale)):
        return F(hi, scale)
    return F(lo, scale)


def seed_points(path):
    """Read the final mixture as printed, taking the decimals as rationals."""
    line = path.read_text().splitlines()[-1].split(' weights ')[1].split(' adversary')[0]
    groups = [[], [], []]
    for w, d, p in re.findall(r'\(([^,]+), ([^,]+), ([^)]+)\)', line):
        k = 2 if d == "inf" else (0 if F(w) >= 1 else 1)
        groups[k].append((F(w), None if k == 2 else F(d), F(p)))
    if not all(groups):
        raise ValueError("grid did not return the three expected groups")
    for k, rows in enumerate(groups):
        def mean(col):
            return sum(row[col]*row[2] for row in rows)/sum(row[2] for row in rows)
        c = 1 + two_to_minus(mean(0), 5, up=(k == 2))
        z = F(1, 10**8) if k == 2 else two_to_minus(mean(1), 5+k)
        yield c, z


def safe_ceil(q, scale):
    low, high = log2_bounds(q)
    a, b = ceil(scale*low), ceil(scale*high)
    if a != b:
        raise ArithmeticError("log interval straddles an integer")
    return a


def costs(seeds, M, target=None):
    rows = []
    for i, (c,z) in enumerate(seeds):
        A = safe_ceil(c*(1+z/(c-1)), M)
        W = safe_ceil(1/(c-1), M)
        L = -safe_ceil(1/c, M)
        D = safe_ceil(1/z, M)
        # Extra slack in the primary witness, kept to match the Lean proof.
        if M == 10**6:
            A += int(i < 2)
            L -= int(i == 1)
            D += int(i == 0)
        if i == 2:
            D = M * safe_ceil(1/z, 1)
            if target is not None:
                # Keep the same last cutoff after rescaling. Round D up to a hundred.
                D = 100 * ceil(F(max(D, (target-1)*W-L), 100))
        r = 1 + (D+L)//W
        assert W*(r-1)-L <= D < W*r-L
        rows.append((A,W,L,D,r))
    if target is not None:
        assert rows[-1][-1] == target
    return rows


def planes(rows):
    """Upper envelope before capping rule three. A constraint is a*x+b*y+c*g<=d."""
    R = rows[1][-1] + 1
    assert R > rows[0][-1] and (R-1)*rows[2][1] >= rows[2][2]
    for u in range(1, R+1):
        v = [u*A+(D if i<2 and u>r else max(0,(u-1)*W-L))
             for i,(A,W,L,D,r) in enumerate(rows)]
        yield v[0]-v[2], v[1]-v[2], -u, -v[2]
    v = [row[0] for row in rows]
    v[2] += rows[2][1]
    yield v[0]-v[2], v[1]-v[2], -1, -v[2]
    yield -1,0,0,0
    yield 0,-1,0,0
    yield 1,1,0,1


def det(A):
    (a,b,c),(d,e,f),(g,h,i) = A
    return a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)


def mixture(rows):
    """Minimize g by enumerating intersections of triples of bounding planes."""
    constraints = list(planes(rows))
    best = None
    for triple in combinations(constraints, 3):
        matrix = [list(row[:3]) for row in triple]
        den = det(matrix)
        if not den:
            continue
        numerators = []
        for j in range(3):
            B = [row[:] for row in matrix]
            for k in range(3):
                B[k][j] = triple[k][3]
            numerators.append(det(B))
        x, y, g = numerators
        if den < 0:
            x, y, g, den = -x, -y, -g, -den
        if all(a*x+b*y+c*g <= d*den for a,b,c,d in constraints):
            candidate = (F(g,den), F(x,den), F(y,den))
            if best is None or candidate < best:
                best = candidate
    if best is None:
        raise ValueError("no feasible vertex found")
    return best


def generate(seeds, M, target=None):
    rows = costs(seeds, M, target)
    g,x,y = mixture(rows)
    p = [round(M*x), round(M*y)]
    p.append(M-sum(p))
    assert min(p) > 0
    # After clipping, the ratios decrease beyond the last breakpoint.
    loads = [sum(q*(A+F(D if u>r else max(0,(u-1)*W-L),u))
                 for q,(A,W,L,D,r) in zip(p,rows))/M
             for u in range(1, rows[-1][-1]+2)]
    G = ceil(max(loads))
    print("M", M, "G", G, "uncapped LP objective (scaled)", g)
    print("continuous weights", x,y,1-x-y)
    print("i r c z A W L D p")
    table = []
    for i, ((c,z),(A,W,L,D,r),q) in enumerate(zip(seeds,rows,p),1):
        table.append((r,c,z,A,W,L,D,q))
        print(i, r, decimal(c), decimal(z), A, W, L, D, q)
    for i, (_,W,L,D,r) in enumerate(rows,1):
        print("threshold",i,"direct(r)",(r-1)*W-L,"<= D",D,"< direct(r+1)",r*W-L)
    print("counter coefficient",prod(G-a for a,*_ in rows))
    # Certify the six printed decimal places by bracketing the logarithm.
    def less(q):
        lo,hi = log2_bounds(q)
        if hi < F(G,M):
            return True
        assert lo > F(G,M)
        return False
    lo, hi = 10**6, 2*10**6
    while hi-lo>1:
        b = (lo+hi)//2
        if less(F(b, 10**6)):
            lo = b
        else:
            hi = b
    b = hi if less(F(lo+hi, 2*10**6)) else lo
    assert less(F(2*b-1, 2*10**6)) and not less(F(2*b+1, 2*10**6))
    print("base, nearest millionth", decimal(F(b,10**6)))
    return M,G,table


def decimal(q):
    """Format an exact terminating decimal without a float conversion."""
    n = 0
    while q.denominator != 1:
        q *= 10
        n += 1
        if n > 10:
            raise ArithmeticError("non-terminating or long decimal")
    s = str(q.numerator).zfill(n+1)
    return s[:-n]+"."+s[-n:] if n else s


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("run without -O")
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--grid", type=Path, default=HERE/"grid.log")
    opt = ap.parse_args()
    seeds = list(seed_points(opt.grid))
    primary = generate(seeds, 10**6)
    small = generate(seeds, 10**4, primary[2][-1][0])
    # The target witnesses enter only in this final comparison.
    from charges import MAIN, SMALL
    for result, reference in zip((primary,small),(MAIN,SMALL)):
        expected = [(r.r,F(r.c),F(r.z),r.A,r.W,r.L,r.D,r.p) for r in reference.rules]
        assert result == (reference.M,reference.G,expected)
    print("Both tables match the implementation.")
    print("Example: n q21 charge1 charge2 charge3 assigned_strategy")
    for shape in [[22]+[2]*13, [22,4]+[2]*11]:
        fees = [sum(r.fee(u) for u in shape) for r in MAIN.rules]
        print(sum(shape), sum(u>21 for u in shape), *fees, MAIN.classify(shape)+1)
