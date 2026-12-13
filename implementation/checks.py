"""Independent exact checks for the signed graph. Run without -O."""
from collections import Counter
from functools import lru_cache
from itertools import permutations
from math import comb, factorial, prod
from random import Random
from charges import MAIN, SMALL
from permanent import (compile_order, completions, contributions, exact_binary,
                       permanent, product, terminal)


def direct(X):
    return sum(prod(row[j] for row, j in zip(X, p)) for p in permutations(range(len(X))))


def ryser(X):
    n = len(X)
    total = 0
    for mask in range(1 << n):
        columns = [j for j in range(n) if mask >> j & 1]
        total += (-1)**(n-len(columns)) * prod(sum(row[j] for j in columns) for row in X)
    return total


def partitions(n):
    """Partitions of distinct labels, represented as disjoint bit masks."""
    if not n:
        yield ()
        return
    bit = 1 << (n-1)
    for P in partitions(n-1):
        yield P + (bit,)
        for j, block in enumerate(P):
            yield P[:j] + (block | bit,) + P[j+1:]


def class_oracle(X, cert):
    """Expand all set partitions, summing each block over centres independently."""
    n = len(X)
    @lru_cache(maxsize=None)
    def weight(mask):
        rows = [i for i in range(n) if mask >> i & 1]
        k = len(rows)-1
        return ((-1)**k * factorial(k) *
                sum(prod(X[i][j] for i in rows) for j in range(n)))
    out = [0, 0, 0]
    for P in partitions(n):
        i = cert.classify([mask.bit_count() for mask in P])
        out[i] += prod(weight(mask) for mask in P)
    return tuple(out)


def binary_suite():
    print("n matrices histogram_by_number_of_ones_in_ascending_order")
    for n in range(5):
        hist = Counter()
        for mask in range(1 << (n*n)):
            X = [[(mask >> (i*n+j)) & 1 for j in range(n)] for i in range(n)]
            v = direct(X)
            assert v == ryser(X) == exact_binary(X) == exact_binary(X, SMALL), (n, mask)
            hist[mask.bit_count()] += 1
        assert all(hist[m] == comb(n*n, m) for m in range(n*n+1))
        print(n, sum(hist.values()), *[hist[i] for i in range(1+n*n)], flush=True)


def examples(n):
    rng = Random(20261212 + n)
    for f in (lambda i,j: 1, lambda i,j: 0, lambda i,j: int(i == j),
              lambda i,j: int(i != j), lambda i,j: int(i+j < n),
              lambda i,j: int(i < n-1 or j == 0),
              lambda i,j: int(i >= n//2+1 or j < n//2),
              lambda i,j: int((i+j) % 2), lambda i,j: (-1)**(i+j),
              lambda i,j: (i+1)*(2-j), lambda i,j: 257 if i == j else -256,
              lambda i,j: (i-j)**3):
        yield [[f(i, j) for j in range(n)] for i in range(n)]
    for bound in [1, 1, 2, 9, 30]:
        yield [[rng.randint(0 if bound == 1 else -bound, bound)
                for j in range(n)] for i in range(n)]


def matrices():
    print("case n nonzeros integer_output class1 class2 class3")
    for n in range(5,11):
        for index, X in enumerate(examples(n)):
            value = ryser(X)
            cols = contributions(X)
            assert sum(cols) == value
            if n <= 8 or index == 0:
                assert cols == class_oracle(X, MAIN)
            for cert in MAIN, SMALL:
                assert permanent(X, cert) == value
                for q in (2, 6, 97, 1024):
                    assert permanent(X, cert, q) == value % q
                if all(x in (0,1) for row in X for x in row):
                    assert exact_binary(X, cert) == value
            print(index, n, sum(x != 0 for row in X for x in row), value, *cols)
        for cert in MAIN, SMALL:
            print("graph", cert.M, n, *[(g.vertices, len(g.edges), len(g.ends))
                                         for g in compile_order(n, cert)], flush=True)


def shapes(n, top):
    if n == 0:
        yield ()
    for u in range(1, min(n, top)+1):
        for tail in shapes(n-u, u):
            yield (u,) + tail


def profile(sizes, cert):
    B = cert.budgets(sum(sizes))
    good = []
    for i, rule in enumerate(cert.rules):
        direct_sizes = [u for u in sizes if u <= rule.r]
        h = len(sizes)-len(direct_sizes)
        paid = tuple(min(B[j]+1, sum(cert.rules[j].fee(u) for u in direct_sizes))
                     for j in range(i+1))
        if terminal(cert.rules, B, paid, [0]*h + [1]):
            good.append(i)
    assert good == [cert.classify(sizes)], (sizes, good)
    return good[0]


def profiles():
    extra = [(22,)+(2,)*13, (599,)*4, (1000003,), (3,4,21,22,598,599),
             (600,)+(21,)*70+(3,)*310, ((600,)+(21,)*70+(3,)*310)*2]
    for cert in MAIN, SMALL:
        hits = Counter(profile(shape, cert) for n in range(41) for shape in shapes(n, n))
        print("profile checks", cert.M, sum(hits.values()), [hits[i] for i in range(3)])
        assert sum(hits.values()) == 215308
        for shape in extra:
            print("extra profile", cert.M, sum(shape), "assigned to", profile(shape, cert)+1)
        for rule in cert.rules:
            assert rule.fee(rule.r) <= rule.fee(rule.r+1)
            for h in range(5):
                # Equality passes the current test and disqualifies any later class.
                B = (rule.D*h, 0)
                p = [0]*h + [1]
                assert terminal((rule,rule), B, (0,), p) == 1
                assert terminal((rule,rule), (B[0], B[0]), (0,0), p) == 0
                assert terminal((rule,rule), (B[0], B[0]), (1,0), p) == 1


def cycles():
    for r, n in ((3,100), (21,100), (598,1200)):
        rows = completions(n, r)
        # Insert the last label in a cycle or form a new shortest cycle.
        other = [[1]]
        for t in range(1, n+1):
            a = [0]*(1+t//(r+1))
            for h, x in enumerate(other[-1]):
                a[h] -= (t-1)*x
            if t > r:
                f = (-1)**r * prod(range(t-r, t))
                for h, x in enumerate(other[t-r-1]):
                    a[h+1] += f*x
            assert tuple(a) == rows[t]
            assert sum(map(abs,a)) <= factorial(t)
            other.append(a)
        u = r+1
        same = product(rows, [2*u])
        split = product(rows, [u,u])
        assert same[1] != 0 and split[1] == 0
        assert same[2] == comb(2*u,u) * split[2] // 2
        print("cycle check and two-block test", r, n+1)
    # Test a real class-3 terminal with two deferred blocks sharing a centre.
    for cert in MAIN, SMALL:
        sizes = [21]*140 + [3]*620
        paid = tuple(min(B+1, sum(a.fee(u) for u in sizes))
                     for a,B in zip(cert.rules,cert.budgets(6000)))
        p = product(rows, [1200])
        expected = sum(p[h] for h, tail in [(1,[1200]),(2,[600,600])]
                       if cert.classify(sizes+tail) == 2)
        assert p[1] and p[2] and expected == p[1]+p[2]
        assert terminal(cert.rules,cert.budgets(6000),paid,p) == expected
        print("class 3, n=6000, one fibre with h=1 and h=2", cert.M, "pass")


if __name__ == "__main__":
    import sys
    if not __debug__:
        raise SystemExit("Run without python -O")
    actions = {"binary":binary_suite, "matrices":matrices, "profiles":profiles, "cycles":cycles}
    actions[sys.argv[1]]()
