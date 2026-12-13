"""Check every monomial over Z for small orders, including all cancelling terms."""
from itertools import permutations
from abp import Program
from charges import MAIN, SMALL


class Poly(dict):
    # Monomials are sorted tuples of variable indices. The empty tuple is 1.
    def __add__(self, other):
        z = Poly(self)
        for m, k in other.items():
            z[m] = z.get(m, 0) + k
            if z[m] == 0:
                del z[m]
        return z

    def __neg__(self):
        return Poly((m, -k) for m,k in self.items())

    def __mul__(self, other):
        z = Poly()
        for m, k in self.items():
            for p, v in other.items():
                q = tuple(sorted(m+p))
                z[q] = z.get(q, 0) + k*v
        return Poly((m, k) for m, k in z.items() if k)


def inspect(g):
    emitted = set()
    for a, b, w in g.edges:
        assert 0 <= a < g.vertices and 0 <= b < g.vertices
        assert a != 1 and b != 0 and a != b and b not in emitted
        assert w in (-1,1) or (len(w) == 2 and all(0 <= i < g.n for i in w))
        emitted.add(a)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without python -O")
    print("scale n vertices edges nonzero_monomials")
    for n in range(7):
        X = [[Poly({(i*n+j,): 1}) for j in range(n)] for i in range(n)]
        expected = {tuple(i*n+j for i,j in enumerate(p)): 1 for p in permutations(range(n))}
        for cert in MAIN, SMALL:
            g = Program(n, cert)
            inspect(g)
            out = g.evaluate(X, Poly(), Poly({():1}))
            assert out == expected
            print(cert.M, n, g.vertices, len(g.edges), len(out), flush=True)
