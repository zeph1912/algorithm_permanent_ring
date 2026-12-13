"""Integer costs and two exact certificates. Decimal strings denote rationals."""
from dataclasses import dataclass
from fractions import Fraction
from math import prod


@dataclass(frozen=True)
class Rule:
    r: int
    c: str
    z: str
    A: int
    W: int
    L: int
    D: int
    p: int

    def fee(self, u):
        return max(0, self.W * (u - 1) - self.L) if u <= self.r else self.D


@dataclass(frozen=True)
class Certificate:
    M: int
    G: int
    rules: tuple

    def budgets(self, n):
        return tuple((self.G - a.A) * n for a in self.rules)

    def classify(self, sizes):
        B = self.budgets(sum(sizes))
        for i, rule in enumerate(self.rules):
            if sum(rule.fee(u) for u in sizes) <= B[i]:
                return i
        raise ValueError("uncovered partition")


MAIN = Certificate(1000000, 988737, (
    Rule(3, "1.13475", ".01491", 333779, 2891643, 182374, 6067577, 21755),
    Rule(21, "1.77492", ".008681", 843827, 367881, 827753, 6847924, 110407),
    Rule(598, "1.96808", ".00000001", 976789, 46802, 976788, 27000000, 867838),
))
SMALL = Certificate(10000, 9889, (
    Rule(3, "1.13475", ".01491", 3338, 28917, 1823, 60676, 218),
    Rule(21, "1.77492", ".008681", 8439, 3679, 8277, 68480, 1104),
    Rule(598, "1.96808", ".00000001", 9768, 469, 9767, 270300, 8678),
))


def series(y):
    """Return rational lower and upper bounds on ln(y) for 1 <= y <= 2."""
    assert 1 <= y <= 2
    v = (y - 1) / (y + 1)
    low = sum(2 * v**k / k for k in range(1, 40, 2))
    return low, low + 2 * v**41 / (41 * (1 - v*v))


LOG2 = series(Fraction(2))


def log_interval(x):
    """Use x = y * 2**k, paying attention to negative k."""
    assert x > 0
    k = x.numerator.bit_length() - x.denominator.bit_length()
    if x < Fraction(2)**k:
        k -= 1
    a, b = series(x / Fraction(2)**k)
    p, q = sorted(k * v for v in LOG2)
    return a + p, b + q


def verify(cert):
    M, G, rules = cert.M, cert.G, cert.rules
    low2, high2 = LOG2
    assert sum(a.p for a in rules) == M
    assert 0 < G < M and [a.r for a in rules] == sorted(a.r for a in rules)
    print("M", M, "G", G, "budgets per row", *cert.budgets(1))
    for a in rules:
        c, z = Fraction(a.c), Fraction(a.z)
        assert 1 < c < 2 and 0 < z < 1
        assert a.p > 0 and 0 < a.A < G and min(a.W, a.L, a.D, a.r) > 0
        assert a.fee(1) == 0 and a.fee(a.r) <= a.D
        lc, uc = log_interval(c)
        margins = (a.A*low2 - M*(uc + log_interval(1 + z/(c-1))[1]),
                   a.W*low2 + M*log_interval(c-1)[0],
                   M*lc - a.L*high2,
                   a.D*low2 + M*log_interval(z)[0])
        print("cutoff", a.r, "log margins in millionths, rounded down",
              *(v * 10**6 // 1 for v in margins))
        assert min(margins) >= 0
    # Costs are all constant beyond the last cutoff.
    gaps = [G*M*u - sum(a.p * (a.A*u + a.fee(u)) for a in rules)
            for u in range(1, rules[-1].r + 2)]
    slope = G*M - sum(a.p*a.A for a in rules)
    print("minimum slack", min(gaps), "at size", gaps.index(min(gaps))+1,
          "tail slack slope", slope)
    assert min(gaps) >= 0 and slope >= 0
    print("leading counter coefficient", prod(cert.budgets(1)))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without python -O")
    for cert in MAIN, SMALL:
        verify(cert)
    assert MAIN.G * LOG2[1] < MAIN.M * log_interval(Fraction("1.9845"))[0]
    print("2^(988737/1000000) < 1.9845")
    print("difference in exponents", Fraction(SMALL.G, SMALL.M)-Fraction(MAIN.G, MAIN.M))
    print("old / capped (floor)", 3*(7*MAIN.M)**3 // prod(MAIN.budgets(1)))
    print("capped / small (floor)", prod(MAIN.budgets(1)) // prod(SMALL.budgets(1)))
