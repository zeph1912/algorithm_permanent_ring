"""A reference evaluator for the three block-cost strategies.

Whole-number arithmetic is the default. Supply a positive modulus for Z/qZ.
The compiled graph depends only on n and the certificate.
"""
from functools import lru_cache
from math import comb, factorial
from typing import NamedTuple
from charges import MAIN


def completions(n, r):
    """Dense coefficient lists, with a short zero polynomial for impossible sizes."""
    rows = [(1,)]
    facts = [factorial(t) for t in range(n+1)]
    for t in range(1, n+1):
        a = [0] * (1 + t // (r+1))
        for u in range(r+1, t+1):
            signed = (-1)**(u-1) * facts[u-1] * comb(t-1, u-1)
            for h, count in enumerate(rows[t-u]):
                a[h+1] += signed * count
        rows.append(tuple(a))
    return rows


def product(rows, counts):
    out = [1]
    for k in counts:
        if k == 0:
            continue
        new = [0] * (len(out) + len(rows[k]) - 1)
        for a, x in enumerate(out):
            for b, y in enumerate(rows[k]):
                new[a+b] += x*y
        out = new
    return out


def terminal(rules, budgets, paid, polynomial):
    """Select the h for which the current test is the first to pass."""
    i = len(paid) - 1
    lo = max([0] + [1 + (budgets[j]-paid[j]) // rules[j].D for j in range(i)])
    hi = (budgets[i]-paid[i]) // rules[i].D
    return sum(polynomial[lo:hi+1]) if hi >= lo else 0


class State(NamedTuple):
    mask: int             # covered rows
    counts: tuple         # marks per column
    paid: tuple           # capped charges
    size: int             # 0 for closed
    column: int           # -1 for closed


def moves(n, rules, budgets, i, st):
    """Emit (target, row, column, sign). A negative row denotes weight 1."""
    mask, counts, paid, u, v = st
    free = ((1 << n)-1) ^ mask
    if u:
        yield State(mask, counts, paid, 0, -1), -1, -1, 1
        if u == rules[i].r:
            return
        next_paid = tuple(min(budgets[j]+1, k + rules[j].fee(u+1) - rules[j].fee(u))
                          for j, k in enumerate(paid))
        while free:
            bit = free & -free
            free ^= bit
            yield State(mask | bit, counts, next_paid, u+1, v), bit.bit_length()-1, v, -1
    elif free:
        bit = free & -free
        row = bit.bit_length()-1
        for j in range(n):
            yield State(mask | bit, counts, paid, 1, j), row, j, 1
            # No nonempty marked fibre could complete when r >= n.
            if rules[i].r < n:
                inc = counts[:j] + (counts[j]+1,) + counts[j+1:]
                yield State(mask | bit, inc, paid, 0, -1), row, j, 1


class Graph:
    """The order of the edge list, not the assigned vertex numbers, is topological."""

    def __init__(self, n, cert, i):
        rules, budgets = cert.rules, cert.budgets(n)
        rule = rules[i]
        table = completions(n, rule.r)
        levels = [{} for _ in range(2*n+2)]
        levels[1][State(0, (0,)*n, (0,)*(i+1), 0, -1)] = 0
        self.vertices = 1
        self.edges = []
        self.ends = []
        for level in levels:
            for src, a in level.items():
                if not src.size and src.mask == (1 << n)-1:
                    weight = terminal(rules, budgets, src.paid, product(table, src.counts))
                    if weight:
                        self.ends.append((a, weight))
                    continue
                for dst, row, col, sign in moves(n, rules, budgets, i, src):
                    support = n - dst.counts.count(0)
                    if dst.paid[i] + rule.D*support > budgets[i]:
                        continue
                    layer = levels[2*dst.mask.bit_count() + (dst.size == 0)]
                    if dst not in layer:
                        layer[dst] = self.vertices
                        self.vertices += 1
                    self.edges.append((a, layer[dst], row, col, sign))
            level.clear()

    def evaluate(self, X, modulus=None):
        values = [0] * self.vertices
        values[0] = 1
        for a, b, row, col, sign in self.edges:
            if values[a]:
                w = 1 if row < 0 else sign * X[row][col]
                values[b] += w * values[a]
                if modulus:
                    values[b] %= modulus
        result = 0
        for a, w in self.ends:
            result += w * values[a]
            if modulus:
                result %= modulus
        return result


@lru_cache(maxsize=2)
def compile_order(n, cert=MAIN):
    return tuple(Graph(n, cert, i) for i in range(len(cert.rules)))


def contributions(X, cert=MAIN, modulus=None):
    if any(len(row) != len(X) for row in X):
        raise ValueError("expected a square matrix")
    if modulus is not None and (type(modulus) is not int or modulus < 1):
        raise ValueError("modulus must be a positive integer")
    return tuple(g.evaluate(X, modulus) for g in compile_order(len(X), cert))


def permanent(X, cert=MAIN, modulus=None):
    total = sum(contributions(X, cert, modulus))
    return total if modulus is None else total % modulus


def exact_binary(X, cert=MAIN):
    if any(a not in (0, 1) for row in X for a in row):
        raise ValueError("expected binary input")
    return permanent(X, cert, 1 << factorial(len(X)).bit_length())


if __name__ == "__main__":
    from argparse import ArgumentParser
    import json
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("matrix", help="square JSON array of integers")
    parser.add_argument("--binary", action="store_true", help="use exact binary recovery")
    opt = parser.parse_args()
    matrix = json.loads(opt.matrix)
    if not isinstance(matrix, list) or any(not isinstance(row, list) or
                                           any(type(a) is not int for a in row)
                                           for row in matrix):
        parser.error("expected an array of integer rows")
    print(exact_binary(matrix) if opt.binary else permanent(matrix))
