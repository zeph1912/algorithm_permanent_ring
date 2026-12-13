"""Build a single elementary graph independent of the input ring and matrix."""
from charges import MAIN
from permanent import compile_order


class Program:
    """Edge order is a valid evaluation schedule. Vertices 0 and 1 are source and sink."""

    def __init__(self, n, cert=MAIN):
        if type(n) is not int or n < 0:
            raise ValueError("the order must be a nonnegative integer")
        self.n = n
        self.vertices = 2
        self.edges = []
        for graph in compile_order(n, cert):
            base = self.vertices
            self.vertices += graph.vertices
            self.edges.append((0, base, 1))
            for a, b, row, col, sign in graph.edges:
                u, v = a + base, b + base
                if sign < 0:
                    self.edges.append((u, self.vertices, -1))
                    u = self.vertices
                    self.vertices += 1
                self.edges.append((u, v, 1 if row < 0 else (row, col)))
            for a, weight in graph.ends:
                self._terminal(a + base, weight)

    def _terminal(self, at, weight):
        value = abs(weight)
        while value:
            if value & 1:
                self.edges.append((at, 1, -1 if weight < 0 else 1))
            value >>= 1
            if value:
                self.edges.extend([(at, self.vertices, 1)] * 2)
                at = self.vertices
                self.vertices += 1

    def evaluate(self, X, zero=0, one=1):
        """Use only +, unary - and * on ring elements. Pass the two ring identities."""
        if len(X) != self.n or any(len(row) != self.n for row in X):
            raise ValueError("matrix dimensions do not match the graph")
        y = [zero] * self.vertices
        y[0] = one
        units = {1: one, -1: -one}
        for a, b, label in self.edges:
            w = units[label] if isinstance(label, int) else X[label[0]][label[1]]
            y[b] = y[b] + y[a]*w
        return y[1]


if __name__ == "__main__":
    import argparse
    import json
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int)
    graph = Program(parser.parse_args().n)
    print(json.dumps({"order":graph.n, "vertices":graph.vertices,
                      "source":0, "sink":1, "edges":graph.edges}))
