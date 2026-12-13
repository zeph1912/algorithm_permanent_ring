# A Three-Block Algorithm for Computing the Permanent over Commutative Rings

Zhihao Yao (NJIT), Zhiwen Wang (NJIT), and Sichao Liu (Independent Researcher)

An elementary algebraic branching program computes a permanent using paths with labels drawn from the entries of the matrix and the constants 1 and −1. Here one graph works for every commutative ring with identity. Its size is bounded by a polynomial in the order n times 2^(0.988737 n). The integer answer for a binary matrix is recovered exactly from one modular evaluation.

The starting point is the Binet–Minc identity and Radu Curticapean's [ordered-star construction](https://arxiv.org/abs/2611.03636v1). The first row of a direct block is forced. We charge the other rows according to how much freedom remains, and use the same budget for columns holding deferred rows. A partition belongs to the first of three strategies that can afford it. The program tracks the costs of earlier strategies only until they exceed their budgets.

This reference implementation is intended for checking identities and inspecting graphs at small orders. Its running time and memory grow rapidly. The theorem gives an asymptotic improvement. We have no evidence for a practical crossover with Ryser's formula.

## Run a small example

Use Python 3.10 or newer. The code has no third-party dependencies. The recorded checks used CPython 3.12.16.

```sh
python3 permanent.py --binary '[[1,1,0],[0,1,1],[1,0,1]]'
```

The output is 2. Omit `--binary` for arbitrary signed integers. To export the elementary graph for order three, run

```sh
python3 abp.py 3 > graph.json
```

The JSON object has 107 vertices and 161 edges. Vertices 0 and 1 are the source and sink. Each edge is a triple `[from,to,label]`. A pair `[a,v]` denotes the matrix entry at zero-based indices a and v. Integers ±1 denote constants. Parallel edges are significant. Evaluate the edges in file order, adding each weighted source value to its target. Vertex numbers are identifiers and need not increase along an edge.

For other coefficient rings, use `Program(n).evaluate(X, zero, one)` from `abp.py`. Supply immutable ring elements with addition, multiplication and unary negation. The evaluator never compares a ring element with zero. The polynomial example in `symbolic.py` uses a sparse dictionary for each ring element.

## Reproduce the results

Run `make check` from this directory. Each target regenerates a result and compares it byte for byte with the corresponding file under `results/`. A nonzero exit signals a mismatch. The commands in the last column print the full output without requiring Make. Leave Python assertions enabled.

| Target | What it checks | Command |
|---|---|---|
| `make charges` | Rational enclosures, integer inequalities, the affine tail, both counter bounds and the base 1.9845 | `python3 charges.py` |
| `make binary` | All 66,067 binary matrices through order four against permutations and Ryser, grouped by nonzero count | `python3 checks.py binary` |
| `make matrices` | 102 examples of orders 5–10 over the integers and modulo 2, 6, 97 and 1024. For Table 2, a separate partition expansion checks 70 examples | `python3 checks.py matrices` |
| `make profiles` | All 215,308 integer partitions through 40, cutoff boundaries, overflow and strict rejection | `python3 checks.py profiles` |
| `make cycles` | Independent cycle insertion, repeated centers and a terminal state for order 6000 | `python3 checks.py cycles` |
| `make symbolic` | Edge order and all coefficients of the polynomial over the integers for orders 0–6 | `python3 symbolic.py` |

The order-6000 test evaluates a completion polynomial for one prescribed state. It does not construct an order-6000 graph. The three columns of signed contributions in `matrices.txt` use the three strategies in Table 2. Lines beginning with `graph` give the scale, matrix order, and three triples counting states, transitions and nonzero terminal weights before elementary expansion. A fixed seed appears in `checks.py`.

## How the pieces fit

- `charges.py` defines `MAIN` (Table 2) and `SMALL` (Table 3). Table 4 compares the two exponential bases and the leading coefficients of the counter bound. The ratios in the output are rounded down and refer only to this bound.
- `permanent.py` builds one row at a time. When a cutoff is at least n, it omits marks because no nonempty marked column could finish. Its direct numerical evaluator keeps signed integer weights and optionally reduces after each addition. Python dictionaries are convenient for small checks. The deterministic time bound in the paper uses balanced search trees.
- `abp.py` splits negative variables and uses parallel edges to multiply by integer terminal constants. It builds the same graph for all input matrices of an order.
- `checks.py` and `symbolic.py` supply independent oracles for the numerical and symbolic outputs. They do not import the formal proof.

This release is covered by [CC BY-NC-SA 4.0](../LICENSE). The [formal proof](../proof/README.md) and [parameter generator](../search/README.md) are in the same repository.
