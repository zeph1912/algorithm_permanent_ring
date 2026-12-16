# An $O^*(1.9845^n)$ Algorithm for the Permanent over Commutative Rings

Zhihao Yao (NJIT), Zhiwen Wang (NJIT), and Sichao Liu (Independent Researcher)

**Paper:** [arXiv:2612.20782](https://arxiv.org/abs/2612.20782)

This repository accompanies the paper. It contains the row-by-row algorithm, the parameter search and exact certificates, and a Lean proof of the whole-block construction.

A direct block starts at a prescribed row. How many more rows we add to that block determines how much it costs. Direct blocks and deferred blocks draw on the same budget. With the three strategies in Table 2, every partition fits at least one budget. Assigning it to the first budget that fits gives an exact algorithm using $O^*(2^{0.988737n})$ ring operations.

## Tables in the paper

| Table | Contents | Where to look |
|---|---|---|
| 1 | Partition admission, state retention and assignment rules | `classify` in [charges.py](implementation/charges.py), and `Graph` and `terminal` in [permanent.py](implementation/permanent.py) implement the rules in the final column. |
| 2 | Main parameters, exponent 0.988737 | `MAIN` in [charges.py](implementation/charges.py) and the [Lean proof](proof/README.md) |
| 3 | Smaller counters, exponent 0.9889 | `SMALL` in [charges.py](implementation/charges.py) |
| 4 | Exponential bases and leading coefficients of the counter bound | The lines beginning with `base` and `counter coefficient` in [tables.txt](search/tables.txt) |

## Start here

With Python 3.10 or newer, Make and a standard `diff` utility, run the following from the repository root.

```sh
make check
```

This verifies the release checksums and original companion manifest, regenerates the parameters in Tables 2 and 3 from the recorded grid, checks the analytic inequalities with rational intervals and runs the finite tests. It needs no network or external Python packages. The checks cover all binary matrices through order four, 102 larger examples, and full polynomial identities through order six. The matrix examples are correctness tests. They establish no runtime advantage over Ryser's algorithm.

To inspect the two partitions in the 48-row example and the calculations behind Tables 2–4, run `python3 search/tables.py`. To evaluate a small binary permanent directly, run

```sh
python3 implementation/permanent.py --binary '[[1,1,0],[0,1,1],[1,0,1]]'
```

The answer is 2.

## Reproduction commands

| Command at the repository root | What it does |
|---|---|
| `make integrity` | Check file hashes and compare both archived Lean logs with the list of local modules. This step does not compile proofs. |
| `make tables` | Regenerate the parameters in Tables 2 and 3 and the comparison in Table 4, then compare the output with `search/tables.txt`. |
| `make grid` | Optionally repeat the floating-point search and regenerate the two parameter sets from its output. See [search](search/README.md) for the pinned Python packages. |
| `make implementation` | Run all six computational checks. The [implementation guide](implementation/README.md) gives the individual commands and recorded outputs. |
| `make setup` | Fetch pinned Lean dependencies and the mathlib cache. This requires Git, elan, network access and several GB of disk space. |
| `make verify` | Recompile all 69 local Lean modules and audit the reported axioms. |
| `make replay` | Replay those compiled modules with the Lean kernel using `leanchecker`. Run this after `make verify`. |
| `make full` | Run `make check`, `make setup`, `make verify` and `make replay` in order. The optional grid search is separate. |

The default check and parameter generator use only Python's standard library. The optional grid run uses NumPy and SciPy. The Lean project pins Lean 4.34.1 and mathlib. See the [proof guide](proof/README.md) for exact theorem names, dependencies and logs.

## What the evidence covers

The main theorem concerns all matrix orders and arbitrary commutative rings with identity. The [Lean development](proof/lean/Permanent/MainTheorem.lean) proves the size and correctness of the whole-block graph for the parameters in Table 2. It also proves the terminal polynomial identities and exact binary recovery. The paper proves that merging partial histories preserves path weights in the incremental algorithm. The uniform construction time, bit-operation costs and the smaller-counter parameters in Table 3 are outside the formal proof. The Python program is a reference implementation.

Table 4 shows the tradeoff. The smaller counters in Table 3 reduce the leading coefficient of the counter bound and increase the exponential base. These figures measure neither running time nor the number of reachable states.

## License and attribution

The project code, search, certificates, proof adaptation, documentation and results in this release are distributed under [CC BY-NC-SA 4.0](LICENSE). This license restricts commercial use. The original Lean companion has the same license. Third-party tools and dependencies retain their own terms. See [NOTICE.md](NOTICE.md) for attribution, licenses and provenance.
