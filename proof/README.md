# Lean proof for *A Three-Block Algorithm for Computing the Permanent over Commutative Rings*

Zhihao Yao (NJIT), Zhiwen Wang (NJIT), and Sichao Liu (Independent Researcher)

Using the main parameters in Table 2, the proof constructs an elementary algebraic branching program of size at most

    14 · 40 · 603 · 654958³ · (n+1)⁶⁰⁷ · 2^(988737 n / 1000000).

The graph depends only on the order. For any commutative ring with identity its output is the permanent of the supplied matrix. The binary corollary recovers the integer answer from this same construction modulo the least power of two strictly greater than n!.

The project in `lean/` is the adapted proof. The unchanged companion in `base/anc/` records precisely which parts of Radu Curticapean's work were used. The two directories have different theorems. Building the second directory alone proves the upstream bound.

## Rebuild

Install Git, Python 3.10 or later, Make and Lean via elan. The pinned toolchain is Lean 4.34.1. Run these commands from the `proof/` directory.

```sh
make setup
make verify
make replay
```

The first command downloads the mathlib cache and dependencies for the pinned revisions. An existing Lake package cache can be reused. The verification command checks the upstream 88-entry manifest, scans local sources, recompiles every local module and inspects the axiom reports. The build driver runs the Lean compiler directly in Lake's environment in import order. Its default is three compiler processes. Use `JOBS=1 make verify` on a memory-constrained machine. A one-command rebuild on a fresh machine with the prerequisites is `make setup verify replay`, in that order without parallel Make.

`make replay` is an additional kernel check of the compiled local declarations with Lean's own `leanchecker`. It uses the installed dependencies as imports. It is neither a different proof assistant nor a recheck of all mathlib declarations from an empty environment.

For the recorded build see `verification.log`. It compiled 69 local modules and reported 29 distinct axiom checks, all subsets of `propext`, `Classical.choice` and `Quot.sound`. The transcript includes nonfatal Lean linter diagnostics. Order of parallel compiler messages can vary. The output of the kernel replay is in `replay.log`.

## Where to read

| Claim | File or declaration under `lean/` |
|---|---|
| Abstract graph, elementary labels, path semantics and size | `Permanent/ABP.lean` |
| Integer costs, logarithmic inequalities and the finite last cutoff | `Charges.lean` and `Strategies.lean` |
| Concrete transitions, saturation and acceptance | `Permanent/ClassAutomaton.lean` |
| Rejection has zero continuation | `Permanent/RejectedContinuation.lean`, `stateContinuation_zero_of_budget` |
| Realization and correct filtered graph | `Permanent/StateContinuation.lean` and `Permanent/DirectGraphCorrect.lean` |
| Forced prefix, direct charges and bound on the actual reachable states | `Slices.lean`, `ReachBound.lean`, `policy_bound` |
| Partitions within fibers, accepted coefficients and recurrence | `FibreProof.lean`, `TerminalBridge.lean` and `CompletionDP.lean` |
| Binet–Minc, assignment and elementary graph assembly | `Permanent/MultiscaleABP.lean`, `permanent_eq_policy_sum` and `three_policy_abp` |
| Explicit and asymptotic theorems | `Permanent/MainTheorem.lean`, `Permanent.explicit_abp` and `Permanent.main_abp` |
| Extension to arbitrary universes and binary recovery | `Binary.lean`, `Permanent.ring_abp` and `Permanent.binary_recovery` |
| Printed statements and axiom dependencies | `Audit.lean` |

The third direct fee agrees with the linear formula through 598, then stays at 27,000,000. In `Charges.lean` the preliminary upper envelope continues linearly. `Strategies.lean` proves that clipping it preserves coverage. Only the clipped rule is used in the final graph. The procedure for direct blocks uses a single transition for a whole subset with the least free row. This makes the outdegree polynomial with a large fixed degree.

The correctness proof defines the terminal edge by a finite signed sum. The theorem `ClassData.directCompletion_polynomial` proves equality with the accepted coefficients for every reachable full state of the same graph. `CompletionDP.zero` and `CompletionDP.recurrence` have no outstanding relabeling premise. The size proof only requires a magnitude bound on the terminal integer.

## Scope

Lean proves existence, size and correctness of the graph family, the terminal identities and exact residue recovery. The uniform construction time, the lower polynomial overhead of incremental block growth, the bit-operation analysis, and the smaller-counter parameters in Table 3 (exponent 0.9889) are proved in the paper outside Lean. The Python evaluator in [implementation](../implementation/README.md) is tested separately.

See `NOTICE.md` for the adaptation history and CC BY-NC-SA 4.0 terms.
