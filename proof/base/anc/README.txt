PERMANENT ABP — LEAN COMPANION SOURCES, VERSION 1.0.1
Radu Curticapean — https://orcid.org/0000-0001-7201-9905

Companion to "Get Permanent Results Faster by Counting Stars".

The theorem quoted in the paper
==============================
Permanent/PaperQuote.lean proves Permanent.PaperQuote.main_abp, with the
same statement and definitions printed in the paper and its Lean appendix.
For every n there is an acyclic ABP G computing the permanent of every
integer n by n matrix, with
    G.vertices + G.transitions <= C (n+1)^d 2^(0.999994 n)
for fixed C > 0 and natural d. The wrapper permits integer constants.

It follows from Permanent.main_abp in Permanent/MainTheorem.lean.
That underlying theorem proves the stronger elementary-label statement:
one ABP works over every commutative ring, with labels consisting of matrix
variables, 0, 1, and -1. Size counts vertices plus edges. Its proposition
is Permanent.MainABPStatement in Permanent/ABP.lean.

Relation to the paper
=====================
The formalization checks an earlier construction using atomic stars and
a capped residual class, rather than the paper's current incremental-star
and stellar-nursery construction. Its exponent 0.999994 is stronger than
the paper's stated exponential saving of 10^-40. This package certifies
ABP existence and size. It does not formalize the current construction,
its uniform construction/evaluation time bounds, or the current appendix's
280-cutoff numerical certificate.

Installation and verification
=============================
Requirements: Git, Python 3.9 or newer, and elan (Lean's toolchain manager).
Network access is needed for the pinned Lean/mathlib dependencies and cache.
From this directory run:
    python3 verify_checksums.py
    lake exe cache get
    python3 check.py --full
On a POSIX system the last command can also be ./check.sh --full.

lean-toolchain pins Lean 4.34.1. lakefile.toml pins mathlib to the full Git
revision in MATHLIB_REVISION; lake-manifest.json pins transitive dependencies.
Keep the manifest; a normal reproduction does not require lake update.
The cache command obtains compiled external dependencies. The check command
compiles every bundled project module from source, including the six
Monomial dependencies and the theorem quoted in the paper, then runs Audit.lean.
No sibling repository or machine-specific dependency path is required.

The external mathlib cache and proof checking require several GB of disk
and RAM. On a memory-constrained POSIX host use:
    LEAN_NUM_THREADS=1 python3 check.py --full
Linter warnings may appear without affecting proof checking. The audit for
Permanent.main_abp must report only propext, Classical.choice, Quot.sound.
Audit.lean also checks the type of Permanent.PaperQuote.main_abp.
See VERIFICATION.txt and VERIFICATION.log for this package's test record.

Reading order
=============
Permanent/PaperQuote.lean: exact integer-matrix quotation and its proof.
Permanent/ABP.lean: elementary labels, graph semantics, target proposition.
Permanent/MainTheorem.lean: final proof of Permanent.main_abp.
Permanent/BinetMinc.lean and Monomial/: Binet--Minc identity and dependencies.
Permanent/ClassAssembly.lean: the class outputs sum to the permanent.
Permanent/BinaryConstant.lean, EdgeExpansion.lean, ClassExpansion.lean:
  elementary labels, substitution, and polynomial overhead.
Permanent/StateCounting.lean, StateRates.lean, SelectedStateBounds.lean:
  retained-state estimates and their parameter instantiation.
Permanent/LogIntervals.lean and RateCertificate.lean:
  rational logarithm bounds and the formalized numerical certificate.
Permanent.lean: root import of the full development, including PaperQuote.
Audit.lean: axiom reports and a type check of the quoted theorem.
scripts/generate_rate_certificate.py: optional rational-witness generator.
SHA256SUMS and verify_checksums.py: integrity check for the packaged files.

Trust and licensing
===================
The Lean kernel checks the proofs and numerical inequalities. There are
no sorry/admit placeholders or added axioms. Python only proposes rational
witnesses; it is not trusted by the proof, and regeneration is optional.
The checked-in RateCertificate.lean suffices to verify the formalized rate.
No native_decide is used.

The package contains source and documentation, without compiled artifacts,
dependency caches, Git histories, or working notes. Original material,
including the six bundled Monomial modules, remains CC BY-NC-SA 4.0.
See LICENSE.txt, THIRD_PARTY.txt, and LICENSES/ for the unchanged licenses.
CITATION.cff gives author and version metadata; cite the accompanying paper.
