# Attribution and scope

*A Three-Block Algorithm for Computing the Permanent over Commutative Rings*  
Zhihao Yao (NJIT), Zhiwen Wang (NJIT), and Sichao Liu (Independent Researcher)

The project materials in this release are offered under the [Creative Commons Attribution-NonCommercial-ShareAlike 4.0 International license](https://creativecommons.org/licenses/by-nc-sa/4.0/). The repository includes the [complete legal text](LICENSE). The project includes the implementation, parameter search, certificates, adapted Lean proofs, tests, documentation and recorded results. The earlier standalone Python package was offered under MIT. This release leaves the terms of that earlier copy unchanged.

The algorithm builds on Radu Curticapean, *Get Permanent Results Faster by Counting Stars*, [arXiv:2611.03636v1](https://arxiv.org/abs/2611.03636v1). The proof includes his original companion version 1.0.1, copyright © 2026 Radu Curticapean, under CC BY-NC-SA 4.0. The [proof notice](proof/NOTICE.md) records the changes. The upstream source, manifest, provenance and license texts are preserved in [proof/base/anc](proof/base/anc).

The Lean toolchain, mathlib, Python, NumPy and SciPy are external dependencies. They retain their own licenses. The third-party notices and license texts in the upstream reference package are preserved under their original terms.

OpenAI's ChatGPT assisted with the mathematical development, implementation, proofs, checks and writing.
