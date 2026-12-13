# Attribution and license

*A Three-Block Algorithm for Computing the Permanent over Commutative Rings*  
Zhihao Yao (NJIT), Zhiwen Wang (NJIT), and Sichao Liu (Independent Researcher)

The directory `base/anc` reproduces Radu Curticapean's *Lean companion to Get Permanent Results Faster by Counting Stars*, version 1.0.1, released 2 November 2026, from the [versioned arXiv source archive](https://arxiv.org/src/2611.03636v1). The archive SHA-256 is `4c27f6859cbc7e8089e2b7ea0cb5401ef7e111192cf407f7aa654e895c0b8b70`. The original copyright, citation, provenance, third-party notices and verification files are unchanged.

Copyright © 2026 Radu Curticapean for the original material including the local Monomial modules.

The adapted development in `lean`, its additional proof modules, the verification scripts and the documentation in this distribution are made available under the **Creative Commons Attribution-NonCommercial-ShareAlike 4.0 International** license. This distribution carries a noncommercial restriction. The [license summary](https://creativecommons.org/licenses/by-nc-sa/4.0/) and the [full legal code](base/anc/LICENSES/CC-BY-NC-SA-4.0.txt) are available with the sources. This adaptation does not imply endorsement by the upstream author.

The contributors to this artifact modified the formalization on 12 December 2026. The changes replace the threshold schedule with three cost tests, add capped counters, prove pruning and count reachable labels, factor terminal polynomials, and derive new size and recovery theorems. The file `changes.tsv` compares the two source trees. A missing upstream module is omitted from the adapted import closure. It remains in the reference tree.

Lean, mathlib and their dependencies retain their own licenses. They are fetched separately. See `base/anc/THIRD_PARTY.txt` and the pinned `lean/lake-manifest.json`.
