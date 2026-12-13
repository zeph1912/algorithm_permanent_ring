# Reconstructing the parameters in Tables 2 and 3

The search and the certificate serve different purposes. The numerical search suggested three groups of costs. It did not prescribe unique decimal parameters, integer weights or a finite third cutoff. The reconstruction below gives the main parameters in Table 2 and the smaller-counter parameters in Table 3. The same calculation gives the comparison in Table 4.

## Exact reconstruction

From the repository root, run

```sh
python3 search/tables.py
```

The input is the last line of `grid.log`. The script treats the printed decimals as rationals. It uses rational logarithm bounds from `implementation/charges.py` and compares the generated rows with the fixed implementation only at the end. The expected output is in `tables.txt`. Run `make tables` to compare it automatically and `make -C implementation charges` for the full independent check of the inequalities for the fixed tables.

1. Group the finite points according to whether $w\ge 1$ or $w<1$. Group points with infinite $d$ separately. Take mixture-weighted means of $w$ and of finite $d$ within each group.
2. Put $c=1+2^{-w}$ and $z=2^{-d}$. Choose nearby rational grid points. Round the first two $c$ values to the nearest five decimal places and the third upward at five decimal places. Round the first two $z$ values to five and six places, respectively. Give the third rule the positive marker $10^{-8}$ so the same logarithmic inequalities apply to all three. The script brackets each rounding decision by comparing logarithms using rational intervals.
3. Use ceilings for $A=M\log_2(c(1+z/(c-1)))$, $W=-M\log_2(c-1)$ and $D=-M\log_2 z$, and a floor for $L=M\log_2 c$. For the primary witness, add one unit to $A_1,A_2,D_1$ and subtract one from $L_2$. These explicit margins reproduce the constants in the Lean inequalities. They are discretionary choices. For rule three use $D_3=M\lceil-\log_2 z_3\rceil=27M$ in Table 2.
4. Compare the direct charge $[W(u-1)-L]_+$ with the constant deferred charge $D$. The largest integer size at which direct processing is no more expensive is $r=1+\lfloor(D+L)/W\rfloor$.

| Rule | Direct at $r$ | Deferred | Direct at $r+1$ before capping | Derived $r$ |
|---|---:|---:|---:|---:|
| 1 | 5,600,912 | 6,067,577 | 8,492,555 | 3 |
| 2 | 6,529,867 | 6,847,924 | 6,897,748 | 21 |
| 3 | 26,964,006 | 27,000,000 | 27,010,808 | 598 |

5. For the weight search only, keep the third direct charge uncapped. With mixture weights $(x,y,1-x-y)$ minimize the largest weighted cost per row $A_i+f_i(u)/u$. For $u\ge 22$ each term has the form $a+b/u$. Its mixture is bounded by the maximum at 22 and at infinity. The script builds the finitely many inequalities in $(x,y,g)$, including the probability simplex. It enumerates all triples of boundary planes, solves nonsingular triples by integer determinants, checks feasibility and retains the least objective $g$. This solves the auxiliary linear program for these fixed costs. No global optimality over costs or numbers of rules is asserted.
6. Round $Mx$ and $My$ to the nearest integers, assigning the remainder to the last weight. Cap the third charge at $D_3$. This can only lower each block cost, and bounds the sizes needed for atomic transitions. After rounding, take the ceiling of the maximum weighted cost per row as $G$. Check sizes 1 through 599. Beyond the last cutoff all fees are constant, so the maximum cannot increase. The independent integer checker also verifies the tail slope.
7. For Table 3, repeat at scale $10^4$ with the same decimal parameters and no unit margins. To retain the third cutoff, round the greater of $27M$ and the direct charge at 598 up to the next hundred. The result, 270,300, lies between 270,226 and 270,695. For both scales the script bounds the logarithms at the two adjacent half-millionth endpoints to certify rounding the exponential bases to six places.

To read the output, match the columns by name. The script prints `i r c z A W L D p` for both parameter sets. Table 2 orders these columns differently. Table 3 reuses $r_i,c_i,z_i$ and gives the additional column $G-A_i$, the budget per row. For each scale, the lines `base, nearest millionth` and `counter coefficient` give the last two columns of Table 4.

The original uncapped model and the finite last rule have different jobs. The first suggested weights. The proof and the program both use the second. The table generator recomputes every cutoff, including 598, from the prices at the main scale.

## Optional numerical search

The original grid search and transcript are `mix.py` and `grid.log`. To repeat the search with the recorded package versions, use a Python 3.12 environment and run from the root

```sh
python3 -m pip install -r search/requirements.txt
make grid
```

The solver starts with 160 logarithmically spaced $w$ values from 0.0005 to 8, and 75 finite $d$ values from 0.1 to 14.9 in steps of 0.2, plus infinity. It minimizes the maximum mixture cost across sizes 1 through 80 and the limiting cost. Each of six refinements places a finer grid around the previous positive-weight points. The row numbered 81 in the logged dual solution denotes the limit. This sampled optimization makes no assertion about unsampled sizes.

The fresh transcript is written to `.grid.tmp`. Solver tolerances can affect the proposed points. The target compares the reconstructed certificates with the archived output. The default `make check` uses the recorded grid, requires no solver and is unaffected by these variations.
