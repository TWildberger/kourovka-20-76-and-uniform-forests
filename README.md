# The Kourovka Notebook Problem `20.76` (Pyber's Abelian Subgroup Bound) & Negative Edge Correlation in Uniform Spanning Trees (`Lean v4.36.0`)

Unconditional **Lean `v4.36.0`** formalization over 100% stock `Mathlib` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) of two solved research theorems in finite $p$-group theory and algebraic graph combinatorics, aligned character-for-character in theorem types with [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/tree/e59248cf36535a88c7294aab38b7e07d6efa4d07) commit `e59248cf36535a88c7294aab38b7e07d6efa4d07`.

## Verified Public Theorems (`comparator.json`)

1. **`Kourovka.Problem20_76.kourovka_20_76`** (Pyber, *Kourovka Notebook* Problem 20.76; refuted by Muliarchyk 2026, Proposition 6.1; upstream `Kourovka.«20.76»`):
   Disproves the assertion that if every abelian normal subgroup of a finite $p$-group $G$ has order at most $p^k$, then every abelian subgroup of $G$ has order at most $p^{2k}$. `Kourovka2076Proofs.lean` establishes **both** Muliarchyk's Proposition 6.1 finite $2$-group counterexample of order $2^{145}$ ($k = 42$, containing an elementary abelian subgroup of order $2^{85} > 2^{84}$, `exists_muliarchyk_prop_6_1_group`) **and** the existence of a smaller order-$2^{141}$ counterexample obtained by setting $(n, m, r) = (59, 11, 10)$ in Proposition 6.1's counting inequality ($k = 40$, containing an elementary abelian subgroup of order $2^{81} > 2^{80}$, `exists_order_2_pow_141_counterexample`; the smallest order found in the bounded search $1 \le n \le 120$, $1 \le m \le 40$, $2 \le r \le 25$, novelty unknown).
2. **`UniformForests.uniform_forests_negative_association.variants.spanning_tree`** (Kirchhoff 1847; Feder–Mihail 1992; Grimmett–Winkler 2004; upstream `UniformForests`):
   Proves pairwise negative edge correlation for uniformly random spanning trees of every finite simple graph $G = (V, E)$: for any distinct edges $e, f \in E(G)$,
   $$|\{T \le G : T \text{ is a tree},\ \{e, f\} \subseteq E(T)\}| \cdot |\{T \le G : T \text{ is a tree}\}| \le |\{T \le G : T \text{ is a tree},\ e \in E(T)\}| \cdot |\{T \le G : T \text{ is a tree},\ f \in E(T)\}|.$$

## Proof Architecture (`Kourovka2076Proofs.lean` & `UniformForestsProofs.lean`)

- **Involution-Twisted $\mathbb{F}_2$-Bilinear Semidirect-Product $2$-Groups & Grassmannian First-Moment Counting (`Kourovka2076Proofs.lean`):**
  Pure nilpotency-class-$2$ groups cannot refute Problem 20.76 because if $[G, G] \le Z(G)$ and $H \le G$ is abelian, then $H \cdot Z(G)$ is abelian and normal of order $\ge |H|$. Following Muliarchyk (2026), we construct the class-$2$ group $T(A)$ on $U \times U \times Z \times Z$ ($U = \mathbb{F}_2^n$, $Z = \mathbb{F}_2^m$) with multiplication $(u, v, z, w)(u', v', z', w') = (u + u', v + v', z + z' + B_A(u, v'), w + w' + B_A(v', u))$, twisted by the involutive automorphism $\sigma(u, v, z, w) = (v, u, w + B_A(v, u), z + B_A(u, v))$ to form $G(A) = T(A) \rtimes_\sigma C_2$ of order $2^{2n + 2m + 1}$:
  - The subgroup $H = \{(u, 0, z, w, \mathsf{false})\}$ is elementary abelian of order $2^{n + 2m}$.
  - For every abelian normal subgroup $B \trianglelefteq G(A)$, $\sigma$-invariance bounds the quotient projection $L \le U \times U$ of $B \cap T(A)$ by $\dim L \le 2 \dim(L \cap \Delta)$ where $X = \{x \in U : (x, x) \in L\}$ is totally isotropic for the alternating vector form $\Omega_A(x, y) = B_A(x, y) + B_A(y, x)$; moreover, whenever $B \not\le T(A)$, centralization against an outer element forces central elements $(0, 0, z, w) \in B \cap T(A)$ into the diagonal $z = w$, halving the central dimension from $2m$ to $m$.
  - Counting injective linear maps (`exists_no_isotropic_subspace`) via exact `Nat.card` fiber decomposition over `BilTuple n m` proves the existence of $A$ with no $r$-dimensional $\Omega_A$-isotropic subspace whenever $2^{n r} < \bigl(\prod_{i=0}^{r-1}(2^r - 2^i)\bigr) \cdot 2^{m \binom{r}{2}}$ — yielding both $(n, m, r) = (59, 13, 9)$ ($|G| = 2^{145}$) and $(59, 11, 10)$ ($|G| = 2^{141}$) with zero hardcoded matrices and zero `native_decide`.
- **Algebraic Matrix-Tree Theorem & Regularized $2 \times 2$ Weinstein–Aronszajn Inequality (`UniformForestsProofs.lean`):**
  Proves pairwise negative edge correlation for uniform spanning trees purely algebraically over `ℝ` without topological limits or multigraph contractions:
  1. **Rank-1 Affine Determinant Multilinearity (`det_add_smul_rankOne_field` & `det_weighted_sum_rank_one`):** Embeds $F[X]$ into `FractionRing F[X]` where $\det(X I + M)$ is monic (`Matrix.charpoly_monic`), applies `Matrix.det_add_replicateCol_mul_replicateRow` over `FractionRing F[X]`, and extracts the degree-$(|V|-1)$ coefficient of $\det\bigl(\sum_{g \in E} t_g(X)\, u_g u_g^{\mathsf{T}}\bigr)$ in $\mathbb{R}[X]$ to expand $\det\bigl(\sum_{g \in E} x_g\, u_g u_g^{\mathsf{T}}\bigr) = \sum_{S \in \binom{E}{|V|-1}} \bigl(\prod_{g \in S} x_g\bigr) \det\bigl(\sum_{g \in S} u_g u_g^{\mathsf{T}}\bigr)$.
  2. **Kirchhoff's Weighted Reduced-Laplacian Matrix-Tree Theorem (`det_edgeMat_sum_eq_tree_indicator`):** Permuting non-root vertices and $|V|-1$ tree edges by unique-path depth from a chosen root $r \in V$ makes the reduced oriented incidence matrix `incMat` unit lower-triangular up to sign (`Matrix.BlockTriangular.det`), proving $\det(B)^2 = 1$ on trees and $\det = 0$ on non-tree $(|V|-1)$-subsets because any non-tree graph with $|V|-1$ edges is disconnected, and the indicator vector of a connected component away from the root gives a nonzero kernel vector making the reduced Laplacian singular.
  3. **Regularized $2 \times 2$ Weinstein–Aronszajn Identity (`det_nonneg_mul_det_add_le`):** On $A_\varepsilon = \varepsilon I + A$ ($\varepsilon > 0$, positive definite by Cholesky-free quadratic-form positivity on `ℝ`), `Matrix.det_add_mul` expands $\det(A_\varepsilon) \det(A_\varepsilon + u u^{\mathsf{T}} + v v^{\mathsf{T}}) = \det(A_\varepsilon + u u^{\mathsf{T}})\det(A_\varepsilon + v v^{\mathsf{T}}) - \det(A_\varepsilon)^2 (u^{\mathsf{T}} A_\varepsilon^{-1} v)^2 \le \det(A_\varepsilon + u u^{\mathsf{T}})\det(A_\varepsilon + v v^{\mathsf{T}})$; an elementary polynomial bound at $\varepsilon \to 0^+$ (`eval_zero_nonneg_of_pos`) evaluates at $\varepsilon = 0$ to yield $N_{11}(N_{00} + N_{10} + N_{01} + N_{11}) \le (N_{10} + N_{11})(N_{01} + N_{11})$.

## Build & Multi-Kernel Audit

```bash
lake exe cache get
LEAN_NUM_THREADS=4 lake build Challenge Solution Audit
LEAN_NUM_THREADS=4 lake env leanchecker --fresh Solution
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
```

Axiom footprint verified at compile time by `Audit.lean`: strictly `[propext, Classical.choice, Quot.sound]`, with `0` `sorry`, `0` `admit`, and `0` `native_decide`.
