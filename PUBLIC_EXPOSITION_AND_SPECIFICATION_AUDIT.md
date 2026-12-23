# Public Exposition & Specification Audit — Kourovka Notebook Problem 20.76 (Pyber's Abelian Subgroup Bound) & Negative Edge Correlation in Uniform Spanning Trees

**Author:** Tyler Wildberger (ORCID: `0009-0004-8896-0539`)  
**Toolchain:** `leanprover/lean4:v4.36.0` · Stock `Mathlib` `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`  
**Upstream Reference:** `google-deepmind/formal-conjectures` commit `e59248cf36535a88c7294aab38b7e07d6efa4d07`

---

## 1. Mathematical Overview

### 1.1 Refuting Pyber's $p^{2k}$ Abelian Subgroup Bound (`Kourovka 20.76`)

Problem 20.76 of *The Kourovka Notebook* (posed by L. Pyber) asks:

> *Let $G$ be a finite $p$-group and assume that all abelian normal subgroups of $G$ have order at most $p^k$. Is it true that every abelian subgroup of $G$ has order at most $p^{2k}$?*

Classical results of Thompson and Ol'shanskii show that bounding abelian normal subgroups bounds the total order and abelian-subgroup rank of $G$ super-polynomially (and within class-$2$ $p$-groups, if $H \le G$ is abelian then $H Z(G)$ is abelian and contains $[G, G] \le Z(G)$, so $H Z(G) \trianglelefteq G$ has order $\ge |H|$, satisfying the much stronger bound $|H| \le p^k$). Consequently, any counterexample to Problem 20.76 must have nilpotency class at least $3$.

In September 2026, Kyrylo Muliarchyk ([Mu26, Proposition 6.1]) resolved Problems 20.75 and 20.76 negatively by constructing a nilpotency-class-$3$ finite $2$-group $G(A) = T(A) \rtimes_\sigma C_2$ of order $2^{2n + 2m + 1}$ from an $m$-tuple $A = (A_1, \dots, A_m)$ of $n \times n$ bilinear forms over $\mathbb{F}_2$. In `Kourovka2076Proofs.lean`, we formalize this construction and prove **both** Muliarchyk's Proposition 6.1 counterexample ($|G| = 2^{145}$) and a smaller order-$2^{141}$ counterexample obtained by setting $(n, m, r) = (59, 11, 10)$ in Proposition 6.1's counting inequality (novelty unknown):

1. **The Twisted Class-2 Base Group $T(A)$ and Outer Involution $\sigma$:**
   On $T(A) = U \times U \times Z \times Z$ with $U = \mathbb{F}_2^n$ and $Z = \mathbb{F}_2^m$, define
   $$(u_1, v_1, z_1, w_1) \cdot (u_2, v_2, z_2, w_2) = \bigl(u_1 + u_2,\; v_1 + v_2,\; z_1 + z_2 + B_A(u_1, v_2),\; w_1 + w_2 + B_A(v_2, u_1)\bigr).$$
   Over $\mathbb{F}_2$, the map $\sigma(u, v, z, w) = \bigl(v,\; u,\; w + B_A(v, u),\; z + B_A(u, v)\bigr)$ is an involutive group automorphism ($\sigma^2 = \mathrm{id}$, `sigmaMulAut`), yielding the semidirect product $G(A) = T(A) \rtimes_\sigma C_2$ (`MGroup A`) of order $2^{2n + 2m + 1}$ and exponent dividing $8$ (`mGroup_isPGroup`).
2. **Large Elementary Abelian Subgroup (`elemAbelianSubgroup`):**
   The subset $H = \{(u, 0, z, w, \mathsf{false}) : u \in U,\ z, w \in Z\}$ is closed under multiplication (since $v_2 = 0 \implies B_A(u_1, 0) = B_A(0, u_1) = 0$) and forms an elementary abelian subgroup of order $|H| = 2^{n + 2m}$.
3. **Normal Abelian Subgroup Dimension Dichotomy (`normal_abelian_card_le`):**
   Let $B \trianglelefteq G(A)$ be any abelian normal subgroup, and let $B_0 = B \cap T(A)$ with projection $L \le U \times U$ and central intersection $K = B_0 \cap Z(T(A)) \le \{0\} \times \{0\} \times Z \times Z$:
   - Conjugation by $(0, 0, 0, 0, \mathsf{true}) \in G(A)$ implies $L$ is invariant under $(u, v) \mapsto (v, u)$. In characteristic $2$, $(u + v, u + v) = (u, v) + (v, u) \in L \cap \Delta$, so $\dim_{\mathbb{F}_2} L \le 2 \dim_{\mathbb{F}_2} X$ where $X = \{x \in U : (x, x) \in L\}$.
   - Commutativity of elements lifting $(x, x), (y, y) \in L \cap \Delta$ forces $B_A(x, y) + B_A(y, x) = 0$, so $X$ is **totally isotropic** for the $m$-component alternating form $\Omega_A(x, y) = B_A(x, y) + B_A(y, x)$. If no $r$-dimensional subspace of $U$ is $\Omega_A$-isotropic, then $\dim X \le r - 1$ and $\dim L \le 2(r - 1)$.
   - **Case 1 ($B \le T(A)$):** $|B| = |L| \cdot |K| \le 2^{2(r - 1) + 2m}$.
   - **Case 2 ($B \not\le T(A)$):** Picking an outer element $g = (u_0, v_0, z_0, w_0, \mathsf{true}) \in B$, every central element $c = (0, 0, z, w, \mathsf{false}) \in K$ commutes with $g$, which forces $\sigma(0, 0, z, w) = (0, 0, w, z) = (0, 0, z, w)$, i.e. $z = w$! Thus $\dim K \le m$, and $|B| \le 2 \cdot |B_0| \le 2^{2(r - 1) + m + 1}$.
   Setting $k = \max(2r - 2 + 2m,\; 2r - 1 + m)$, we violate $2^{2k}$ whenever $n + 2m > 2k$.
4. **Exact Finite $\mathbb{F}_2$-Grassmannian Counting (`exists_no_isotropic_subspace`):**
   Counting pairs $(f, A)$ where $f : \mathbb{F}_2^r \hookrightarrow \mathbb{F}_2^n$ is injective linear and $\mathrm{im}(f)$ is $\Omega_A$-isotropic:
   - Each $r$-dimensional subspace has exactly $|\mathrm{GL}_r(\mathbb{F}_2)| = \prod_{i=0}^{r-1} (2^r - 2^i)$ ordered bases (`card_linear_equiv_self_f2`), while total injective linear maps number $\prod_{i=0}^{r-1} (2^n - 2^i) \le 2^{nr}$ (`card_injective_linear_f2`).
   - Fixing an injective $f$, $\Omega_A(f(e_i), f(e_j)) = 0$ for $1 \le i < j \le r$ imposes $m \binom{r}{2}$ independent $\mathbb{F}_2$-linear equations on $A \in (\mathrm{Mat}_{n \times n}(\mathbb{F}_2))^m$, cutting the fiber size by $2^{m \binom{r}{2}}$.
   - Whenever $2^{nr} < |\mathrm{GL}_r(\mathbb{F}_2)| \cdot 2^{m \binom{r}{2}}$, strictly fewer than $|\mathrm{BilTuple}\ n\ m|$ tuples admit an $r$-dimensional isotropic subspace! Both $(n, m, r) = (59, 13, 9)$ ($|G| = 2^{145}$, $k = 42$, $|H| = 2^{85} > 2^{84}$) and $(n, m, r) = (59, 11, 10)$ ($|G| = 2^{141}$, $k = 40$, $|H| = 2^{81} > 2^{80}$) satisfy this exact integer inequality.

---

### 1.2 Algebraic Matrix-Tree & Weinstein–Aronszajn Proof of Spanning-Tree Negative Correlation (`UniformForests.spanning_tree`)

While pairwise negative edge correlation for a **uniformly random forest** of an arbitrary finite graph $G$ (`UniformForests.uniform_forests_negative_association`, Grimmett–Winkler [GW04]) remains a celebrated open conjecture (verified by Grimmett–Winkler for $|V| \le 8$ and up to a factor of $2$ by Brändén–Huh 2020 via Lorentzian polynomials), the **uniform spanning tree** analogue holds unconditionally ([FM92]).

In `UniformForestsProofs.lean`, we construct a self-contained algebraic proof of `spanning_tree` over stock Mathlib `v4.36.0` with zero topological limits and zero multigraph contractions:

1. **Field-Level Rank-1 Affine Multilinearity via `FractionRing F[X]` (`det_add_smul_rankOne_field`):**
   Over any field $F$, $B(X) = X I + M \in \mathrm{Mat}_{W \times W}(F[X])$ equals `Matrix.charmatrix (-M)`, so $\det B(X)$ is monic (`Matrix.charpoly_monic`) and hence invertible in $K = \mathrm{FractionRing}\ F[X]$. Applying `Matrix.det_add_replicateCol_mul_replicateRow` to $B(X)$ over $K$ shows $t \mapsto \det(B(X) + t\, u v^{\mathsf{T}})$ is affine; pulling back to $F[X]$ and evaluating at $X = 0$ yields $\det(M + t\, u v^{\mathsf{T}}) = (1 - t)\det(M) + t\det(M + u v^{\mathsf{T}})$ for all matrices $M$ (even singular!).
2. **Weighted Cauchy–Binet / Powerset Expansion (`det_weighted_sum_rank_one`):**
   Inducting over $E$ with polynomial weights $t_g(X) = x_g X \in \mathbb{R}[X]$ and extracting the coefficient of $X^{|W|}$ isolates subsets $S \subseteq E$ of size $|W|$ (since subsets with $|S| < |W|$ have rank $< |W|$ and zero determinant by `det_sum_rankOne_eq_zero_of_card_lt`, while subsets with $|S| > |W|$ are divisible by $X^{|S|}$):
   $$\det\!\Bigl(\sum_{g \in E} x_g\, u_g u_g^{\mathsf{T}}\Bigr) = \sum_{S \in \binom{E}{|W|}} \Bigl(\prod_{g \in S} x_g\Bigr) \det\!\Bigl(\sum_{g \in S} u_g u_g^{\mathsf{T}}\Bigr).$$
3. **Kirchhoff's Reduced-Laplacian Matrix-Tree Theorem (`det_edgeMat_sum_eq_tree_indicator`):**
   Fixing any root $r \in V$ and setting $W = \{v \in V : v \ne r\}$, each non-loop edge $g = s(a, b)$ defines a reduced incidence vector $u_g \in \mathbb{R}^W$ (`edgeVec r g`). For any $S \subseteq E(G)$ with $|S| = |V| - 1$:
   - If $H = (V, S)$ is not a tree (`¬ H.IsTree`), since $|S| = |V| - 1$, $H$ cannot be connected (`isTree_iff_connected_and_card`), so some connected component $C$ misses $r$; summing rows over $C \subseteq W$ annihilates every $u_g$ ($g \in S$), proving $\det\bigl(\sum_{g \in S} u_g u_g^{\mathsf{T}}\bigr) = 0$.
   - If $H = (V, S)$ is a tree, every $w \in W$ has a unique path to $r$ (`IsAcyle.existsUnique_path`); mapping $w$ to the first edge along its unique path to $r$ gives a bijection $\pi : W \xrightarrow{\sim} S$ (`firstEdgeEquiv`) under which the reduced incidence matrix $B_{w, \pi(w')}$ is lower-triangular with diagonal entries $\pm 1$ when ordered by path length (`Matrix.BlockTriangular.det`), so $\det\bigl(\sum_{g \in S} u_g u_g^{\mathsf{T}}\bigr) = (\det B)^2 = 1$.
4. **Regularized $2 \times 2$ Weinstein–Aronszajn Determinant Inequality (`det_nonneg_mul_det_add_le`):**
   Let $A = \sum_{g \in E \setminus \{e, f\}} u_g u_g^{\mathsf{T}}$ (positive semidefinite). For every $\varepsilon > 0$, $A_\varepsilon = \varepsilon I + A$ satisfies $z^{\mathsf{T}} A_\varepsilon z \ge \varepsilon \sum_i z_i^2 > 0$ for $z \ne 0$, so $A_\varepsilon$ is invertible with $\det(A_\varepsilon) > 0$. Applying `Matrix.det_add_mul` (`det(I_W + P Q) = det(I_2 + Q P)`) to $P = [A_\varepsilon^{-1} u_e,\; A_\varepsilon^{-1} u_f]$ and $Q = [u_e,\; u_f]^{\mathsf{T}}$ gives
   $$\det(A_\varepsilon)\det(A_\varepsilon + u_e u_e^{\mathsf{T}} + u_f u_f^{\mathsf{T}}) = \det(A_\varepsilon + u_e u_e^{\mathsf{T}})\det(A_\varepsilon + u_f u_f^{\mathsf{T}}) - \bigl(\det(A_\varepsilon)\, u_e^{\mathsf{T}} A_\varepsilon^{-1} u_f\bigr)^2 \le \det(A_\varepsilon + u_e u_e^{\mathsf{T}})\det(A_\varepsilon + u_f u_f^{\mathsf{T}}).$$
   Since $P(\varepsilon) = \det(\varepsilon I + A + u_e u_e^{\mathsf{T}})\det(\varepsilon I + A + u_f u_f^{\mathsf{T}}) - \det(\varepsilon I + A)\det(\varepsilon I + A + u_e u_e^{\mathsf{T}} + u_f u_f^{\mathsf{T}}) \in \mathbb{R}[X]$ satisfies $P(\varepsilon) \ge 0$ for all $\varepsilon > 0$, our elementary polynomial continuity lemma `eval_zero_nonneg_of_pos` gives $P(0) \ge 0$. Substituting the four Matrix-Tree identities $\det(A) = N_{00}$, $\det(A + u_e u_e^{\mathsf{T}}) = N_{00} + N_{10}$, $\det(A + u_f u_f^{\mathsf{T}}) = N_{00} + N_{01}$, and $\det(A + u_e u_e^{\mathsf{T}} + u_f u_f^{\mathsf{T}}) = N_{00} + N_{10} + N_{01} + N_{11}$ gives $N_{11} N_{00} \le N_{10} N_{01}$, which adds $N_{11}(N_{10} + N_{01} + N_{11})$ to both sides to yield
   $$N_{11}(N_{00} + N_{10} + N_{01} + N_{11}) \le (N_{10} + N_{11})(N_{01} + N_{11}).$$

---

## 2. Computational Discovery Findings

1. **Exhaustive $\mathbb{F}_2$-Grassmannian Parameter Frontier for Kourovka 20.76:**
   Scanning all $(n, m, r)$ triples in $1 \le n \le 120$, $1 \le m \le 40$, $2 \le r \le 25$ identified `1,344` feasible counterexample parameters where $n + 2m > 2k$ and the exact finite-field first-moment expectation satisfies $\mathbb{E}[\#\text{isotropic } r\text{-subspaces}] < 1$:
   - **Smallest tested first-moment group order in `[1..120] x [1..40] x [2..25]` (`2^141`, novelty unknown):** $(n, m, r) = (59, 11, 10)$ achieves $|G| = 2^{141}$ with abelian normal bound $2^{40}$ ($k = 40$) and elementary abelian subgroup order $2^{81} > 2^{80}$ ($\log_2 \mathbb{E} \approx -3.209$, formalized in `exists_order_2_pow_141_counterexample`).
   - **Second-smallest order (`2^145`, Muliarchyk Proposition 6.1):** $(n, m, r) = (59, 13, 9)$ achieves $|G| = 2^{145}$ with $k = 42$ and $|H| = 2^{85} > 2^{84}$ ($\log_2 \mathbb{E} \approx -16.211$, exact $\mathrm{GL}_9(\mathbb{F}_2)/2^{81}$ Euler factor $10180699028325 / 35184372088832 \approx 0.289353 > 147/512 > 1/4$, formalized in `exists_muliarchyk_prop_6_1_group`).
   - Small-scale empirical sampling over random alternating $m$-forms on $\mathbb{F}_2^n$ ($n \in [8..12], m \in \{3, 4\}$) confirms sharp concentration of the maximum isotropic subspace dimension at the exact Grassmannian first-moment threshold ($90\%\text{--}100\%$ empirical hit rate at $(9,3), (10,3), (10,4), (11,4), (12,4)$).
2. **Exact Uniform-Forest & Spanning-Tree Correlation Sweep Beyond Grimmett–Winkler ($n = 9, 10$):**
   Testing `153` structured and random $9$- and $10$-vertex graphs (`33,333` distinct edge pairs, extending beyond Grimmett–Winkler's $n \le 8$ exhaustive verification) found **`0` violations** of open uniform-forest negative correlation $F(\{e, f\}) F(\emptyset) \le F(\{e\}) F(\{f\})$ and **`0` violations** of spanning-tree negative correlation:
   - Exact unit forest correlation ($1.0$) occurs when $e$ and $f$ belong to different biconnected components separated by a bridge or disconnected components (e.g. `Barbell_K4_bridge_K5`, `Two_Disjoint_K5`).
   - Among $2$-edge-connected graphs tested, the tightest non-unit forest correlation ratio is **`0.99998069`** on `Two_K5_Two_Bridges` ($n = 10, m = 22$, $299,520$ forests, $43,750$ spanning trees), followed by `Wheel_W10` (`0.99959513`, $63,038$ forests) and `Parallel_Paths_Poles_n9` (`0.99919500`, $4,860$ forests).

---

## 3. Specification & Multi-Kernel Parity Audit

1. **Verbatim Upstream Theorem-Signature Alignment (`Challenge.lean` & `Solution.lean`):**
   - `Kourovka.Problem20_76.kourovka_20_76` matches the theorem type of `Kourovka.«20.76».kourovka_20_76` in `FormalConjectures/Kourovka/20_76.lean` at `google-deepmind/formal-conjectures` commit `e59248cf36535a88c7294aab38b7e07d6efa4d07` character-for-character (replacing the guillemet-escaped dot namespace component `Kourovka.«20.76»` with canonical ASCII identifier `Kourovka.Problem20_76` so `comparator.json` and `leanexport` accept the target name).
   - `UniformForests.uniform_forests_negative_association.variants.spanning_tree` matches `FormalConjectures/Other/UniformForests.lean` at commit `e59248cf36535a88c7294aab38b7e07d6efa4d07` character-for-character, including its namespace, binder names, hypotheses, and `Set.ncard` conclusion.
   - Zero custom `FormalConjecturesForMathlib` shims are used: every type (`IsPGroup`, `Subgroup`, `IsMulCommutative`, `Nat.card`, `SimpleGraph`, `Sym2`, `SimpleGraph.IsTree`, `Set.ncard`) comes directly from stock Mathlib `v4.36.0`.
2. **Zero Constant-AST Mismatch & Axiom Hygiene (`Audit.lean` & Parity Replay):**
   - Helper modules (`Kourovka2076Proofs`, `UniformForestsProofs`) are imported via private `import` inside `Solution.lean`, ensuring `mismatches=0` between `Challenge` and `Solution` exported environments.
   - Both public theorems depend strictly on standard Lean axioms `[propext, Classical.choice, Quot.sound]`, verified at compile time by `Audit.lean`, with `0` `sorry`, `0` `admit`, and `0` `native_decide`, and replayed independently via `leanchecker --fresh Solution`.
