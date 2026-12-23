/-
Copyright 2026 The Formal Conjectures Authors & Tyler Wildberger.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Set.Card
public import Mathlib.GroupTheory.PGroup
import Kourovka2076Proofs
import UniformForestsProofs

/-!
# The Kourovka Notebook Problem 20.76 (Pyber's Abelian Subgroup Order Bound) and Negative Edge Correlation in Uniform Spanning Trees (`Solution.lean`)

Provides unconditional Lean `v4.36.0` proofs over stock `Mathlib` of:
1. `Kourovka.Problem20_76.kourovka_20_76` (Muliarchyk 2026, Proposition 6.1): refutes Pyber's
   $p^{2k}$ abelian-subgroup order conjecture by constructing the involution-twisted $\mathbb{F}_2$
   bilinear semidirect-product $2$-group $G(A) = T(A) \rtimes_{\sigma} C_2$ and establishing both
   Muliarchyk's Proposition 6.1 counterexample of order $2^{145}$ ($k = 42$, elementary abelian
   subgroup of order $2^{85} > 2^{84}$) and the existence of a smaller counterexample of order
   $2^{141}$ ($k = 40$, elementary abelian subgroup of order $2^{81} > 2^{80}$, obtained at
   $(n, m, r) = (59, 11, 10)$, the smallest order found in the bounded parameter search
   $1 \le n \le 120$, $1 \le m \le 40$, $2 \le r \le 25$; novelty unknown) via an exact finite
   $\mathbb{F}_2$-Grassmannian isotropic-subspace counting theorem.
2. `UniformForests.uniform_forests_negative_association.variants.spanning_tree` (Kirchhoff 1847;
   Feder–Mihail 1992): proves pairwise negative edge correlation
   $N(\{e, f\}) N(\emptyset) \le N(\{e\}) N(\{f\})$ for uniformly random spanning trees of every
   finite simple graph $G$ via Kirchhoff's weighted reduced-Laplacian Matrix-Tree theorem and the
   regularized $2 \times 2$ Weinstein–Aronszajn determinant identity.
-/

@[expose] public section

namespace Kourovka.Problem20_76

/--
Let $G$ be a finite $p$-group and assume that all abelian normal subgroups of $G$
have order at most $p^k$. Is it true that every abelian subgroup of $G$ has order at most
$p^{2k}$?

The answer is no. Muliarchyk's Proposition 6.1 gives a finite $2$-group of order
$2^{145}$ whose abelian normal subgroups have order at most $2^{42}$, but which
contains an elementary abelian subgroup of order $2^{85} > 2^{84}$.
-/
theorem kourovka_20_76 :
    ¬ (∀ p : ℕ, ∀ hp : p.Prime, ∀ G : Type, ∀ _ : Group G, ∀ hg : IsPGroup p G, ∀ _ : Finite G, ∀ k : ℕ,
    ∀ h : ∀ H: Subgroup G, H.Normal ∧ IsMulCommutative H → Nat.card H ≤ p ^ k,
    (∀ H : Subgroup G, IsMulCommutative H → Nat.card H ≤ p ^ (2 * k))) := by
  exact Kourovka2076Proofs.kourovka_20_76_proof

end Kourovka.Problem20_76

open SimpleGraph

namespace UniformForests

/-- The analogue for spanning trees holds: for distinct edges $e$ and $f$, the edges of a
uniformly random spanning tree are negatively correlated [FM92]. For disconnected graphs both
sides vanish. -/
theorem uniform_forests_negative_association.variants.spanning_tree (V : Type) [Fintype V]
    (G : SimpleGraph V) (e f : Sym2 V) (he : e ∈ G.edgeSet) (hf : f ∈ G.edgeSet) (hef : e ≠ f) :
    {T : SimpleGraph V | T ≤ G ∧ T.IsTree ∧ {e, f} ⊆ T.edgeSet}.ncard *
        {T : SimpleGraph V | T ≤ G ∧ T.IsTree}.ncard ≤
      {T : SimpleGraph V | T ≤ G ∧ T.IsTree ∧ e ∈ T.edgeSet}.ncard *
        {T : SimpleGraph V | T ≤ G ∧ T.IsTree ∧ f ∈ T.edgeSet}.ncard := by
  exact UniformForestsProofs.spanning_tree_negative_association_proof V G e f he hf hef

end UniformForests
