/-
Copyright 2026 The Formal Conjectures Authors & Tyler Wildberger.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Set.Card
public import Mathlib.GroupTheory.PGroup

/-!
# The Kourovka Notebook Problem 20.76 (Pyber's Abelian Subgroup Order Bound) and Negative Edge Correlation in Uniform Spanning Trees (`Challenge.lean`)

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v40), Problem 20.76 (L. Pyber).
- [Mu26] K. Muliarchyk, *Abelian subgroups of finite 2-groups: counterexamples to Problems 20.75
  and 20.76*, 2026, Proposition 6.1.
- [FM92] T. Feder and M. Mihail, *Balanced matroids*, Proc. 24th Annual ACM Symposium on Theory of
  Computing (STOC), 1992, pp. 26–38.
- [GW04] G. R. Grimmett and S. N. Winkler, *Negative association in uniform forests and connected
  graphs*, Random Structures Algorithms, 24 (2004), 444–460,
  [arXiv:math/0302185](https://arxiv.org/abs/math/0302185).

States `Kourovka.Problem20_76.kourovka_20_76` and
`UniformForests.uniform_forests_negative_association.variants.spanning_tree` verbatim over stock
Mathlib `v4.36.0`, aligned character-for-character in theorem types with
`FormalConjectures/Kourovka/20_76.lean` and `FormalConjectures/Other/UniformForests.lean` at
`google-deepmind/formal-conjectures` commit `e59248cf36535a88c7294aab38b7e07d6efa4d07` (replacing
the guillemet-escaped dot namespace component `Kourovka.«20.76»` with the canonical Lean identifier
component `Kourovka.Problem20_76` for `leanexport` / `comparator` compatibility).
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
  sorry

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
  sorry

end UniformForests
