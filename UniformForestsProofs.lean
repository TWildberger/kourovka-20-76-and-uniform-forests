/-
Copyright 2026 Tyler Wildberger.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.RingTheory.Localization.FractionRing

/-!
# Pairwise Negative Edge Correlation in Uniform Spanning Trees (`UniformForestsProofs.lean`)

Proves `UniformForests.uniform_forests_negative_association.variants.spanning_tree` (Kirchhoff 1847;
Feder–Mihail 1992): for every finite simple graph $G$ on vertex type $V$ and any two distinct edges
$e \ne f$ of $G$,
$$N_{\mathrm{tree}}(\{e, f\}) \, N_{\mathrm{tree}}(\emptyset)
  \;\le\; N_{\mathrm{tree}}(\{e\}) \, N_{\mathrm{tree}}(\{f\}).$$
-/

@[expose] public section

open scoped BigOperators Polynomial Classical
open Matrix SimpleGraph

namespace UniformForestsProofs

/-! ### 1. Algebraic Rank-1 Multilinearity & Univariate Polynomial Sign at Zero -/

theorem poly_finset_sum_coeff {α R : Type*} [Semiring R] [DecidableEq α]
    (s : Finset α) (f : α → R[X]) (k : ℕ) :
    (∑ a ∈ s, f a).coeff k = ∑ a ∈ s, (f a).coeff k := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s' ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]

theorem poly_eval_zero_eq_coeff_zero {R : Type*} [Semiring R] (p : R[X]) :
    p.eval 0 = p.coeff 0 := by
  rw [Polynomial.eval_eq_sum_range]
  have hRange : Finset.range (p.natDegree + 1) = insert 0 (Finset.Ico 1 (p.natDegree + 1)) := by
    ext i
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  rw [hRange, Finset.sum_insert (by simp), pow_zero, mul_one]
  have hTail : ∑ i ∈ Finset.Ico 1 (p.natDegree + 1), p.coeff i * (0 : R) ^ i = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi0 : i ≠ 0 := by
      have := (Finset.mem_Ico.mp hi).1
      omega
    rw [zero_pow hi0, mul_zero]
  rw [hTail, add_zero]

/-- Over any field $F$, $t \mapsto \det(M + t\, u v^{\mathsf{T}})$ satisfies the exact affine
interpolation formula $\det(M + t\, u v^{\mathsf{T}}) = (1 - t)\det(M) + t\det(M + u v^{\mathsf{T}})$. -/
theorem det_add_smul_rankOne_field {F W : Type*} [Field F] [Fintype W] [DecidableEq W]
    (M : Matrix W W F) (u v : W → F) (t : F) :
    (M + t • (replicateCol Unit u * replicateRow Unit v)).det =
      (1 - t) * M.det + t * (M + replicateCol Unit u * replicateRow Unit v).det := by
  let K := FractionRing F[X]
  let iP : F[X] →+* K := algebraMap F[X] K
  let iF : F →+* K := iP.comp (Polynomial.C : F →+* F[X])
  let Bpoly : Matrix W W F[X] :=
    (Polynomial.X : F[X]) • (1 : Matrix W W F[X]) + M.map (Polynomial.C : F →+* F[X])
  have hBpoly_eq : Bpoly = Matrix.charmatrix (-M) := by
    ext i j
    by_cases hij : i = j <;>
      simp [Bpoly, Matrix.charmatrix, RingHom.mapMatrix_apply, Matrix.scalar_apply, hij,
        sub_eq_add_neg]
  have hMonic : Bpoly.det.Monic := by
    rw [hBpoly_eq]
    exact Matrix.charpoly_monic (-M)
  have hNeZero : Bpoly.det ≠ 0 := hMonic.ne_zero
  let BK : Matrix W W K := iP.mapMatrix Bpoly
  have hBK_det : BK.det = iP Bpoly.det := (iP.map_det Bpoly).symm
  have hBK_unit : IsUnit BK.det := by
    rw [hBK_det]
    exact IsUnit.mk0 _ fun h0 =>
      hNeZero (IsFractionRing.injective F[X] K (h0.trans (map_zero iP).symm))
  let uK : W → K := iF ∘ u
  let vK : W → K := iF ∘ v
  have hLemT := Matrix.det_add_replicateCol_mul_replicateRow (ι := Unit) hBK_unit (iF t • uK) vK
  have hLem1 := Matrix.det_add_replicateCol_mul_replicateRow (ι := Unit) hBK_unit uK vK
  have hSmulCol : replicateCol Unit (iF t • uK) * replicateRow Unit vK =
      iF t • (replicateCol Unit uK * replicateRow Unit vK) := by
    ext i j
    simp [Matrix.mul_apply, smul_eq_mul, mul_assoc]
  rw [hSmulCol] at hLemT
  let cK : K := (replicateRow Unit vK * BK⁻¹ * replicateCol Unit uK) () ()
  have hDetUniqueT : (1 + replicateRow Unit vK * BK⁻¹ * replicateCol Unit (iF t • uK)).det =
      1 + iF t * cK := by
    rw [Matrix.det_unique]
    simp only [cK, Matrix.add_apply, Matrix.one_apply_eq]
    congr 1
    change (replicateRow Unit vK * BK⁻¹ * replicateCol Unit (iF t • uK)) () () =
      iF t * (replicateRow Unit vK * BK⁻¹ * replicateCol Unit uK) () ()
    simp only [Matrix.mul_apply, replicateCol_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  have hDetUnique1 : (1 + replicateRow Unit vK * BK⁻¹ * replicateCol Unit uK).det = 1 + cK := by
    rw [Matrix.det_unique]
    simp [cK]
  rw [hDetUniqueT] at hLemT
  rw [hDetUnique1] at hLem1
  have hAffK : (BK + iF t • (replicateCol Unit uK * replicateRow Unit vK)).det =
      (1 - iF t) * BK.det +
        iF t * (BK + replicateCol Unit uK * replicateRow Unit vK).det := by
    rw [hLemT, hLem1]
    ring
  let Rpoly : Matrix W W F[X] :=
    (replicateCol Unit u * replicateRow Unit v).map (Polynomial.C : F →+* F[X])
  have hMapR : iP.mapMatrix Rpoly = replicateCol Unit uK * replicateRow Unit vK := by
    ext i j
    simp [Rpoly, uK, vK, iF, RingHom.mapMatrix_apply, Matrix.mul_apply]
  have hMapT : iP.mapMatrix (Bpoly + Polynomial.C t • Rpoly) =
      BK + iF t • (replicateCol Unit uK * replicateRow Unit vK) := by
    ext i j
    simp [BK, iF, ← hMapR, RingHom.mapMatrix_apply]
  have hMap1 : iP.mapMatrix (Bpoly + Rpoly) =
      BK + replicateCol Unit uK * replicateRow Unit vK := by
    ext i j
    simp [BK, ← hMapR, RingHom.mapMatrix_apply]
  have hPolyEq : (Bpoly + Polynomial.C t • Rpoly).det =
      Polynomial.C (1 - t) * Bpoly.det + Polynomial.C t * (Bpoly + Rpoly).det := by
    apply IsFractionRing.injective F[X] K
    change iP (Bpoly + Polynomial.C t • Rpoly).det =
      iP (Polynomial.C (1 - t) * Bpoly.det + Polynomial.C t * (Bpoly + Rpoly).det)
    simp only [map_add, map_mul, RingHom.map_det, hMapT, hMap1]
    have hc1 : iP (Polynomial.C (1 - t)) = 1 - iF t := by
      change iF (1 - t) = 1 - iF t
      rw [map_sub, map_one]
    have hc2 : iP (Polynomial.C t) = iF t := rfl
    rw [hc1, hc2]
    exact hAffK
  have hEval := congr_arg (Polynomial.eval 0) hPolyEq
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C] at hEval
  have hEvalDet : ∀ N : Matrix W W F,
      Polynomial.eval 0 ((Polynomial.X : F[X]) • (1 : Matrix W W F[X]) +
        N.map (Polynomial.C : F →+* F[X])).det = N.det := by
    intro N
    have h1 := RingHom.map_det (Polynomial.evalRingHom (0 : F))
      ((Polynomial.X : F[X]) • (1 : Matrix W W F[X]) + N.map (Polynomial.C : F →+* F[X]))
    have h2 : (Polynomial.evalRingHom (0 : F)).mapMatrix
        ((Polynomial.X : F[X]) • (1 : Matrix W W F[X]) +
          N.map (Polynomial.C : F →+* F[X])) = N := by
      ext i j
      by_cases hij : i = j <;> simp [RingHom.mapMatrix_apply, hij]
    rw [h2] at h1
    exact h1
  have hBaddT : Bpoly + Polynomial.C t • Rpoly =
      (Polynomial.X : F[X]) • (1 : Matrix W W F[X]) +
        (M + t • (replicateCol Unit u * replicateRow Unit v)).map (Polynomial.C : F →+* F[X]) := by
    apply Matrix.ext
    intro i j
    simp only [Bpoly, Rpoly, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
      map_add, map_mul, add_assoc]
  have hBadd1 : Bpoly + Rpoly =
      (Polynomial.X : F[X]) • (1 : Matrix W W F[X]) +
        (M + replicateCol Unit u * replicateRow Unit v).map (Polynomial.C : F →+* F[X]) := by
    apply Matrix.ext
    intro i j
    simp only [Bpoly, Rpoly, Matrix.add_apply, Matrix.map_apply, map_add, add_assoc]
  rw [hBaddT, hBadd1, hEvalDet, hEvalDet, hEvalDet] at hEval
  exact hEval

/-- Multilinear expansion of $\det(M_0 + \sum_{g \in E} t_g\, u_g u_g^{\mathsf{T}})$ over any field. -/
theorem det_sum_rankOne_powerset {F W α : Type*} [Field F] [Fintype W] [DecidableEq W]
    [DecidableEq α] (M₀ : Matrix W W F) (E : Finset α) (u : α → W → F) (t : α → F) :
    (M₀ + ∑ g ∈ E, t g • (replicateCol Unit (u g) * replicateRow Unit (u g))).det =
      ∑ S ∈ E.powerset,
        (∏ g ∈ S, t g) * (∏ g ∈ E \ S, (1 - t g)) *
          (M₀ + ∑ g ∈ S, (replicateCol Unit (u g) * replicateRow Unit (u g))).det := by
  induction E using Finset.induction_on generalizing M₀ with
  | empty => simp
  | @insert e₀ E' he₀ ih =>
    let R : α → Matrix W W F := fun g => replicateCol Unit (u g) * replicateRow Unit (u g)
    rw [Finset.sum_insert he₀, ← add_assoc, add_comm M₀ (t e₀ • R e₀), add_assoc,
      add_comm (t e₀ • R e₀)]
    rw [det_add_smul_rankOne_field (M₀ + ∑ g ∈ E', t g • R g) (u e₀) (u e₀) (t e₀)]
    have h1 : M₀ + (∑ g ∈ E', t g • R g) + R e₀ = (M₀ + R e₀) + ∑ g ∈ E', t g • R g := by
      abel
    rw [h1, ih M₀, ih (M₀ + R e₀), Finset.powerset_insert, Finset.sum_union
      (Finset.disjoint_iff_ne.mpr fun S₁ hS₁ S₂ hS₂ hEq => by
        rw [Finset.mem_powerset] at hS₁
        rcases Finset.mem_image.mp hS₂ with ⟨T, _, rfl⟩
        exact he₀ (hS₁ (hEq ▸ Finset.mem_insert_self e₀ T)))]
    rw [Finset.sum_image fun T₁ hT₁ T₂ hT₂ hEq => by
      have hT₁' : T₁ ⊆ E' := Finset.mem_powerset.mp (Finset.mem_coe.mp hT₁)
      have hT₂' : T₂ ⊆ E' := Finset.mem_powerset.mp (Finset.mem_coe.mp hT₂)
      ext x
      constructor <;> intro hx
      · have hxi : x ∈ insert e₀ T₂ := hEq ▸ Finset.mem_insert_of_mem hx
        rcases Finset.mem_insert.mp hxi with rfl | hx₂
        · exact False.elim (he₀ (hT₁' hx))
        · exact hx₂
      · have hxi : x ∈ insert e₀ T₁ := hEq.symm ▸ Finset.mem_insert_of_mem hx
        rcases Finset.mem_insert.mp hxi with rfl | hx₁
        · exact False.elim (he₀ (hT₂' hx))
        · exact hx₁]
    rw [Finset.mul_sum, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun S hS => ?_
      rw [Finset.mem_powerset] at hS
      have he₀S : e₀ ∉ S := fun hc => he₀ (hS hc)
      have hsdiff : insert e₀ E' \ S = insert e₀ (E' \ S) :=
        Finset.insert_sdiff_of_notMem E' he₀S
      rw [hsdiff, Finset.prod_insert (fun hc => he₀ ((Finset.sdiff_subset hc)))]
      ring
    · refine Finset.sum_congr rfl fun S hS => ?_
      rw [Finset.mem_powerset] at hS
      have he₀S : e₀ ∉ S := fun hc => he₀ (hS hc)
      have hsdiff : insert e₀ E' \ insert e₀ S = E' \ S := by
        ext x
        by_cases hx : x = e₀ <;> simp [hx, he₀, he₀S]
      rw [hsdiff, Finset.prod_insert he₀S, Finset.sum_insert he₀S]
      have hM : M₀ + R e₀ + ∑ g ∈ S, R g = M₀ + (R e₀ + ∑ g ∈ S, R g) := add_assoc _ _ _
      rw [hM]
      ring

/-- If $|S| < |W|$, a sum of $|S|$ symmetric rank-1 matrices on $W$ has determinant $0$. -/
theorem det_sum_rankOne_eq_zero_of_card_lt {W α : Type*} [Fintype W] [DecidableEq W]
    [DecidableEq α] (S : Finset α) (u : α → W → ℝ) (hcard : S.card < Fintype.card W) :
    (∑ g ∈ S, (replicateCol Unit (u g) * replicateRow Unit (u g) : Matrix W W ℝ)).det = 0 := by
  let Φ : (W → ℝ) →ₗ[ℝ] (S → ℝ) :=
    { toFun := fun w g => ∑ v : W, u g.1 v * w v
      map_add' := fun w₁ w₂ => by
        ext g
        simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c w => by
        ext g
        simp [Finset.mul_sum, mul_left_comm] }
  have hNotInj : ¬ Function.Injective Φ := by
    intro hinj
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hle
    exact not_lt_of_ge hle hcard
  have hExZero : ∃ w : W → ℝ, Φ w = 0 ∧ w ≠ 0 := by
    by_contra hAll
    apply hNotInj
    rw [injective_iff_map_eq_zero]
    intro w hw0
    by_contra hwnz
    exact hAll ⟨w, hw0, hwnz⟩
  obtain ⟨w, hw0, hwnz⟩ := hExZero
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨w, hwnz, ?_⟩
  ext i
  rw [Matrix.sum_mulVec, Finset.sum_apply, Pi.zero_apply]
  refine Finset.sum_eq_zero fun g hg => ?_
  have hg0 : ∑ v : W, u g v * w v = 0 := congr_fun hw0 ⟨g, hg⟩
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Finset.univ_unique,
    PUnit.default_eq_unit, Finset.sum_singleton, replicateCol_apply, replicateRow_apply]
  calc
    ∑ v : W, u g i * u g v * w v = u g i * (∑ v : W, u g v * w v) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      ring
    _ = 0 := by rw [hg0, mul_zero]

/-- Weighted rank-1 Cauchy–Binet formula over $\mathbb{R}$: extracting the homogeneous degree-$|W|$
coefficient of $X^{|W|}$ in $\mathbb{R}[X]$ via $\mathrm{FractionRing}(\mathbb{R}[X])$. -/
theorem det_weighted_sum_rank_one {W α : Type*} [Fintype W] [DecidableEq W] [DecidableEq α]
    (E : Finset α) (u : α → W → ℝ) (x : α → ℝ) :
    (∑ g ∈ E, x g • (replicateCol Unit (u g) * replicateRow Unit (u g))).det =
      ∑ S ∈ E.powersetCard (Fintype.card W),
        (∏ g ∈ S, x g) *
          (∑ g ∈ S, (replicateCol Unit (u g) * replicateRow Unit (u g))).det := by
  let K := FractionRing ℝ[X]
  let iP : ℝ[X] →+* K := algebraMap ℝ[X] K
  let iR : ℝ →+* K := iP.comp (Polynomial.C : ℝ →+* ℝ[X])
  let uK : α → W → K := fun g w => iR (u g w)
  let tP : α → ℝ[X] := fun g => Polynomial.C (x g) * Polynomial.X
  let tK : α → K := fun g => iP (tP g)
  have hK := det_sum_rankOne_powerset (0 : Matrix W W K) E uK tK
  rw [zero_add] at hK
  let M : Matrix W W ℝ := ∑ g ∈ E, x g • (replicateCol Unit (u g) * replicateRow Unit (u g))
  let MP : Matrix W W ℝ[X] := (Polynomial.X : ℝ[X]) • M.map (Polynomial.C : ℝ →+* ℝ[X])
  have hLHS_map : iP MP.det =
      (∑ g ∈ E, tK g • (replicateCol Unit (uK g) * replicateRow Unit (uK g))).det := by
    rw [iP.map_det]
    congr 1
    ext i j
    simp only [MP, M, tK, tP, uK, iR, RingHom.mapMatrix_apply, RingHom.coe_comp,
      Function.comp_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.mul_apply,
      Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, replicateCol_apply,
      replicateRow_apply, smul_eq_mul, map_sum, map_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    ring
  let rhsPoly : ℝ[X] :=
    ∑ S ∈ E.powerset,
      (∏ g ∈ S, tP g) * (∏ g ∈ E \ S, (1 - tP g)) *
        Polynomial.C (∑ g ∈ S, (replicateCol Unit (u g) * replicateRow Unit (u g))).det
  have hRHS_map : iP rhsPoly =
      ∑ S ∈ E.powerset,
        (∏ g ∈ S, tK g) * (∏ g ∈ E \ S, (1 - tK g)) *
          ((0 : Matrix W W K) +
            ∑ g ∈ S, (replicateCol Unit (uK g) * replicateRow Unit (uK g))).det := by
    simp only [rhsPoly, zero_add, map_sum, map_mul, map_prod, map_sub, map_one]
    refine Finset.sum_congr rfl fun S _ => ?_
    congr 1
    have hd := iR.map_det (∑ g ∈ S, (replicateCol Unit (u g) * replicateRow Unit (u g)))
    change iR (∑ g ∈ S, (replicateCol Unit (u g) * replicateRow Unit (u g))).det = _
    rw [hd]
    congr 1
    ext i j
    simp [uK, RingHom.mapMatrix_apply, Matrix.sum_apply, Matrix.mul_apply]
  have hPolyEq : MP.det = rhsPoly :=
    IsFractionRing.injective ℝ[X] K (hLHS_map.trans (hK.trans hRHS_map.symm))
  have hLHS_homog : MP.det =
      (Polynomial.X : ℝ[X]) ^ Fintype.card W * Polynomial.C M.det := by
    dsimp [MP]
    rw [Matrix.det_smul, ← RingHom.mapMatrix_apply, ← (Polynomial.C : ℝ →+* ℝ[X]).map_det]
  rw [hLHS_homog] at hPolyEq
  have hCoeff := congr_arg (fun p : ℝ[X] => p.coeff (Fintype.card W)) hPolyEq
  have hLHS_c : (Polynomial.X ^ Fintype.card W * Polynomial.C M.det).coeff (Fintype.card W) =
      M.det := by
    rw [mul_comm, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one]
  rw [hLHS_c] at hCoeff
  rw [hCoeff]
  dsimp [rhsPoly]
  rw [poly_finset_sum_coeff]
  have hProdT : ∀ S : Finset α,
      (∏ g ∈ S, tP g) = Polynomial.C (∏ g ∈ S, x g) * Polynomial.X ^ S.card := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S' ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha, ih]
      simp only [tP, map_mul, pow_succ]
      ring
  have hConstSdiff : ∀ T : Finset α, (∏ g ∈ T, (1 - tP g)).coeff 0 = 1 := by
    intro T
    rw [← poly_eval_zero_eq_coeff_zero, Polynomial.eval_prod]
    refine Finset.prod_eq_one fun g _ => ?_
    simp [tP]
  have hSubPow : E.powersetCard (Fintype.card W) ⊆ E.powerset :=
    fun S hS => Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hS).1
  rw [← Finset.sum_subset hSubPow]
  · refine Finset.sum_congr rfl fun S hS => ?_
    rcases Finset.mem_powersetCard.mp hS with ⟨_, hScard⟩
    rw [hProdT S, hScard]
    let dS := (∑ g ∈ S, (replicateCol Unit (u g) * replicateRow Unit (u g))).det
    have hassoc : Polynomial.C (∏ g ∈ S, x g) * (Polynomial.X : ℝ[X]) ^ Fintype.card W *
        (∏ g ∈ E \ S, (1 - tP g)) * Polynomial.C dS =
        Polynomial.C ((∏ g ∈ S, x g) * dS) *
          ((Polynomial.X : ℝ[X]) ^ Fintype.card W * (∏ g ∈ E \ S, (1 - tP g))) := by
      rw [map_mul]
      ring
    have hCoeffX :
        ((Polynomial.X : ℝ[X]) ^ Fintype.card W * (∏ g ∈ E \ S, (1 - tP g))).coeff
          (Fintype.card W) = 1 := by
      rw [Polynomial.coeff_X_pow_mul']
      simp [hConstSdiff]
    rw [hassoc, Polynomial.coeff_C_mul, hCoeffX, mul_one]
  · intro S hSpow hNotCard
    rw [Finset.mem_powersetCard] at hNotCard
    have hSub : S ⊆ E := Finset.mem_powerset.mp hSpow
    have hNe : S.card ≠ Fintype.card W := fun hc => hNotCard ⟨hSub, hc⟩
    rcases lt_or_gt_of_ne hNe with hLt | hGt
    · rw [det_sum_rankOne_eq_zero_of_card_lt S u hLt, map_zero, mul_zero, Polynomial.coeff_zero]
    · rw [hProdT S]
      let Q : ℝ[X] := Polynomial.C (∏ g ∈ S, x g) * (∏ g ∈ E \ S, (1 - tP g)) *
        Polynomial.C (∑ g ∈ S, (replicateCol Unit (u g) * replicateRow Unit (u g))).det
      have hEqX : Polynomial.C (∏ g ∈ S, x g) * Polynomial.X ^ S.card *
          (∏ g ∈ E \ S, (1 - tP g)) *
          Polynomial.C (∑ g ∈ S, (replicateCol Unit (u g) * replicateRow Unit (u g))).det =
          Polynomial.X ^ S.card * Q := by
        dsimp [Q]
        ring
      rw [hEqX]
      have hsplit : S.card = Fintype.card W + 1 + (S.card - (Fintype.card W + 1)) := by omega
      rw [hsplit, pow_add, mul_assoc, Polynomial.coeff_X_pow_mul']
      simp

/-- If a univariate real polynomial $q \in \mathbb{R}[X]$ satisfies $q(\varepsilon) \ge 0$ for all
$\varepsilon > 0$, then $q(0) \ge 0$. -/
theorem eval_zero_nonneg_of_pos {q : ℝ[X]} (hq : ∀ ε : ℝ, 0 < ε → 0 ≤ q.eval ε) :
    0 ≤ q.eval 0 := by
  by_contra hNotLe
  have hlt : q.eval 0 < 0 := lt_of_not_ge hNotLe
  let c₀ : ℝ := -q.eval 0
  have hc₀ : 0 < c₀ := neg_pos.mpr hlt
  let N := q.natDegree + 1
  let M : ℝ := ∑ i ∈ Finset.Ico 1 N, |q.coeff i|
  have hM_nonneg : 0 ≤ M := Finset.sum_nonneg fun _ _ => abs_nonneg _
  let ε : ℝ := min (1 / 2) (c₀ / (2 * (M + 1)))
  have hε_pos : 0 < ε := by
    refine lt_min (by norm_num) (div_pos hc₀ ?_)
    linarith
  have hε_le_one : ε ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
  have hε_bound : ε * M ≤ c₀ / 2 := by
    have h1 : ε ≤ c₀ / (2 * (M + 1)) := min_le_right _ _
    have h2 : 0 < 2 * (M + 1) := by linarith
    calc
      ε * M ≤ (c₀ / (2 * (M + 1))) * M := mul_le_mul_of_nonneg_right h1 hM_nonneg
      _ ≤ (c₀ / (2 * (M + 1))) * (M + 1) := by
          refine mul_le_mul_of_nonneg_left (by linarith) (le_of_lt (div_pos hc₀ h2))
      _ = c₀ / 2 := by
          have hne : M + 1 ≠ 0 := by linarith
          field_simp [hne]
  have hEval := hq ε hε_pos
  have hDecomp : q.eval ε = q.eval 0 + ∑ i ∈ Finset.Ico 1 N, q.coeff i * ε ^ i := by
    have h0eq := poly_eval_zero_eq_coeff_zero q
    rw [Polynomial.eval_eq_sum_range, h0eq]
    have hRange : Finset.range N = insert 0 (Finset.Ico 1 N) := by
      ext i
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    rw [hRange, Finset.sum_insert (by simp), pow_zero, mul_one]
  have hTail : ∑ i ∈ Finset.Ico 1 N, q.coeff i * ε ^ i ≤ ε * M := by
    dsimp [M]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    rcases Finset.mem_Ico.mp hi with ⟨hi1, _⟩
    have hpow : ε ^ i ≤ ε := by
      rcases Nat.exists_eq_add_of_le hi1 with ⟨k, rfl⟩
      rw [pow_add, pow_one]
      have hk : ε ^ k ≤ 1 := pow_le_one₀ (le_of_lt hε_pos) hε_le_one
      nlinarith
    calc
      q.coeff i * ε ^ i ≤ |q.coeff i * ε ^ i| := le_abs_self _
      _ = |q.coeff i| * ε ^ i := by
          rw [abs_mul, abs_of_pos (pow_pos hε_pos i)]
      _ ≤ |q.coeff i| * ε := mul_le_mul_of_nonneg_left hpow (abs_nonneg _)
      _ = ε * |q.coeff i| := mul_comm _ _
  have hNeg : q.eval ε < 0 := by
    rw [hDecomp]
    have : q.eval 0 = -c₀ := by simp [c₀]
    linarith
  linarith

/-! ### 2. Canonical Edge Incidence Vectors & Kirchhoff Tree-Indicator Determinant -/

section IncidenceAndTrees

variable {V : Type} [Fintype V] [DecidableEq V]

def orientPair (φV : V ≃ Fin (Fintype.card V)) (a b : V) : V → ℝ :=
  if φV a < φV b then Pi.single a 1 - Pi.single b 1
  else if φV b < φV a then Pi.single b 1 - Pi.single a 1
  else 0

theorem orientPair_symm (φV : V ≃ Fin (Fintype.card V)) (a b : V) :
    orientPair φV a b = orientPair φV b a := by
  dsimp [orientPair]
  by_cases h1 : φV a < φV b
  · have h2 : ¬ φV b < φV a := not_lt_of_gt h1
    simp [h1, h2]
  · by_cases h2 : φV b < φV a
    · simp [h1, h2]
    · simp [h1, h2]

def incVec (φV : V ≃ Fin (Fintype.card V)) (g : Sym2 V) : V → ℝ :=
  Sym2.lift ⟨orientPair φV, orientPair_symm φV⟩ g

theorem incVec_mk_eq_sign (φV : V ≃ Fin (Fintype.card V)) {a b : V} (hab : a ≠ b) :
    ∃ s : ℝ, s ^ 2 = 1 ∧ incVec φV s(a, b) = s • (Pi.single a (1 : ℝ) - Pi.single b 1) := by
  have hne : φV a ≠ φV b := fun hc => hab (φV.injective hc)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine ⟨1, by norm_num, ?_⟩
    simp [incVec, orientPair, hlt]
  · refine ⟨-1, by norm_num, ?_⟩
    have hnot : ¬ φV a < φV b := not_lt_of_gt hgt
    ext u
    simp [incVec, orientPair, hnot, hgt]

theorem incVec_apply_not_mem (φV : V ≃ Fin (Fintype.card V)) {g : Sym2 V} {u : V}
    (hu : u ∉ g) : incVec φV g u = 0 := by
  induction g using Sym2.ind with
  | _ a b =>
    simp only [Sym2.mem_iff, not_or] at hu
    rcases hu with ⟨hua, hub⟩
    dsimp [incVec, orientPair]
    split_ifs <;> simp [Pi.single_eq_of_ne hua, Pi.single_eq_of_ne hub]

theorem incVec_sq_mem (φV : V ≃ Fin (Fintype.card V)) {a b : V} (hab : a ≠ b) :
    (incVec φV s(a, b) a) ^ 2 = 1 := by
  obtain ⟨s, hs2, hEq⟩ := incVec_mk_eq_sign φV hab
  have hval : incVec φV s(a, b) a = s := by
    rw [hEq]
    simp [Pi.single_eq_of_ne hab]
  rw [hval, hs2]

theorem incVec_dot_eq_zero_of_eq (φV : V ≃ Fin (Fintype.card V)) {a b : V} {x : V → ℝ}
    (hx : x a = x b) : ∑ u : V, incVec φV s(a, b) u * x u = 0 := by
  by_cases hab : a = b
  · subst hab
    have h0 : incVec φV s(a, a) = 0 := by
      dsimp [incVec, orientPair]
      simp
    simp [h0]
  · obtain ⟨s, _, hEq⟩ := incVec_mk_eq_sign φV hab
    rw [hEq]
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib,
      mul_assoc, ← Finset.mul_sum, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, hx, sub_self, mul_zero]

def redVec (φV : V ≃ Fin (Fintype.card V)) (r₀ : V) (g : Sym2 V) : { v : V // v ≠ r₀ } → ℝ :=
  fun v => incVec φV g v.1

def edgeMat (φV : V ≃ Fin (Fintype.card V)) (r₀ : V) (g : Sym2 V) :
    Matrix { v : V // v ≠ r₀ } { v : V // v ≠ r₀ } ℝ :=
  replicateCol Unit (redVec φV r₀ g) * replicateRow Unit (redVec φV r₀ g)

theorem isSymm_edgeMat (φV : V ≃ Fin (Fintype.card V)) (r₀ : V) (g : Sym2 V) :
    (edgeMat φV r₀ g).IsSymm := by
  ext i j
  simp [edgeMat, Matrix.mul_apply, mul_comm]

theorem posSemidef_edgeMat (φV : V ≃ Fin (Fintype.card V)) (r₀ : V) (g : Sym2 V) :
    (edgeMat φV r₀ g).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · show (edgeMat φV r₀ g)ᴴ = edgeMat φV r₀ g
    rw [conjTranspose_eq_transpose_of_trivial]
    exact isSymm_edgeMat φV r₀ g
  · intro x
    have hdot : star x ⬝ᵥ ((edgeMat φV r₀ g) *ᵥ x) =
        (∑ v : { v : V // v ≠ r₀ }, redVec φV r₀ g v * x v) ^ 2 := by
      dsimp [dotProduct, Matrix.mulVec, edgeMat]
      simp only [star_trivial, Matrix.mul_apply, Finset.univ_unique, PUnit.default_eq_unit,
        Finset.sum_singleton, replicateCol_apply, replicateRow_apply, sq, Finset.sum_mul,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hdot]
    exact sq_nonneg _

/-- Kirchhoff's reduced-Laplacian determinant on a subset $S$ of $|V| - 1$ non-loop edges equals
$1$ when $\mathrm{fromEdgeSet}(S)$ is a tree and $0$ otherwise. -/
theorem det_edgeMat_sum_eq_tree_indicator (φV : V ≃ Fin (Fintype.card V)) (r₀ : V)
    (S : Finset (Sym2 V)) (hNoDiag : ∀ g ∈ S, ¬ g.IsDiag)
    (hCardS : S.card = Fintype.card { v : V // v ≠ r₀ }) :
    (∑ g ∈ S, edgeMat φV r₀ g).det =
      if (SimpleGraph.fromEdgeSet (↑S : Set (Sym2 V))).IsTree then 1 else 0 := by
  let W := { v : V // v ≠ r₀ }
  let H : SimpleGraph V := SimpleGraph.fromEdgeSet (↑S : Set (Sym2 V))
  have hDisj : Disjoint (↑S : Set (Sym2 V)) Sym2.diagSet := by
    rw [Set.disjoint_left]
    intro g hg
    exact hNoDiag g hg
  have hEdgeSetH : H.edgeSet = (↑S : Set (Sym2 V)) := by
    dsimp [H]
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    exact hDisj.sdiff_eq_left
  by_cases hTree : H.IsTree
  · simp only [H, hTree, ↓reduceIte]
    have hUniquePath : ∀ u : V, ∃! p : H.Walk u r₀, p.IsPath :=
      fun u => (SimpleGraph.isTree_iff_existsUnique_path.mp hTree).2 u r₀
    choose uPath huPath huPath_uniq using hUniquePath
    have huPath_r₀ : uPath r₀ = SimpleGraph.Walk.nil :=
      (huPath_uniq r₀ SimpleGraph.Walk.nil SimpleGraph.Walk.IsPath.nil).symm
    let depth : V → ℕ := fun u => (uPath u).length
    have hNotNil : ∀ w : W, ¬ (uPath w.1).Nil := by
      intro w hnil
      exact w.2 (SimpleGraph.Walk.Nil.eq hnil)
    let parent : W → V := fun w => (uPath w.1).snd
    have hAdjParent : ∀ w : W, H.Adj w.1 (parent w) :=
      fun w => SimpleGraph.Walk.adj_snd (hNotNil w)
    have hDepthWalk : ∀ (u : V) (p : H.Walk u r₀), p.IsPath → ¬ p.Nil → depth p.snd < p.length := by
      intro u p hp hnn
      cases p with
      | nil => exact False.elim (hnn SimpleGraph.Walk.Nil.nil)
      | @cons _ v _ _ tail =>
        have htailEq : tail = uPath v := huPath_uniq v tail hp.of_cons
        rw [SimpleGraph.Walk.snd_cons, SimpleGraph.Walk.length_cons]
        dsimp [depth]
        rw [← htailEq]
        exact Nat.lt_succ_self tail.length
    have hDepthParent : ∀ w : W, depth (parent w) < depth w.1 :=
      fun w => hDepthWalk w.1 (uPath w.1) (huPath w.1) (hNotNil w)
    let φWS : W → S := fun w =>
      ⟨s(w.1, parent w), by
        have hmem : s(w.1, parent w) ∈ H.edgeSet := by
          simpa only [SimpleGraph.mem_edgeSet] using hAdjParent w
        rwa [hEdgeSetH, Finset.mem_coe] at hmem⟩
    have hφWS_surj : Function.Surjective φWS := by
      rintro ⟨g, hgS⟩
      induction g using Sym2.ind with
      | _ a b =>
        have hadjH : H.Adj a b := by
          rw [← SimpleGraph.mem_edgeSet, hEdgeSetH]
          exact hgS
        let pa : H.Walk r₀ a := (uPath a).reverse
        let pb : H.Walk r₀ b := (uPath b).reverse
        have hpa : pa.IsPath := (huPath a).reverse
        have hpb : pb.IsPath := (huPath b).reverse
        by_cases ha_in_pb : a ∈ pb.support
        · have hb_ne : b ≠ r₀ := by
            intro hbr
            have hsup : a ∈ (uPath r₀).support := by
              have h1 : a ∈ (uPath b).support := by simpa [pb] using ha_in_pb
              rwa [hbr] at h1
            rw [huPath_r₀] at hsup
            simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hsup
            exact hadjH.ne (hsup.trans hbr.symm)
          have ha_eq : a = parent ⟨b, hb_ne⟩ := by
            have hsup : a ∈ (uPath b).support := by simpa [pb] using ha_in_pb
            exact hTree.isAcyclic.eq_snd_of_adj_start (huPath b) hadjH.symm hsup
          refine ⟨⟨b, hb_ne⟩, Subtype.ext ?_⟩
          dsimp [φWS]
          rw [← ha_eq, Sym2.eq_swap]
        · have hb_in_pa : b ∈ pa.support :=
            hTree.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath hpa hpb hadjH
              ha_in_pb
          have ha_ne : a ≠ r₀ := by
            intro har
            have hsup : b ∈ (uPath r₀).support := by
              have h1 : b ∈ (uPath a).support := by simpa [pa] using hb_in_pa
              rwa [har] at h1
            rw [huPath_r₀] at hsup
            simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hsup
            exact hadjH.ne.symm (hsup.trans har.symm)
          have hb_eq : b = parent ⟨a, ha_ne⟩ := by
            have hsup : b ∈ (uPath a).support := by simpa [pa] using hb_in_pa
            exact hTree.isAcyclic.eq_snd_of_adj_start (huPath a) hadjH hsup
          refine ⟨⟨a, ha_ne⟩, Subtype.ext ?_⟩
          dsimp [φWS]
          rw [← hb_eq]
    have hCardEq : Fintype.card W = Fintype.card S := by simp [W, hCardS]
    have hφWS_bij : Function.Bijective φWS :=
      (Fintype.bijective_iff_surjective_and_card φWS).mpr ⟨hφWS_surj, hCardEq⟩
    let eWS : W ≃ S := Equiv.ofBijective φWS hφWS_bij

    let M : Matrix W W ℝ := Matrix.of fun u v => redVec φV r₀ (eWS v).1 u
    have hMMt : M * Mᵀ = ∑ g ∈ S, edgeMat φV r₀ g := by
      ext u v
      simp only [M, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, edgeMat,
        Matrix.sum_apply, Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton,
        replicateCol_apply, replicateRow_apply]
      rw [eWS.sum_comp (fun s : S => redVec φV r₀ s.1 u * redVec φV r₀ s.1 v)]
      exact Finset.sum_attach S (fun g => redVec φV r₀ g u * redVec φV r₀ g v)
    have hBlock : M.BlockTriangular (fun w : W => depth w.1) := by
      intro u v hlt
      dsimp at hlt
      dsimp [M, redVec, eWS, φWS]
      apply incVec_apply_not_mem
      rw [Sym2.mem_iff, not_or]
      refine ⟨?_, ?_⟩
      · intro huv
        rw [huv] at hlt
        exact lt_irrefl _ hlt
      · intro hup
        have hdp := hDepthParent v
        rw [← hup] at hdp
        exact not_lt_of_gt hlt hdp
    have hDiagBlock : ∀ k : ℕ,
        (M.toSquareBlock (fun w : W => depth w.1) k) =
          Matrix.diagonal (fun x : { w : W // depth w.1 = k } => M x.1 x.1) := by
      intro k
      ext x y
      by_cases hxy : x = y
      · subst hxy
        simp [Matrix.toSquareBlock_def]
      · simp only [Matrix.toSquareBlock_def, Matrix.diagonal_apply_ne _ hxy]
        dsimp [M, redVec, eWS, φWS]
        apply incVec_apply_not_mem
        rw [Sym2.mem_iff, not_or]
        refine ⟨fun hc => hxy (Subtype.ext (Subtype.ext hc)), ?_⟩
        intro hup
        have hdp := hDepthParent y.1
        rw [← hup, x.2, y.2] at hdp
        exact lt_irrefl _ hdp
    have hDetM_sq : M.det ^ 2 = 1 := by
      rw [hBlock.det, ← Finset.prod_pow]
      refine Finset.prod_eq_one fun k _ => ?_
      rw [hDiagBlock k, Matrix.det_diagonal, ← Finset.prod_pow]
      refine Finset.prod_eq_one fun x _ => ?_
      dsimp [M, redVec, eWS, φWS]
      exact incVec_sq_mem φV (hAdjParent x.1).ne
    rw [← hMMt, Matrix.det_mul, Matrix.det_transpose, ← sq, hDetM_sq]
  · simp only [H, hTree, ↓reduceIte]
    have hCardV : Fintype.card V = S.card + 1 := by
      have hPosV : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨r₀⟩
      have hSubCompl := Fintype.card_subtype_compl (fun v : V => v = r₀)
      have hSubEq : Fintype.card { v : V // v = r₀ } = 1 := Fintype.card_unique
      have hCardS' : S.card = Fintype.card { v : V // ¬ v = r₀ } := hCardS
      omega
    have hNatEdgeH : Nat.card H.edgeSet + 1 = Nat.card V := by
      rw [hEdgeSetH, Nat.card_coe_set_eq, Set.ncard_coe_finset, Nat.card_eq_fintype_card, hCardV]
    have hNotConn : ¬ H.Connected := fun hConn =>
      hTree (SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hConn, hNatEdgeH⟩)
    have hNotPre : ¬ H.Preconnected := fun hPre =>
      hNotConn { preconnected := hPre, nonempty := ⟨r₀⟩ }
    have hExPair : ∃ u₁ u₂ : V, ¬ H.Reachable u₁ u₂ := by
      by_contra hAll
      exact hNotPre fun u₁ u₂ => Classical.not_not.mp fun hnr => hAll ⟨u₁, u₂, hnr⟩
    obtain ⟨u₁, u₂, hNotReach12⟩ := hExPair
    have hExistsUnreach : ∃ v₀ : V, ¬ H.Reachable r₀ v₀ := by
      by_cases h1 : H.Reachable r₀ u₁
      · exact ⟨u₂, fun h2 => hNotReach12 (h1.symm.trans h2)⟩
      · exact ⟨u₁, h1⟩
    obtain ⟨v₀, hv₀_unreach⟩ := hExistsUnreach
    have hv₀_ne : v₀ ≠ r₀ := fun hc => hv₀_unreach (by rw [hc])
    let xExt : V → ℝ := fun u => if H.Reachable u v₀ then 1 else 0
    have hx_r₀ : xExt r₀ = 0 := by simp [xExt, hv₀_unreach]
    let w : W → ℝ := fun v => xExt v.1
    have hw_ne : w ≠ 0 := by
      intro h0
      have hv := congr_fun h0 ⟨v₀, hv₀_ne⟩
      simp [w, xExt] at hv
    apply Matrix.exists_mulVec_eq_zero_iff.mp
    refine ⟨w, hw_ne, ?_⟩
    ext i
    rw [Matrix.sum_mulVec, Finset.sum_apply, Pi.zero_apply]
    refine Finset.sum_eq_zero fun g hgS => ?_
    have hdotW : ∑ v : W, redVec φV r₀ g v * w v = ∑ u : V, incVec φV g u * xExt u := by
      have hsplit := (Fintype.sum_subtype_add_sum_subtype (p := fun u : V => u ≠ r₀)
        (f := fun u : V => incVec φV g u * xExt u)).symm
      have hCompZero : ∑ v : { u : V // ¬ u ≠ r₀ }, incVec φV g v.1 * xExt v.1 = 0 := by
        refine Finset.sum_eq_zero fun v _ => ?_
        have hvr : v.1 = r₀ := Classical.not_not.mp v.2
        rw [hvr, hx_r₀, mul_zero]
      rw [hCompZero, add_zero] at hsplit
      exact hsplit.symm
    have hdot0 : ∑ v : W, redVec φV r₀ g v * w v = 0 := by
      rw [hdotW]
      induction g using Sym2.ind with
      | _ a b =>
        have hadj : H.Adj a b := by
          rw [← SimpleGraph.mem_edgeSet, hEdgeSetH]
          exact hgS
        have hEqX : xExt a = xExt b := by
          dsimp [xExt]
          have hiff : H.Reachable a v₀ ↔ H.Reachable b v₀ :=
            ⟨fun h => hadj.symm.reachable.trans h, fun h => hadj.reachable.trans h⟩
          simp [hiff]
        exact incVec_dot_eq_zero_of_eq φV hEqX
    simp only [edgeMat, Matrix.mulVec, dotProduct, Matrix.mul_apply, Finset.univ_unique,
      PUnit.default_eq_unit, Finset.sum_singleton, replicateCol_apply, replicateRow_apply]
    calc
      ∑ v : W, redVec φV r₀ g i * redVec φV r₀ g v * w v
          = redVec φV r₀ g i * (∑ v : W, redVec φV r₀ g v * w v) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        ring
      _ = 0 := by rw [hdot0, mul_zero]

end IncidenceAndTrees

/-! ### 3. Main Theorem: Spanning-Tree Negative Association via Regularized Weinstein–Aronszajn -/

theorem spanning_tree_negative_association_proof (V : Type) [Fintype V]
    (G : SimpleGraph V) (e f : Sym2 V) (he : e ∈ G.edgeSet) (hf : f ∈ G.edgeSet) (hef : e ≠ f) :
    {T : SimpleGraph V | T ≤ G ∧ T.IsTree ∧ {e, f} ⊆ T.edgeSet}.ncard *
        {T : SimpleGraph V | T ≤ G ∧ T.IsTree}.ncard ≤
      {T : SimpleGraph V | T ≤ G ∧ T.IsTree ∧ e ∈ T.edgeSet}.ncard *
        {T : SimpleGraph V | T ≤ G ∧ T.IsTree ∧ f ∈ T.edgeSet}.ncard := by
  have hNonemptyV : Nonempty V := by
    induction e using Sym2.ind with
    | _ a _ => exact ⟨a⟩
  let r₀ : V := Classical.arbitrary V
  let φV : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let W := { v : V // v ≠ r₀ }
  let E : Finset (Sym2 V) := G.edgeFinset
  have heE : e ∈ E := SimpleGraph.mem_edgeFinset.mpr he
  have hfE : f ∈ E := SimpleGraph.mem_edgeFinset.mpr hf
  have hNoDiagG : ∀ g ∈ E, ¬ g.IsDiag :=
    fun g hg => G.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.mp hg)

  let AllTrees : Finset (Finset (Sym2 V)) :=
    (E.powersetCard (Fintype.card W)).filter fun S =>
      (SimpleGraph.fromEdgeSet (S : Set (Sym2 V))).IsTree
  let S00 : Finset (Finset (Sym2 V)) := AllTrees.filter fun S => e ∉ S ∧ f ∉ S
  let S10 : Finset (Finset (Sym2 V)) := AllTrees.filter fun S => e ∈ S ∧ f ∉ S
  let S01 : Finset (Finset (Sym2 V)) := AllTrees.filter fun S => e ∉ S ∧ f ∈ S
  let S11 : Finset (Finset (Sym2 V)) := AllTrees.filter fun S => e ∈ S ∧ f ∈ S
  let N00 : ℕ := S00.card
  let N10 : ℕ := S10.card
  let N01 : ℕ := S01.card
  let N11 : ℕ := S11.card

  have hCardW_add : Fintype.card W + 1 = Fintype.card V := by
    have hPosV : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨r₀⟩
    have hSubCompl := Fintype.card_subtype_compl (fun v : V => v = r₀)
    have hSubEq : Fintype.card { v : V // v = r₀ } = 1 := Fintype.card_unique
    have hWdef : Fintype.card W = Fintype.card { v : V // ¬ v = r₀ } := rfl
    omega

  have hNcardEq : ∀ P : Set (Sym2 V) → Prop,
      {T : SimpleGraph V | T ≤ G ∧ T.IsTree ∧ P T.edgeSet}.ncard =
        (AllTrees.filter (fun S : Finset (Sym2 V) => P (S : Set (Sym2 V)))).card := by
    intro P
    let rhsFin : Finset (Finset (Sym2 V)) :=
      AllTrees.filter (fun S : Finset (Sym2 V) => P (S : Set (Sym2 V)))
    rw [Set.ncard_eq_toFinset_card']
    refine Finset.card_bij (fun T _ => T.edgeFinset) ?_ ?_ ?_
    · intro T hT
      rw [Set.mem_toFinset] at hT
      rcases hT with ⟨hTG, hTTree, hTP⟩
      have hSubE : T.edgeFinset ⊆ E := by
        intro g hg
        exact SimpleGraph.mem_edgeFinset.mpr
          (SimpleGraph.edgeSet_mono hTG (SimpleGraph.mem_edgeFinset.mp hg))
      have hCardT : T.edgeFinset.card = Fintype.card W := by
        have hEdgeCard := hTTree.ncard_edgeSet_add_one
        rw [Nat.card_eq_fintype_card, ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset] at hEdgeCard
        omega
      have hFromT : (SimpleGraph.fromEdgeSet (T.edgeFinset : Set (Sym2 V))).IsTree := by
        rw [SimpleGraph.coe_edgeFinset, SimpleGraph.fromEdgeSet_edgeSet]
        exact hTTree
      have hPT : P (T.edgeFinset : Set (Sym2 V)) := by
        rw [SimpleGraph.coe_edgeFinset]
        exact hTP
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨hSubE, hCardT⟩, hFromT⟩, hPT⟩
    · intro T₁ _ T₂ _ hEq
      rw [← SimpleGraph.edgeSet_inj, ← SimpleGraph.coe_edgeFinset, ← SimpleGraph.coe_edgeFinset, hEq]
    · intro S hS
      rcases Finset.mem_filter.mp hS with ⟨hSAll, hSP⟩
      rcases Finset.mem_filter.mp hSAll with ⟨hSpow, hSTree⟩
      rcases Finset.mem_powersetCard.mp hSpow with ⟨hSE, _⟩
      obtain ⟨T, hTdef⟩ : ∃ T : SimpleGraph V, T = SimpleGraph.fromEdgeSet (S : Set (Sym2 V)) :=
        ⟨_, rfl⟩
      have hDisjS : Disjoint (S : Set (Sym2 V)) Sym2.diagSet := by
        rw [Set.disjoint_left]
        intro g hg
        exact hNoDiagG g (hSE hg)
      have hTEdgeSet : T.edgeSet = (S : Set (Sym2 V)) := by
        rw [hTdef, SimpleGraph.edgeSet_fromEdgeSet]
        exact hDisjS.sdiff_eq_left
      have hTLE : T ≤ G := by
        rw [← SimpleGraph.edgeSet_subset_edgeSet, hTEdgeSet]
        intro g hg
        exact SimpleGraph.mem_edgeFinset.mp (hSE hg)
      have hTEdgeFinset : T.edgeFinset = S := by
        ext g
        rw [SimpleGraph.mem_edgeFinset, hTEdgeSet, Finset.mem_coe]
      refine ⟨T, ?_, hTEdgeFinset⟩
      rw [Set.mem_toFinset]
      exact ⟨hTLE, hTdef ▸ hSTree, hTEdgeSet ▸ hSP⟩

  have hCountEF : {T : SimpleGraph V | T ≤ G ∧ T.IsTree ∧ {e, f} ⊆ T.edgeSet}.ncard = N11 := by
    rw [hNcardEq (fun s => {e, f} ⊆ s)]
    congr 1
    ext S
    simp [S11, Set.insert_subset_iff]
  have hCountEmpty : {T : SimpleGraph V | T ≤ G ∧ T.IsTree}.ncard = N00 + N10 + N01 + N11 := by
    have h1 := hNcardEq (fun _ => True)
    have hL : {T : SimpleGraph V | T ≤ G ∧ T.IsTree ∧ True} =
        {T : SimpleGraph V | T ≤ G ∧ T.IsTree} := Set.ext fun T => by simp
    rw [hL] at h1
    refine h1.trans ?_
    have hR : ∀ (p : Finset (Sym2 V) → Prop) (inst : DecidablePred p),
        (∀ S, p S) → @Finset.filter _ p inst AllTrees = AllTrees := by
      intro p inst hp
      ext S
      simp [hp S]
    rw [hR _ _ (fun _ => trivial)]
    have hSplitE := (Finset.card_filter_add_card_filter_not (s := AllTrees) (p := fun S => e ∈ S)).symm
    have hSplit1 := (Finset.card_filter_add_card_filter_not
      (s := AllTrees.filter (fun S => e ∈ S)) (p := fun S => f ∈ S)).symm
    have hSplit0 := (Finset.card_filter_add_card_filter_not
      (s := AllTrees.filter (fun S => e ∉ S)) (p := fun S => f ∈ S)).symm
    simp only [Finset.filter_filter] at hSplit1 hSplit0
    dsimp [N00, N10, N01, N11, S00, S10, S01, S11]
    omega
  have hCountE : {T : SimpleGraph V | T ≤ G ∧ T.IsTree ∧ e ∈ T.edgeSet}.ncard = N10 + N11 := by
    rw [hNcardEq (fun s => e ∈ s)]
    have hSplit1 := (Finset.card_filter_add_card_filter_not
      (s := AllTrees.filter (fun S => e ∈ S)) (p := fun S => f ∈ S)).symm
    simp only [Finset.filter_filter, Finset.mem_coe] at hSplit1 ⊢
    dsimp [N10, N11, S10, S11]
    omega
  have hCountF : {T : SimpleGraph V | T ≤ G ∧ T.IsTree ∧ f ∈ T.edgeSet}.ncard = N01 + N11 := by
    rw [hNcardEq (fun s => f ∈ s)]
    have hSplitF := (Finset.card_filter_add_card_filter_not
      (s := AllTrees.filter (fun S => f ∈ S)) (p := fun S => e ∈ S)).symm
    simp only [Finset.filter_filter, Finset.mem_coe] at hSplitF ⊢
    have hComm11 : (AllTrees.filter fun S => f ∈ S ∧ e ∈ S) = S11 := by
      ext S; simp [S11, and_comm]
    have hComm01 : (AllTrees.filter fun S => f ∈ S ∧ e ∉ S) = S01 := by
      ext S; simp [S01, and_comm]
    rw [hComm11, hComm01] at hSplitF
    dsimp [N01, N11]
    omega

  let E₀ : Finset (Sym2 V) := (E.erase f).erase e
  have heE₀ : e ∉ E₀ := Finset.notMem_erase e _
  have hfE₀ : f ∉ E₀ := fun hc => (Finset.notMem_erase f E) (Finset.mem_of_mem_erase hc)
  have hE_decomp : E = insert e (insert f E₀) := by
    ext g
    simp only [E₀, Finset.mem_insert, Finset.mem_erase]
    by_cases hge : g = e
    · subst hge; simp [heE]
    · by_cases hgf : g = f
      · subst hgf; simp [hfE]
      · simp [hge, hgf]

  let R : Sym2 V → Matrix W W ℝ := edgeMat φV r₀
  let A : Matrix W W ℝ := ∑ g ∈ E₀, R g

  have hKirchhoff : ∀ (we wf : ℝ),
      (A + we • R e + wf • R f).det =
        (N00 : ℝ) + we * (N10 : ℝ) + wf * (N01 : ℝ) + (we * wf) * (N11 : ℝ) := by
    intro we wf
    let x : Sym2 V → ℝ := fun g => if g = e then we else if g = f then wf else 1
    have hSumEq : ∑ g ∈ E, x g • R g = A + we • R e + wf • R f := by
      rw [hE_decomp, Finset.sum_insert (by simp [hef, heE₀]), Finset.sum_insert hfE₀]
      have hxE₀ : ∑ g ∈ E₀, x g • R g = A := by
        refine Finset.sum_congr rfl fun g hg => ?_
        have hge : g ≠ e := fun hc => heE₀ (hc ▸ hg)
        have hgf : g ≠ f := fun hc => hfE₀ (hc ▸ hg)
        simp [x, hge, hgf]
      rw [hxE₀]
      simp only [x, ↓reduceIte, hef.symm]
      abel
    rw [← hSumEq]
    have hExpand : (∑ g ∈ E, x g • R g).det =
        ∑ S ∈ E.powersetCard (Fintype.card W),
          (∏ g ∈ S, x g) * (∑ g ∈ S, edgeMat φV r₀ g).det :=
      det_weighted_sum_rank_one E (redVec φV r₀) x
    rw [hExpand]
    have hTerm : ∀ S ∈ E.powersetCard (Fintype.card W),
        (∏ g ∈ S, x g) * (∑ g ∈ S, edgeMat φV r₀ g).det =
          if (SimpleGraph.fromEdgeSet (S : Set (Sym2 V))).IsTree then (∏ g ∈ S, x g) else 0 := by
      intro S hS
      rcases Finset.mem_powersetCard.mp hS with ⟨hSE, hScard⟩
      rw [det_edgeMat_sum_eq_tree_indicator φV r₀ S (fun g hg => hNoDiagG g (hSE hg)) hScard]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hTerm, ← Finset.sum_filter]
    change ∑ S ∈ AllTrees, (∏ g ∈ S, x g) = _
    have hProdX : ∀ S ∈ AllTrees,
        (∏ g ∈ S, x g) =
          (if e ∈ S ∧ f ∉ S then we else 0) +
          (if e ∉ S ∧ f ∈ S then wf else 0) +
          (if e ∈ S ∧ f ∈ S then we * wf else 0) +
          (if e ∉ S ∧ f ∉ S then 1 else 0) := by
      intro S _
      have hRest : ∀ T : Finset (Sym2 V), e ∉ T → f ∉ T → ∏ g ∈ T, x g = 1 := by
        intro T heT hfT
        refine Finset.prod_eq_one fun g hg => ?_
        have h1 : g ≠ e := fun hc => heT (hc ▸ hg)
        have h2 : g ≠ f := fun hc => hfT (hc ▸ hg)
        simp [x, h1, h2]
      by_cases heS : e ∈ S <;> by_cases hfS : f ∈ S
      · rw [← Finset.insert_erase heS, Finset.prod_insert (Finset.notMem_erase e S)]
        have hfErase : f ∈ S.erase e := Finset.mem_erase.mpr ⟨hef.symm, hfS⟩
        rw [← Finset.insert_erase hfErase, Finset.prod_insert (Finset.notMem_erase f _)]
        rw [hRest _ (fun hc => (Finset.notMem_erase e S) (Finset.mem_of_mem_erase hc))
          (Finset.notMem_erase f _)]
        simp [heS, hfS, x, hef.symm]
      · rw [← Finset.insert_erase heS, Finset.prod_insert (Finset.notMem_erase e S)]
        rw [hRest _ (Finset.notMem_erase e S) (fun hc => hfS (Finset.mem_of_mem_erase hc))]
        simp [heS, hfS, x]
      · rw [← Finset.insert_erase hfS, Finset.prod_insert (Finset.notMem_erase f S)]
        rw [hRest _ (fun hc => heS (Finset.mem_of_mem_erase hc)) (Finset.notMem_erase f S)]
        simp [heS, hfS, x, hef.symm]
      · rw [hRest S heS hfS]
        simp [heS, hfS]
    rw [Finset.sum_congr rfl hProdX]
    simp only [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    dsimp [N00, N10, N01, N11, S00, S10, S01, S11]
    ring

  let AX : Matrix W W ℝ[X] :=
    (Polynomial.X : ℝ[X]) • (1 : Matrix W W ℝ[X]) + A.map (Polynomial.C : ℝ →+* ℝ[X])
  let ReX : Matrix W W ℝ[X] := (R e).map (Polynomial.C : ℝ →+* ℝ[X])
  let RfX : Matrix W W ℝ[X] := (R f).map (Polynomial.C : ℝ →+* ℝ[X])
  let p00 : ℝ[X] := AX.det
  let p10 : ℝ[X] := (AX + ReX).det
  let p01 : ℝ[X] := (AX + RfX).det
  let p11 : ℝ[X] := (AX + ReX + RfX).det
  let c00 : ℝ[X] := p00
  let c10 : ℝ[X] := p10 - p00
  let c01 : ℝ[X] := p01 - p00
  let c11 : ℝ[X] := p11 - p10 - p01 + p00
  let q : ℝ[X] := c10 * c01 - c11 * c00

  have hEvalDetX : ∀ (ε : ℝ) (M : Matrix W W ℝ),
      Polynomial.eval ε ((Polynomial.X : ℝ[X]) • (1 : Matrix W W ℝ[X]) +
        M.map (Polynomial.C : ℝ →+* ℝ[X])).det =
        (ε • (1 : Matrix W W ℝ) + M).det := by
    intro ε M
    have h1 := RingHom.map_det (Polynomial.evalRingHom ε)
      ((Polynomial.X : ℝ[X]) • (1 : Matrix W W ℝ[X]) + M.map (Polynomial.C : ℝ →+* ℝ[X]))
    have h2 : (Polynomial.evalRingHom ε).mapMatrix
        ((Polynomial.X : ℝ[X]) • (1 : Matrix W W ℝ[X]) +
          M.map (Polynomial.C : ℝ →+* ℝ[X])) = ε • (1 : Matrix W W ℝ) + M := by
      ext i j
      by_cases hij : i = j <;> simp [RingHom.mapMatrix_apply, hij]
    rw [h2] at h1
    exact h1

  have hAX_add : ∀ (M₁ M₂ : Matrix W W ℝ),
      ((Polynomial.X : ℝ[X]) • (1 : Matrix W W ℝ[X]) + M₁.map (Polynomial.C : ℝ →+* ℝ[X])) +
          M₂.map (Polynomial.C : ℝ →+* ℝ[X]) =
        (Polynomial.X : ℝ[X]) • (1 : Matrix W W ℝ[X]) +
          (M₁ + M₂).map (Polynomial.C : ℝ →+* ℝ[X]) := by
    intro M₁ M₂
    apply Matrix.ext
    intro i j
    simp only [Matrix.add_apply, Matrix.map_apply, map_add, add_assoc]

  have hq_pos : ∀ ε : ℝ, 0 < ε → 0 ≤ q.eval ε := by
    intro ε hε
    let Aε : Matrix W W ℝ := ε • (1 : Matrix W W ℝ) + A
    have hA_psd : A.PosSemidef := posSemidef_sum E₀ fun g _ => posSemidef_edgeMat φV r₀ g
    have hEps_pd : (ε • (1 : Matrix W W ℝ)).PosDef := Matrix.PosDef.one.smul hε
    have hAε_pd : Aε.PosDef := hEps_pd.add_posSemidef hA_psd
    have hAε_det_pos : 0 < Aε.det := hAε_pd.det_pos
    have hAε_unit : IsUnit Aε.det := isUnit_iff_ne_zero.mpr (ne_of_gt hAε_det_pos)
    have hAε_symm : Aεᵀ = Aε := by
      have h1 : Aε.IsHermitian := hAε_pd.isHermitian
      change Aεᴴ = Aε at h1
      rwa [conjTranspose_eq_transpose_of_trivial] at h1
    have hInv_symm : (Aε⁻¹)ᵀ = Aε⁻¹ := by
      rw [Matrix.transpose_nonsing_inv, hAε_symm]

    let ue : W → ℝ := redVec φV r₀ e
    let uf : W → ℝ := redVec φV r₀ f
    let αe : ℝ := (replicateRow Unit ue * Aε⁻¹ * replicateCol Unit ue) () ()
    let βf : ℝ := (replicateRow Unit uf * Aε⁻¹ * replicateCol Unit uf) () ()
    let γ : ℝ := (replicateRow Unit ue * Aε⁻¹ * replicateCol Unit uf) () ()
    have hγ_symm : (replicateRow Unit uf * Aε⁻¹ * replicateCol Unit ue) () () = γ := by
      dsimp [γ]
      have hTr : (replicateRow Unit ue * Aε⁻¹ * replicateCol Unit uf)ᵀ () () =
          (replicateRow Unit ue * Aε⁻¹ * replicateCol Unit uf) () () := rfl
      rw [← hTr]
      simp only [Matrix.transpose_mul, hInv_symm, Matrix.mul_assoc]
      have hCT : (replicateCol Unit uf)ᵀ = replicateRow Unit uf := by ext i j; rfl
      have hRT : (replicateRow Unit ue)ᵀ = replicateCol Unit ue := by ext i j; rfl
      rw [hCT, hRT]

    have hp00 : p00.eval ε = Aε.det := hEvalDetX ε A
    have hp10 : p10.eval ε = Aε.det * (1 + αe) := by
      dsimp [p10, AX, ReX]
      rw [hAX_add, hEvalDetX, ← add_assoc]
      change (Aε + replicateCol Unit ue * replicateRow Unit ue).det = _
      rw [Matrix.det_add_replicateCol_mul_replicateRow (ι := Unit) hAε_unit ue ue]
      have hU : (1 + replicateRow Unit ue * Aε⁻¹ * replicateCol Unit ue).det = 1 + αe := by
        rw [Matrix.det_unique]
        simp [αe]
      rw [hU]
    have hp01 : p01.eval ε = Aε.det * (1 + βf) := by
      dsimp [p01, AX, RfX]
      rw [hAX_add, hEvalDetX, ← add_assoc]
      change (Aε + replicateCol Unit uf * replicateRow Unit uf).det = _
      rw [Matrix.det_add_replicateCol_mul_replicateRow (ι := Unit) hAε_unit uf uf]
      have hU : (1 + replicateRow Unit uf * Aε⁻¹ * replicateCol Unit uf).det = 1 + βf := by
        rw [Matrix.det_unique]
        simp [βf]
      rw [hU]
    let U2 : Matrix W (Fin 2) ℝ := Matrix.of fun w i => if i = 0 then ue w else uf w
    have hU2Ut : U2 * U2ᵀ = R e + R f := by
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      simp [U2, ue, uf, R, edgeMat, Matrix.mul_apply]
    have hp11 : p11.eval ε = Aε.det * ((1 + αe) * (1 + βf) - γ ^ 2) := by
      dsimp [p11, AX, ReX, RfX]
      rw [hAX_add, hAX_add, hEvalDetX]
      have hAdd : ε • (1 : Matrix W W ℝ) + (A + R e + R f) = Aε + U2 * U2ᵀ := by
        rw [hU2Ut]
        dsimp [Aε]
        abel
      let M2 : Matrix (Fin 2) (Fin 2) ℝ := 1 + U2ᵀ * Aε⁻¹ * U2
      have hDetM2 : (Aε + U2 * U2ᵀ).det = Aε.det * M2.det :=
        Matrix.det_add_mul U2 U2ᵀ hAε_unit
      rw [hAdd, hDetM2, Matrix.det_fin_two]
      have h00 : M2 0 0 = 1 + αe := by
        simp [M2, U2, αe, Matrix.mul_apply]
      have h11 : M2 1 1 = 1 + βf := by
        simp [M2, U2, βf, Matrix.mul_apply]
      have h01 : M2 0 1 = γ := by
        simp [M2, U2, γ, Matrix.mul_apply]
      have h10 : M2 1 0 = γ := by
        rw [← hγ_symm]
        simp [M2, U2, Matrix.mul_apply]
      rw [h00, h11, h01, h10, sq]

    have hq_eval : q.eval ε = (Aε.det * γ) ^ 2 := by
      dsimp [q, c00, c10, c01, c11]
      simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, hp00, hp10, hp01,
        hp11]
      ring
    rw [hq_eval]
    exact sq_nonneg _

  have hq0_nonneg : 0 ≤ q.eval 0 := eval_zero_nonneg_of_pos hq_pos

  have hp00_0 : p00.eval 0 = (N00 : ℝ) := by
    dsimp [p00, AX]
    rw [hEvalDetX 0 A, zero_smul, zero_add]
    simpa using hKirchhoff 0 0
  have hp10_0 : p10.eval 0 = (N00 : ℝ) + (N10 : ℝ) := by
    dsimp [p10, AX, ReX]
    rw [hAX_add, hEvalDetX 0, zero_smul, zero_add]
    simpa using hKirchhoff 1 0
  have hp01_0 : p01.eval 0 = (N00 : ℝ) + (N01 : ℝ) := by
    dsimp [p01, AX, RfX]
    rw [hAX_add, hEvalDetX 0, zero_smul, zero_add]
    simpa using hKirchhoff 0 1
  have hp11_0 : p11.eval 0 = (N00 : ℝ) + (N10 : ℝ) + (N01 : ℝ) + (N11 : ℝ) := by
    dsimp [p11, AX, ReX, RfX]
    rw [hAX_add, hAX_add, hEvalDetX 0, zero_smul, zero_add]
    simpa using hKirchhoff 1 1

  have hq0_eq : q.eval 0 = (N10 : ℝ) * (N01 : ℝ) - (N11 : ℝ) * (N00 : ℝ) := by
    dsimp [q, c00, c10, c01, c11]
    simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, hp00_0, hp10_0,
      hp01_0, hp11_0]
    ring

  rw [hq0_eq] at hq0_nonneg
  have hRealIneq : ((N11 * (N00 + N10 + N01 + N11) : ℕ) : ℝ) ≤
      (((N10 + N11) * (N01 + N11) : ℕ) : ℝ) := by
    push_cast
    linarith
  rw [hCountEF, hCountEmpty, hCountE, hCountF]
  exact Nat.cast_le.mp hRealIneq

end UniformForestsProofs
