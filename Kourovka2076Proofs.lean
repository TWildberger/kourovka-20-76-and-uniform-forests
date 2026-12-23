/-
Copyright 2026 Tyler Wildberger.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.PGroup
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-!
# Kourovka Notebook Problem 20.76 — Muliarchyk's Involution-Twisted $\mathbb{F}_2$-Bilinear $2$-Groups (`Kourovka2076Proofs.lean`)

Formalizes Kyrylo Muliarchyk's negative solution to L. Pyber's Problem 20.76 of *The Kourovka
Notebook* (*Abelian subgroups of finite 2-groups: counterexamples to Problems 20.75 and 20.76*,
2026, Proposition 6.1).
-/

@[expose] public section

open scoped BigOperators Classical

namespace Kourovka2076Proofs

abbrev F2 : Type := ZMod 2
abbrev Vec (d : ℕ) : Type := Fin d → F2
abbrev BilinArr (n m : ℕ) : Type := Fin n → Fin n → Vec m

theorem f2_eq_zero_or_one (x : F2) : x = 0 ∨ x = 1 := by
  revert x
  decide

@[simp] theorem f2_add_self (x : F2) : x + x = 0 := by
  revert x
  decide

@[simp] theorem f2_two : (2 : F2) = 0 := rfl

@[simp] theorem f2_two_mul (x : F2) : 2 * x = 0 := by
  rw [f2_two, zero_mul]

@[simp] theorem f2_mul_two (x : F2) : x * 2 = 0 := by
  rw [f2_two, mul_zero]

@[simp] theorem f2_neg (x : F2) : -x = x := by
  revert x
  decide

theorem f2_sub_eq_add (x y : F2) : x - y = x + y := by
  revert x y
  decide

@[simp] theorem vec_add_self {d : ℕ} (u : Vec d) : u + u = 0 := by
  ext i
  exact f2_add_self (u i)

@[simp] theorem vec_neg {d : ℕ} (u : Vec d) : -u = u := by
  ext i
  exact f2_neg (u i)

theorem vec_sub_eq_add {d : ℕ} (u v : Vec d) : u - v = u + v := by
  ext i
  exact f2_sub_eq_add (u i) (v i)

/-- Bilinear evaluation $B_A(u, v)_k = \sum_{i, j} u_i v_j A_{i, j, k}$ over $\mathbb{F}_2$. -/
def evalA {n m : ℕ} (A : BilinArr n m) (u v : Vec n) : Vec m :=
  fun k => ∑ i : Fin n, ∑ j : Fin n, u i * v j * A i j k

@[simp] theorem evalA_zero_left {n m : ℕ} (A : BilinArr n m) (v : Vec n) :
    evalA A 0 v = 0 := by
  ext k
  simp [evalA]

@[simp] theorem evalA_zero_right {n m : ℕ} (A : BilinArr n m) (u : Vec n) :
    evalA A u 0 = 0 := by
  ext k
  simp [evalA]

theorem evalA_add_left {n m : ℕ} (A : BilinArr n m) (u₁ u₂ v : Vec n) :
    evalA A (u₁ + u₂) v = evalA A u₁ v + evalA A u₂ v := by
  ext k
  simp only [evalA, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem evalA_add_right {n m : ℕ} (A : BilinArr n m) (u v₁ v₂ : Vec n) :
    evalA A u (v₁ + v₂) = evalA A u v₁ + evalA A u v₂ := by
  ext k
  simp only [evalA, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem evalA_smul_left {n m : ℕ} (A : BilinArr n m) (c : F2) (u v : Vec n) :
    evalA A (c • u) v = c • evalA A u v := by
  rcases f2_eq_zero_or_one c with rfl | rfl <;> simp

theorem evalA_smul_right {n m : ℕ} (A : BilinArr n m) (c : F2) (u v : Vec n) :
    evalA A u (c • v) = c • evalA A u v := by
  rcases f2_eq_zero_or_one c with rfl | rfl <;> simp

theorem evalA_add_B {n m : ℕ} (A₁ A₂ : BilinArr n m) (u v : Vec n) :
    evalA (A₁ + A₂) u v = evalA A₁ u v + evalA A₂ u v := by
  ext k
  simp only [evalA, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

@[simp] theorem evalA_zero_B {n m : ℕ} (u v : Vec n) :
    evalA (0 : BilinArr n m) u v = 0 := by
  ext k
  simp [evalA]

/-! ### 1. The Index-2 Subgroup $T(A)$ and Outer Involution $\sigma$ -/

@[ext]
structure TGroup (n m : ℕ) (A : BilinArr n m) : Type where
  u : Vec n
  v : Vec n
  z : Vec m
  w : Vec m
deriving DecidableEq

namespace TGroup

def equivTuple (n m : ℕ) (A : BilinArr n m) :
    TGroup n m A ≃ Vec n × Vec n × Vec m × Vec m where
  toFun x := (x.u, x.v, x.z, x.w)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance {n m : ℕ} {A : BilinArr n m} : Fintype (TGroup n m A) :=
  Fintype.ofEquiv _ (equivTuple n m A).symm

instance {n m : ℕ} {A : BilinArr n m} : Mul (TGroup n m A) where
  mul x y := ⟨x.u + y.u, x.v + y.v, x.z + y.z + evalA A x.u y.v, x.w + y.w + evalA A y.v x.u⟩

instance {n m : ℕ} {A : BilinArr n m} : One (TGroup n m A) where
  one := ⟨0, 0, 0, 0⟩

instance {n m : ℕ} {A : BilinArr n m} : Inv (TGroup n m A) where
  inv x := ⟨x.u, x.v, x.z + evalA A x.u x.v, x.w + evalA A x.v x.u⟩

@[simp] theorem mul_u {n m : ℕ} {A : BilinArr n m} (x y : TGroup n m A) :
    (x * y).u = x.u + y.u := rfl
@[simp] theorem mul_v {n m : ℕ} {A : BilinArr n m} (x y : TGroup n m A) :
    (x * y).v = x.v + y.v := rfl
@[simp] theorem mul_z {n m : ℕ} {A : BilinArr n m} (x y : TGroup n m A) :
    (x * y).z = x.z + y.z + evalA A x.u y.v := rfl
@[simp] theorem mul_w {n m : ℕ} {A : BilinArr n m} (x y : TGroup n m A) :
    (x * y).w = x.w + y.w + evalA A y.v x.u := rfl

@[simp] theorem one_u {n m : ℕ} {A : BilinArr n m} : (1 : TGroup n m A).u = 0 := rfl
@[simp] theorem one_v {n m : ℕ} {A : BilinArr n m} : (1 : TGroup n m A).v = 0 := rfl
@[simp] theorem one_z {n m : ℕ} {A : BilinArr n m} : (1 : TGroup n m A).z = 0 := rfl
@[simp] theorem one_w {n m : ℕ} {A : BilinArr n m} : (1 : TGroup n m A).w = 0 := rfl

@[simp] theorem inv_u {n m : ℕ} {A : BilinArr n m} (x : TGroup n m A) : x⁻¹.u = x.u := rfl
@[simp] theorem inv_v {n m : ℕ} {A : BilinArr n m} (x : TGroup n m A) : x⁻¹.v = x.v := rfl
@[simp] theorem inv_z {n m : ℕ} {A : BilinArr n m} (x : TGroup n m A) :
    x⁻¹.z = x.z + evalA A x.u x.v := rfl
@[simp] theorem inv_w {n m : ℕ} {A : BilinArr n m} (x : TGroup n m A) :
    x⁻¹.w = x.w + evalA A x.v x.u := rfl

instance {n m : ℕ} {A : BilinArr n m} : Group (TGroup n m A) where
  mul_assoc x y q := by
    apply TGroup.ext
    · exact add_assoc _ _ _
    · exact add_assoc _ _ _
    · ext k
      simp only [mul_z, mul_u, mul_v, evalA_add_left, evalA_add_right, Pi.add_apply]
      ring
    · ext k
      simp only [mul_w, mul_u, mul_v, evalA_add_left, evalA_add_right, Pi.add_apply]
      ring
  one_mul x := by
    apply TGroup.ext <;> simp
  mul_one x := by
    apply TGroup.ext <;> simp
  inv_mul_cancel x := by
    apply TGroup.ext
    · exact vec_add_self x.u
    · exact vec_add_self x.v
    · ext k
      simp only [mul_z, inv_z, inv_u, one_z, Pi.add_apply, Pi.zero_apply]
      ring_nf
      simp
    · ext k
      simp only [mul_w, inv_w, inv_u, one_w, Pi.add_apply, Pi.zero_apply]
      ring_nf
      simp

/-- The outer involution $\sigma(u, v, z, w) = (v, u, w + B_A(v, u), z + B_A(u, v))$. -/
def sigma {n m : ℕ} (A : BilinArr n m) (x : TGroup n m A) : TGroup n m A :=
  ⟨x.v, x.u, x.w + evalA A x.v x.u, x.z + evalA A x.u x.v⟩

@[simp] theorem sigma_involutive {n m : ℕ} (A : BilinArr n m) (x : TGroup n m A) :
    sigma A (sigma A x) = x := by
  apply TGroup.ext
  · rfl
  · rfl
  · ext k
    show (x.z k + evalA A x.u x.v k) + evalA A x.u x.v k = x.z k
    rw [add_assoc, f2_add_self, add_zero]
  · ext k
    show (x.w k + evalA A x.v x.u k) + evalA A x.v x.u k = x.w k
    rw [add_assoc, f2_add_self, add_zero]

@[simp] theorem sigma_one {n m : ℕ} (A : BilinArr n m) :
    sigma A (1 : TGroup n m A) = 1 := by
  apply TGroup.ext <;> simp [sigma]

theorem sigma_mul {n m : ℕ} (A : BilinArr n m) (x y : TGroup n m A) :
    sigma A (x * y) = sigma A x * sigma A y := by
  apply TGroup.ext
  · rfl
  · rfl
  · ext k
    simp only [sigma, mul_u, mul_v, mul_z, mul_w, evalA_add_left, evalA_add_right, Pi.add_apply]
    ring_nf
    simp
  · ext k
    simp only [sigma, mul_u, mul_v, mul_z, mul_w, evalA_add_left, evalA_add_right, Pi.add_apply]
    ring_nf
    simp

theorem sigma_inv {n m : ℕ} (A : BilinArr n m) (x : TGroup n m A) :
    sigma A x⁻¹ = (sigma A x)⁻¹ := by
  apply mul_left_cancel (a := sigma A x)
  rw [← sigma_mul, mul_inv_cancel, sigma_one, mul_inv_cancel]

end TGroup

/-! ### 2. The Semidirect Product $G(A) = T(A) \rtimes_{\sigma} C_2$ -/

@[ext]
structure MGroup (n m : ℕ) (A : BilinArr n m) : Type where
  t : TGroup n m A
  b : Bool
deriving DecidableEq

namespace MGroup

open TGroup

def equivTuple (n m : ℕ) (A : BilinArr n m) :
    MGroup n m A ≃ Vec n × Vec n × Vec m × Vec m × Bool where
  toFun g := (g.t.u, g.t.v, g.t.z, g.t.w, g.b)
  invFun p := ⟨⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1⟩, p.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance {n m : ℕ} {A : BilinArr n m} : Fintype (MGroup n m A) :=
  Fintype.ofEquiv _ (equivTuple n m A).symm

def act {n m : ℕ} (A : BilinArr n m) (b : Bool) (x : TGroup n m A) : TGroup n m A :=
  if b then sigma A x else x

@[simp] theorem act_false {n m : ℕ} (A : BilinArr n m) (x : TGroup n m A) :
    act A false x = x := rfl

@[simp] theorem act_true {n m : ℕ} (A : BilinArr n m) (x : TGroup n m A) :
    act A true x = sigma A x := rfl

@[simp] theorem act_one {n m : ℕ} (A : BilinArr n m) (b : Bool) :
    act A b (1 : TGroup n m A) = 1 := by
  cases b <;> simp

theorem act_mul {n m : ℕ} (A : BilinArr n m) (b : Bool) (x y : TGroup n m A) :
    act A b (x * y) = act A b x * act A b y := by
  cases b <;> simp [sigma_mul]

theorem act_act {n m : ℕ} (A : BilinArr n m) (b₁ b₂ : Bool) (x : TGroup n m A) :
    act A b₁ (act A b₂ x) = act A (xor b₁ b₂) x := by
  cases b₁ <;> cases b₂ <;> simp

instance {n m : ℕ} {A : BilinArr n m} : Mul (MGroup n m A) where
  mul g h := ⟨g.t * act A g.b h.t, xor g.b h.b⟩

instance {n m : ℕ} {A : BilinArr n m} : One (MGroup n m A) where
  one := ⟨1, false⟩

instance {n m : ℕ} {A : BilinArr n m} : Inv (MGroup n m A) where
  inv g := ⟨act A g.b g.t⁻¹, g.b⟩

@[simp] theorem mul_t {n m : ℕ} {A : BilinArr n m} (g h : MGroup n m A) :
    (g * h).t = g.t * act A g.b h.t := rfl
@[simp] theorem mul_b {n m : ℕ} {A : BilinArr n m} (g h : MGroup n m A) :
    (g * h).b = xor g.b h.b := rfl
@[simp] theorem one_t {n m : ℕ} {A : BilinArr n m} : (1 : MGroup n m A).t = 1 := rfl
@[simp] theorem one_b {n m : ℕ} {A : BilinArr n m} : (1 : MGroup n m A).b = false := rfl
@[simp] theorem inv_t {n m : ℕ} {A : BilinArr n m} (g : MGroup n m A) :
    g⁻¹.t = act A g.b g.t⁻¹ := rfl
@[simp] theorem inv_b {n m : ℕ} {A : BilinArr n m} (g : MGroup n m A) :
    g⁻¹.b = g.b := rfl

instance {n m : ℕ} {A : BilinArr n m} : Group (MGroup n m A) where
  mul_assoc g h k := by
    apply MGroup.ext
    · simp only [mul_t, mul_b, act_mul, act_act, mul_assoc]
    · simp only [mul_b]
      cases g.b <;> cases h.b <;> cases k.b <;> rfl
  one_mul g := by
    apply MGroup.ext
    · simp
    · simp only [mul_b, one_b]
      cases g.b <;> rfl
  mul_one g := by
    apply MGroup.ext
    · simp
    · simp only [mul_b, one_b]
      cases g.b <;> rfl
  inv_mul_cancel g := by
    apply MGroup.ext
    · simp [← act_mul]
    · simp only [mul_b, inv_b, one_b]
      cases g.b <;> rfl

theorem card_mgroup (n m : ℕ) (A : BilinArr n m) :
    Nat.card (MGroup n m A) = 2 ^ (2 * n + 2 * m + 1) := by
  rw [Nat.card_eq_fintype_card, Fintype.card_congr (equivTuple n m A)]
  simp only [Fintype.card_prod, Fintype.card_pi, Fintype.card_fin, ZMod.card, Finset.prod_const,
    Finset.card_univ, Fintype.card_bool]
  ring

theorem isPGroup_two (n m : ℕ) (A : BilinArr n m) :
    IsPGroup 2 (MGroup n m A) :=
  IsPGroup.of_card (card_mgroup n m A)

/-- The elementary abelian subgroup $H = \{(u, 0, z, w, \mathsf{false})\}$ of order $2^{n + 2m}$. -/
def elemSubgroup (n m : ℕ) (A : BilinArr n m) : Subgroup (MGroup n m A) where
  carrier := { g | g.b = false ∧ g.t.v = 0 }
  one_mem' := ⟨rfl, rfl⟩
  mul_mem' {g h} hg hh := by
    refine ⟨?_, ?_⟩
    · simp [hg.1, hh.1]
    · simp [hg.1, hg.2, hh.2]
  inv_mem' {g} hg := by
    refine ⟨hg.1, ?_⟩
    simp [hg.1, hg.2]

theorem elemSubgroup_comm (n m : ℕ) (A : BilinArr n m) :
    IsMulCommutative (elemSubgroup n m A) := by
  refine ⟨⟨fun g h => Subtype.ext ?_⟩⟩
  rcases g with ⟨⟨⟨ug, vg, zg, wg⟩, bg⟩, hbg, hvg⟩
  rcases h with ⟨⟨⟨uh, vh, zh, wh⟩, bh⟩, hbh, hvh⟩
  dsimp at hbg hvg hbh hvh
  subst hbg hbh hvg hvh
  apply MGroup.ext
  · apply TGroup.ext <;> simp [add_comm]
  · rfl

def elemSubgroupEquiv (n m : ℕ) (A : BilinArr n m) :
    elemSubgroup n m A ≃ Vec n × Vec m × Vec m where
  toFun g := (g.1.t.u, g.1.t.z, g.1.t.w)
  invFun p := ⟨⟨⟨p.1, 0, p.2.1, p.2.2⟩, false⟩, rfl, rfl⟩
  left_inv g := by
    rcases g with ⟨⟨⟨u, v, z, w⟩, b⟩, hb, hv⟩
    dsimp at hb hv
    subst hb hv
    rfl
  right_inv _ := rfl

theorem card_elemSubgroup (n m : ℕ) (A : BilinArr n m) :
    Nat.card (elemSubgroup n m A) = 2 ^ (n + 2 * m) := by
  rw [Nat.card_eq_fintype_card, Fintype.card_congr (elemSubgroupEquiv n m A)]
  simp only [Fintype.card_prod, Fintype.card_pi, Fintype.card_fin, ZMod.card, Finset.prod_const,
    Finset.card_univ]
  ring

end MGroup

/-! ### 3. Bounding Abelian Normal Subgroups under Absence of $r$-Dimensional Isotropic Subspaces -/

def IsotropicOn {n m : ℕ} (A : BilinArr n m) (X : Submodule F2 (Vec n)) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, evalA A x y + evalA A y x = 0

def NoIsoR {n m : ℕ} (A : BilinArr n m) (r : ℕ) : Prop :=
  ∀ X : Submodule F2 (Vec n), IsotropicOn A X → Module.finrank F2 X < r

section AbelianNormalBound

open TGroup MGroup

theorem card_abelian_normal_le {n m r : ℕ} (hm : 1 ≤ m) (_hr : 1 ≤ r) (A : BilinArr n m)
    (hNoIso : NoIsoR A r) (H : Subgroup (MGroup n m A))
    (hNorm : H.Normal) (hComm : IsMulCommutative H) :
    Nat.card H ≤ 2 ^ (2 * m + 2 * (r - 1)) := by
  -- Step 1: Intersection H0 = { t : TGroup | ⟨t, false⟩ ∈ H }
  let H0 : Set (TGroup n m A) := { t | (⟨t, false⟩ : MGroup n m A) ∈ H }
  have hH0_one : (1 : TGroup n m A) ∈ H0 := H.one_mem
  have hH0_mul : ∀ {t₁ t₂}, t₁ ∈ H0 → t₂ ∈ H0 → t₁ * t₂ ∈ H0 := by
    intro t₁ t₂ h₁ h₂
    exact H.mul_mem h₁ h₂
  have hH0_inv : ∀ {t}, t ∈ H0 → t⁻¹ ∈ H0 := by
    intro t ht
    exact H.inv_mem ht
  have hH0_sigma : ∀ {t}, t ∈ H0 → sigma A t ∈ H0 := by
    intro t ht
    have hconj := hNorm.conj_mem ⟨t, false⟩ ht ⟨1, true⟩
    have hsimp : (⟨1, true⟩ : MGroup n m A) * ⟨t, false⟩ * (⟨1, true⟩ : MGroup n m A)⁻¹ =
        ⟨sigma A t, false⟩ := by
      apply MGroup.ext <;> simp
    rwa [hsimp] at hconj
  have hH0_comm : ∀ {t₁ t₂}, t₁ ∈ H0 → t₂ ∈ H0 → t₁ * t₂ = t₂ * t₁ := by
    intro t₁ t₂ h₁ h₂
    have heq : (⟨t₁, false⟩ : MGroup n m A) * ⟨t₂, false⟩ = ⟨t₂, false⟩ * ⟨t₁, false⟩ := by
      simpa only [Subgroup.coe_mul] using
        congr_arg Subtype.val (hComm.is_comm.comm (⟨⟨t₁, false⟩, h₁⟩ : H) ⟨⟨t₂, false⟩, h₂⟩)
    exact congr_arg MGroup.t heq

  -- Step 2: Subspace L ≤ Vec n × Vec n of (u, v)-projections of H0
  let L : Submodule F2 (Vec n × Vec n) :=
    { carrier := { p | ∃ t ∈ H0, (t.u, t.v) = p }
      zero_mem' := ⟨1, hH0_one, rfl⟩
      add_mem' := by
        rintro _ _ ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, rfl⟩
        exact ⟨t₁ * t₂, hH0_mul ht₁ ht₂, rfl⟩
      smul_mem' := by
        intro c p hp
        rcases f2_eq_zero_or_one c with rfl | rfl
        · simp only [zero_smul]
          exact ⟨1, hH0_one, rfl⟩
        · simpa using hp }
  have hL_swap : ∀ {u v : Vec n}, (u, v) ∈ L → (v, u) ∈ L := by
    rintro u v ⟨t, ht, hp⟩
    rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
    exact ⟨sigma A t, hH0_sigma ht, rfl⟩

  -- Step 3: Diagonal subspace X = { x | (x, x) ∈ L } is A-isotropic
  let X : Submodule F2 (Vec n) :=
    { carrier := { x | (x, x) ∈ L }
      zero_mem' := L.zero_mem
      add_mem' := fun {x y} hx hy => L.add_mem hx hy
      smul_mem' := fun c {x} hx => L.smul_mem c hx }
  have hX_iso : IsotropicOn A X := by
    intro x hx y hy
    rcases hx with ⟨tx, htx, hpx⟩
    rcases hy with ⟨ty, hty, hpy⟩
    rcases Prod.mk.inj hpx with ⟨hxu, hxv⟩
    rcases Prod.mk.inj hpy with ⟨hyu, hyv⟩
    have hc := congr_arg TGroup.z (hH0_comm htx hty)
    simp only [mul_z, hxu, hxv, hyu, hyv] at hc
    ext k
    have hck := congr_fun hc k
    simp only [Pi.add_apply, Pi.zero_apply] at hck ⊢
    calc
      evalA A x y k + evalA A y x k
          = (tx.z k + ty.z k + evalA A x y k) + (tx.z k + ty.z k + evalA A y x k) := by
            ring_nf
            simp
      _ = (ty.z k + tx.z k + evalA A y x k) + (tx.z k + ty.z k + evalA A y x k) := by
            rw [hck]
      _ = 0 := by
            ring_nf
            simp
  have hX_dim : Module.finrank F2 X ≤ r - 1 := Nat.le_pred_of_lt (hNoIso X hX_iso)

  -- Step 4: Bound finrank L ≤ 2 * finrank X via δ(u, v) = u + v
  let δ : L →ₗ[F2] Vec n :=
    { toFun := fun p => p.1.1 + p.1.2
      map_add' := fun p q => by
        change (p.1.1 + q.1.1) + (p.1.2 + q.1.2) = (p.1.1 + p.1.2) + (q.1.1 + q.1.2)
        abel
      map_smul' := fun c p => by
        rcases f2_eq_zero_or_one c with rfl | rfl <;> simp }
  have hRange_le : LinearMap.range δ ≤ X := by
    rintro _ ⟨p, rfl⟩
    have hp1 : (p.1.1, p.1.2) ∈ L := p.property
    have hp2 : (p.1.2, p.1.1) ∈ L := hL_swap hp1
    have hsum : (p.1.1, p.1.2) + (p.1.2, p.1.1) ∈ L := L.add_mem hp1 hp2
    have hpair : (p.1.1, p.1.2) + (p.1.2, p.1.1) = (p.1.1 + p.1.2, p.1.1 + p.1.2) := by
      ext <;> simp [add_comm]
    rw [hpair] at hsum
    exact hsum
  let kerEquivX : LinearMap.ker δ ≃ₗ[F2] X :=
    { toFun := fun p =>
        ⟨p.1.1.1, by
          have h0 : p.1.1.1 + p.1.1.2 = 0 := p.property
          have heq : p.1.1.2 = p.1.1.1 := by
            calc
              p.1.1.2 = (p.1.1.1 + p.1.1.1) + p.1.1.2 := by simp
              _ = p.1.1.1 + (p.1.1.1 + p.1.1.2) := by abel
              _ = p.1.1.1 := by rw [h0, add_zero]
          have hmem : (p.1.1.1, p.1.1.2) ∈ L := p.1.property
          rwa [heq] at hmem⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun c _ => by rcases f2_eq_zero_or_one c with rfl | rfl <;> rfl
      invFun := fun x => ⟨⟨(x.1, x.1), x.property⟩, vec_add_self x.1⟩
      left_inv := fun p => by
        apply Subtype.ext
        apply Subtype.ext
        have h0 : p.1.1.1 + p.1.1.2 = 0 := p.property
        have heq : p.1.1.2 = p.1.1.1 := by
          calc
            p.1.1.2 = (p.1.1.1 + p.1.1.1) + p.1.1.2 := by simp
            _ = p.1.1.1 + (p.1.1.1 + p.1.1.2) := by abel
            _ = p.1.1.1 := by rw [h0, add_zero]
        ext <;> simp [heq]
      right_inv := fun _ => rfl }
  have hDimL : Module.finrank F2 L ≤ 2 * (r - 1) := by
    have hrk := LinearMap.finrank_range_add_finrank_ker δ
    have h1 : Module.finrank F2 (LinearMap.range δ) ≤ Module.finrank F2 X :=
      Submodule.finrank_mono hRange_le
    have h2 : Module.finrank F2 (LinearMap.ker δ) = Module.finrank F2 X :=
      kerEquivX.finrank_eq
    omega
  have hCardL : Fintype.card L ≤ 2 ^ (2 * (r - 1)) := by
    let bL : Module.Basis (Fin (Module.finrank F2 L)) F2 L := Module.finBasis F2 L
    have hcard : Fintype.card L = 2 ^ Module.finrank F2 L := by
      rw [Fintype.card_congr bL.equivFun.toEquiv]
      simp [F2]
    rw [hcard]
    exact Nat.pow_le_pow_right (by decide) hDimL

  -- Step 5: Fiber decomposition of H0 over L with kernel K0 = { t ∈ H0 | t.u = 0 ∧ t.v = 0 }
  let K0 : Type := { t : TGroup n m A // t ∈ H0 ∧ t.u = 0 ∧ t.v = 0 }
  let H0Type : Type := { t : TGroup n m A // t ∈ H0 }
  have hCardH0 : Fintype.card H0Type ≤ Fintype.card L * Fintype.card K0 := by
    choose rep hrep_mem hrep_eq using fun (p : L) => p.property
    let φ : H0Type → L × K0 := fun t =>
      let lp : L := ⟨(t.1.u, t.1.v), ⟨t.1, t.2, rfl⟩⟩
      let r0 := rep lp
      (lp, ⟨r0⁻¹ * t.1, hH0_mul (hH0_inv (hrep_mem lp)) t.2, by
        have hu : r0.u = t.1.u := congr_arg Prod.fst (hrep_eq lp)
        simp [hu],
        by
        have hv : r0.v = t.1.v := congr_arg Prod.snd (hrep_eq lp)
        simp [hv]⟩)
    have hφ_inj : Function.Injective φ := by
      intro t₁ t₂ h
      have hlp : (⟨(t₁.1.u, t₁.1.v), ⟨t₁.1, t₁.2, rfl⟩⟩ : L) =
          ⟨(t₂.1.u, t₂.1.v), ⟨t₂.1, t₂.2, rfl⟩⟩ := congr_arg Prod.fst h
      have hk : ((φ t₁).2 : TGroup n m A) = ((φ t₂).2 : TGroup n m A) :=
        congr_arg (fun x => x.2.1) h
      dsimp [φ] at hk
      rw [hlp] at hk
      apply Subtype.ext
      exact mul_left_cancel hk
    simpa [Fintype.card_prod] using Fintype.card_le_of_injective φ hφ_inj

  -- Step 6: Split on whether H lies entirely inside b = false or intersects b = true
  rw [Nat.card_eq_fintype_card]
  by_cases hOut : ∃ g : H, g.1.b = true
  · obtain ⟨g₀, hg₀b⟩ := hOut
    have hK0_diag : ∀ k : K0, k.1.z = k.1.w := by
      intro k
      rcases k with ⟨tk, htk_mem, htu, htv⟩
      let gk : H := ⟨⟨tk, false⟩, htk_mem⟩
      have heq : (⟨tk, false⟩ : MGroup n m A) * g₀.1 = g₀.1 * ⟨tk, false⟩ := by
        simpa only [Subgroup.coe_mul] using congr_arg Subtype.val (hComm.is_comm.comm gk g₀)
      have hz := congr_arg (fun g : MGroup n m A => g.t.z) heq
      dsimp at hz
      rw [hg₀b] at hz
      simp only [act_true, sigma, htu, htv, evalA_zero_left, evalA_zero_right, add_zero] at hz
      ext i
      have hzi := congr_fun hz i
      simp only [Pi.add_apply] at hzi
      calc
        tk.z i = (g₀.1.t.z i + g₀.1.t.z i) + tk.z i := by simp
        _ = g₀.1.t.z i + (tk.z i + g₀.1.t.z i) := by ring
        _ = g₀.1.t.z i + (g₀.1.t.z i + tk.w i) := by rw [hzi]
        _ = (g₀.1.t.z i + g₀.1.t.z i) + tk.w i := by ring
        _ = tk.w i := by simp
    let ψK : K0 → Vec m := fun k => k.1.z
    have hψK_inj : Function.Injective ψK := by
      intro k₁ k₂ hk
      dsimp [ψK] at hk
      apply Subtype.ext
      apply TGroup.ext
      · rw [k₁.2.2.1, k₂.2.2.1]
      · rw [k₁.2.2.2, k₂.2.2.2]
      · exact hk
      · rw [← hK0_diag k₁, ← hK0_diag k₂, hk]
    have hCardK0 : Fintype.card K0 ≤ 2 ^ m := by
      have hvec : Fintype.card (Vec m) = 2 ^ m := by simp [Vec, F2]
      rw [← hvec]
      exact Fintype.card_le_of_injective ψK hψK_inj
    let ψH : H → Bool × H0Type := fun g =>
      if hb : g.1.b = true then
        (true, ⟨(g₀.1⁻¹ * g.1).t, by
          have hmem : g₀.1⁻¹ * g.1 ∈ H := H.mul_mem (H.inv_mem g₀.property) g.property
          have hbf : (g₀.1⁻¹ * g.1).b = false := by simp [hg₀b, hb]
          have hEq : (⟨(g₀.1⁻¹ * g.1).t, false⟩ : MGroup n m A) = g₀.1⁻¹ * g.1 := by
            apply MGroup.ext
            · rfl
            · exact hbf.symm
          change (⟨(g₀.1⁻¹ * g.1).t, false⟩ : MGroup n m A) ∈ H
          rw [hEq]
          exact hmem⟩)
      else
        (false, ⟨g.1.t, by
          have hbf : g.1.b = false := Bool.eq_false_iff.mpr hb
          have hEq : (⟨g.1.t, false⟩ : MGroup n m A) = g.1 := by
            apply MGroup.ext
            · rfl
            · exact hbf.symm
          change (⟨g.1.t, false⟩ : MGroup n m A) ∈ H
          rw [hEq]
          exact g.property⟩)
    have hψH_inj : Function.Injective ψH := by
      intro g₁ g₂ h
      have hfst : (ψH g₁).1 = (ψH g₂).1 := congr_arg Prod.fst h
      have hsnd : ((ψH g₁).2 : TGroup n m A) = ((ψH g₂).2 : TGroup n m A) :=
        congr_arg (fun x => x.2.1) h
      by_cases hb₁ : g₁.1.b = true <;> by_cases hb₂ : g₂.1.b = true
      · simp only [ψH, hb₁, hb₂] at hsnd
        have hbf₁ : (g₀.1⁻¹ * g₁.1).b = false := by simp [hg₀b, hb₁]
        have hbf₂ : (g₀.1⁻¹ * g₂.1).b = false := by simp [hg₀b, hb₂]
        have hmul : g₀.1⁻¹ * g₁.1 = g₀.1⁻¹ * g₂.1 := by
          apply MGroup.ext
          · exact hsnd
          · rw [hbf₁, hbf₂]
        exact Subtype.ext (mul_left_cancel hmul)
      · simp [ψH, hb₁, hb₂] at hfst
      · simp [ψH, hb₁, hb₂] at hfst
      · simp only [ψH, hb₁, hb₂] at hsnd
        have hbf₁ : g₁.1.b = false := Bool.eq_false_iff.mpr hb₁
        have hbf₂ : g₂.1.b = false := Bool.eq_false_iff.mpr hb₂
        apply Subtype.ext
        apply MGroup.ext
        · exact hsnd
        · rw [hbf₁, hbf₂]
    have hCardH : Fintype.card H ≤ 2 * Fintype.card H0Type := by
      simpa [Fintype.card_prod, Fintype.card_bool] using Fintype.card_le_of_injective ψH hψH_inj
    calc
      Fintype.card H ≤ 2 * Fintype.card H0Type := hCardH
      _ ≤ 2 * (Fintype.card L * Fintype.card K0) := Nat.mul_le_mul_left 2 hCardH0
      _ ≤ 2 * (2 ^ (2 * (r - 1)) * 2 ^ m) :=
          Nat.mul_le_mul_left 2 (Nat.mul_le_mul hCardL hCardK0)
      _ = 2 ^ (1 + m + 2 * (r - 1)) := by ring
      _ ≤ 2 ^ (2 * m + 2 * (r - 1)) := Nat.pow_le_pow_right (by decide) (by omega)
  · have hOut' : ∀ g : H, g.1.b ≠ true := fun g hg => hOut ⟨g, hg⟩
    let ψK : K0 → Vec m × Vec m := fun k => (k.1.z, k.1.w)
    have hψK_inj : Function.Injective ψK := by
      intro k₁ k₂ hk
      rcases Prod.mk.inj hk with ⟨hz, hw⟩
      apply Subtype.ext
      apply TGroup.ext
      · rw [k₁.2.2.1, k₂.2.2.1]
      · rw [k₁.2.2.2, k₂.2.2.2]
      · exact hz
      · exact hw
    have hCardK0 : Fintype.card K0 ≤ 2 ^ (2 * m) := by
      have hvec : Fintype.card (Vec m × Vec m) = 2 ^ (2 * m) := by
        simp only [Fintype.card_prod, Fintype.card_pi, Fintype.card_fin, ZMod.card,
          Finset.prod_const, Finset.card_univ]
        ring
      rw [← hvec]
      exact Fintype.card_le_of_injective ψK hψK_inj
    let ψH : H → H0Type := fun g =>
      ⟨g.1.t, by
        have hbf : g.1.b = false := Bool.eq_false_iff.mpr (hOut' g)
        have hEq : (⟨g.1.t, false⟩ : MGroup n m A) = g.1 := by
          apply MGroup.ext
          · rfl
          · exact hbf.symm
        change (⟨g.1.t, false⟩ : MGroup n m A) ∈ H
        rw [hEq]
        exact g.property⟩
    have hψH_inj : Function.Injective ψH := by
      intro g₁ g₂ h
      have hbf₁ : g₁.1.b = false := Bool.eq_false_iff.mpr (hOut' g₁)
      have hbf₂ : g₂.1.b = false := Bool.eq_false_iff.mpr (hOut' g₂)
      apply Subtype.ext
      apply MGroup.ext
      · exact congr_arg Subtype.val h
      · rw [hbf₁, hbf₂]
    calc
      Fintype.card H ≤ Fintype.card H0Type := Fintype.card_le_of_injective ψH hψH_inj
      _ ≤ Fintype.card L * Fintype.card K0 := hCardH0
      _ ≤ 2 ^ (2 * (r - 1)) * 2 ^ (2 * m) := Nat.mul_le_mul hCardL hCardK0
      _ = 2 ^ (2 * m + 2 * (r - 1)) := by ring

end AbelianNormalBound

/-! ### 4. Finite $\mathbb{F}_2$-Grassmannian & Alternating-Restriction Counting -/

def linMapEquivFun (s n : ℕ) : (Vec s →ₗ[F2] Vec n) ≃ (Fin s → Vec n) where
  toFun f i := f (Pi.single i 1)
  invFun M :=
    { toFun := fun v => ∑ i : Fin s, v i • M i
      map_add' := fun u v => by
        simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        rcases f2_eq_zero_or_one c with rfl | rfl <;> simp }
  left_inv f := by
    apply LinearMap.ext
    intro v
    change (∑ i : Fin s, v i • f (Pi.single i 1)) = f v
    have hv : v = ∑ i : Fin s, v i • Pi.single i 1 := by
      ext k
      simp [Pi.single_apply]
    conv_rhs => rw [hv, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul]
  right_inv M := by
    ext i j
    simp [Pi.single_apply, Finset.sum_apply, apply_ite (fun v : Vec n => v j)]

noncomputable instance instFintypeLinMapVec (s n : ℕ) : Fintype (Vec s →ₗ[F2] Vec n) :=
  Fintype.ofEquiv (Fin s → Vec n) (linMapEquivFun s n).symm

noncomputable instance instFintypeSubmoduleVec (n : ℕ) : Fintype (Submodule F2 (Vec n)) := by
  haveI : Finite (Submodule F2 (Vec n)) :=
    Finite.of_injective (fun S : Submodule F2 (Vec n) => (S : Set (Vec n))) SetLike.coe_injective
  exact Fintype.ofFinite (Submodule F2 (Vec n))

abbrev InjHom (s r : ℕ) : Type :=
  { f : Vec s →ₗ[F2] Vec r // Function.Injective f }

abbrev UpperIdx (r : ℕ) : Type :=
  { p : Fin r × Fin r // p.1 < p.2 }

theorem card_linMap_vec (s n : ℕ) :
    Fintype.card (Vec s →ₗ[F2] Vec n) = 2 ^ (s * n) := by
  rw [Fintype.card_congr (linMapEquivFun s n)]
  simp only [Fintype.card_pi, Fintype.card_fin, ZMod.card, Finset.prod_const, Finset.card_univ,
    ← pow_mul, mul_comm n s]

def extVecLin (s : ℕ) : Vec s →ₗ[F2] Vec (s + 1) where
  toFun x := Fin.lastCases 0 x
  map_add' x y := by
    ext i
    refine Fin.lastCases ?_ ?_ i
    · simp
    · intro j
      simp
  map_smul' c x := by
    rcases f2_eq_zero_or_one c with rfl | rfl <;>
      ext i <;> refine Fin.lastCases (by simp) (fun j => by simp) i

theorem vec_succ_decomp {s : ℕ} (y : Vec (s + 1)) :
    y = extVecLin s (y ∘ Fin.castSucc) + y (Fin.last s) • Pi.single (Fin.last s) 1 := by
  ext i
  refine Fin.lastCases ?_ ?_ i
  · simp [extVecLin]
  · intro j
    simp [extVecLin, Fin.castSucc_ne_last]

theorem sigma_injHom_ext {s r : ℕ}
    {p q : Σ f : InjHom s r, { w : Vec r // w ∉ LinearMap.range f.1 }}
    (h1 : p.1 = q.1) (h2 : p.2.1 = q.2.1) : p = q := by
  rcases p with ⟨f₁, ⟨w₁, hw₁⟩⟩
  rcases q with ⟨f₂, ⟨w₂, hw₂⟩⟩
  dsimp at h1 h2
  subst h1 h2
  rfl

def injHomSuccEquiv (s r : ℕ) :
    InjHom (s + 1) r ≃ Σ f : InjHom s r, { w : Vec r // w ∉ LinearMap.range f.1 } where
  toFun F :=
    let f : Vec s →ₗ[F2] Vec r := F.1.comp (extVecLin s)
    have hf_inj : Function.Injective f := by
      intro x₁ x₂ h
      have hext : extVecLin s x₁ = extVecLin s x₂ := F.2 h
      ext j
      have := congr_fun hext (Fin.castSucc j)
      simpa [extVecLin] using this
    let w : Vec r := F.1 (Pi.single (Fin.last s) 1)
    have hw : w ∉ LinearMap.range f := by
      rintro ⟨x, hx⟩
      have hEq : F.1 (extVecLin s x) = F.1 (Pi.single (Fin.last s) 1) := hx
      have hIn := F.2 hEq
      have hlast := congr_fun hIn (Fin.last s)
      simp [extVecLin] at hlast
    ⟨⟨f, hf_inj⟩, ⟨w, hw⟩⟩
  invFun p :=
    let F : Vec (s + 1) →ₗ[F2] Vec r :=
      { toFun := fun y => p.1.1 (y ∘ Fin.castSucc) + y (Fin.last s) • p.2.1
        map_add' := fun y₁ y₂ => by
          have : (y₁ + y₂) ∘ Fin.castSucc = y₁ ∘ Fin.castSucc + y₂ ∘ Fin.castSucc := rfl
          rw [this, map_add, Pi.add_apply, add_smul]
          abel
        map_smul' := fun c y => by
          rcases f2_eq_zero_or_one c with rfl | rfl <;> simp }
    have hF_inj : Function.Injective F := by
      rw [injective_iff_map_eq_zero]
      intro y hy
      dsimp [F] at hy
      rcases f2_eq_zero_or_one (y (Fin.last s)) with hyl | hyl1
      · rw [hyl, zero_smul, add_zero] at hy
        have hinit : y ∘ Fin.castSucc = 0 := (injective_iff_map_eq_zero p.1.1).mp p.1.2 _ hy
        ext i
        refine Fin.lastCases hyl (fun j => congr_fun hinit j) i
      · rw [hyl1, one_smul] at hy
        have hweq : p.2.1 = p.1.1 (y ∘ Fin.castSucc) := by
          calc
            p.2.1 = (p.1.1 (y ∘ Fin.castSucc) + p.1.1 (y ∘ Fin.castSucc)) + p.2.1 := by simp
            _ = p.1.1 (y ∘ Fin.castSucc) + (p.1.1 (y ∘ Fin.castSucc) + p.2.1) := by abel
            _ = p.1.1 (y ∘ Fin.castSucc) := by rw [hy, add_zero]
        exact False.elim (p.2.2 ⟨y ∘ Fin.castSucc, hweq.symm⟩)
    ⟨F, hF_inj⟩
  left_inv F := by
    apply Subtype.ext
    apply LinearMap.ext
    intro y
    change F.1 (extVecLin s (y ∘ Fin.castSucc)) +
        y (Fin.last s) • F.1 (Pi.single (Fin.last s) 1) = F.1 y
    rw [← map_smul, ← map_add, ← vec_succ_decomp y]
  right_inv p := by
    rcases p with ⟨⟨f, hf⟩, ⟨w, hw⟩⟩
    refine sigma_injHom_ext ?_ ?_
    · apply Subtype.ext
      apply LinearMap.ext
      intro x
      change f (extVecLin s x ∘ Fin.castSucc) + (extVecLin s x (Fin.last s)) • w = f x
      have h1 : extVecLin s x ∘ Fin.castSucc = x := by
        ext j
        simp [extVecLin]
      have h2 : extVecLin s x (Fin.last s) = 0 := by simp [extVecLin]
      rw [h1, h2, zero_smul, add_zero]
    · let eLast : Vec (s + 1) := Pi.single (Fin.last s) 1
      change f (eLast ∘ Fin.castSucc) + eLast (Fin.last s) • w = w
      have h1 : eLast ∘ Fin.castSucc = 0 := by
        ext j
        simp [eLast, Fin.castSucc_ne_last]
      have h2 : eLast (Fin.last s) = 1 := by simp [eLast]
      rw [h1, map_zero, zero_add, h2, one_smul]

theorem card_injHom (r : ℕ) :
    ∀ s ≤ r, Fintype.card (InjHom s r) = ∏ i : Fin s, (2 ^ r - 2 ^ i.val)
  | 0, _ => by
    have h1 : Fintype.card (InjHom 0 r) = 1 :=
      Fintype.card_eq_one_iff.mpr
        ⟨⟨0, fun x y _ => Subsingleton.elim x y⟩, fun f => by
          apply Subtype.ext
          apply LinearMap.ext
          intro x
          rw [Subsingleton.elim x 0, map_zero, LinearMap.zero_apply]⟩
    rw [h1]
    simp
  | s + 1, hs => by
    rw [Fintype.card_congr (injHomSuccEquiv s r), Fintype.card_sigma]
    have hcompl : ∀ f : InjHom s r,
        Fintype.card { w : Vec r // w ∉ LinearMap.range f.1 } = 2 ^ r - 2 ^ s := by
      intro f
      have hRangeCard : Fintype.card { w : Vec r // w ∈ LinearMap.range f.1 } = 2 ^ s := by
        have hbij : Function.Bijective f.1.rangeRestrict :=
          ⟨fun x y h => f.2 (congr_arg Subtype.val h), f.1.surjective_rangeRestrict⟩
        change Fintype.card (LinearMap.range f.1) = 2 ^ s
        rw [← Fintype.card_of_bijective hbij]
        simp [Vec, F2]
      have hSubCompl := Fintype.card_subtype_compl (fun w : Vec r => w ∈ LinearMap.range f.1)
      have hVecCard : Fintype.card (Vec r) = 2 ^ r := by simp [Vec, F2]
      change Fintype.card { w : Vec r // ¬ w ∈ LinearMap.range f.1 } = 2 ^ r - 2 ^ s
      omega
    simp only [hcompl, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    rw [card_injHom r s (Nat.le_of_succ_le hs), Fin.prod_univ_castSucc]
    rfl

theorem card_subspaces_mul_lt (n r : ℕ) (hr : 1 ≤ r) :
    Fintype.card { X : Submodule F2 (Vec n) // Module.finrank F2 X = r } *
        (∏ i : Fin r, (2 ^ r - 2 ^ i.val)) < 2 ^ (r * n) := by
  let SubR := { X : Submodule F2 (Vec n) // Module.finrank F2 X = r }
  have hfinVecR : Module.finrank F2 (Vec r) = r := by
    simp
  let eX : ∀ X : SubR, Vec r ≃ₗ[F2] X.1 := fun X =>
    LinearEquiv.ofFinrankEq (Vec r) X.1 (hfinVecR.trans X.2.symm)
  let Φ : SubR × InjHom r r → { h : Vec r →ₗ[F2] Vec n // h ≠ 0 } := fun p =>
    let hmap : Vec r →ₗ[F2] Vec n := p.1.1.subtype.comp ((eX p.1).toLinearMap.comp p.2.1)
    have hmap_inj : Function.Injective hmap :=
      Subtype.val_injective.comp ((eX p.1).injective.comp p.2.2)
    have hne : hmap ≠ 0 := by
      intro h0
      let i0 : Fin r := ⟨0, hr⟩
      have hv0 : (Pi.single i0 (1 : F2) : Vec r) ≠ 0 := by
        intro hc
        have := congr_fun hc i0
        simp at this
      have := hmap_inj (by rw [h0, LinearMap.zero_apply, map_zero] : hmap (Pi.single i0 1) = hmap 0)
      exact hv0 this
    ⟨hmap, hne⟩
  have hRange : ∀ p : SubR × InjHom r r, LinearMap.range (Φ p).1 = p.1.1 := by
    intro p
    have hg_surj : Function.Surjective p.2.1 := Finite.surjective_of_injective p.2.2
    ext u
    constructor
    · rintro ⟨w, rfl⟩
      exact ((eX p.1) (p.2.1 w)).2
    · intro hu
      obtain ⟨w, hw⟩ := hg_surj ((eX p.1).symm ⟨u, hu⟩)
      refine ⟨w, ?_⟩
      change ((eX p.1) (p.2.1 w)).1 = u
      rw [hw, LinearEquiv.apply_symm_apply]
  have hΦ_inj : Function.Injective Φ := by
    intro p₁ p₂ h
    have hmap : (Φ p₁).1 = (Φ p₂).1 := congr_arg Subtype.val h
    have hX : p₁.1 = p₂.1 := by
      apply Subtype.ext
      rw [← hRange p₁, ← hRange p₂, hmap]
    rcases p₁ with ⟨X₁, g₁⟩
    rcases p₂ with ⟨X₂, g₂⟩
    dsimp at hX
    subst hX
    refine Prod.ext rfl (Subtype.ext ?_)
    apply LinearMap.ext
    intro w
    have hw := congr_arg (fun f => f w) hmap
    exact (eX X₁).injective (Subtype.val_injective hw)
  have hle := Fintype.card_le_of_injective Φ hΦ_inj
  rw [Fintype.card_prod, card_injHom r r le_rfl] at hle
  have hNonzeroCard : Fintype.card { h : Vec r →ₗ[F2] Vec n // h ≠ 0 } < 2 ^ (r * n) := by
    rw [← card_linMap_vec r n]
    exact Fintype.card_lt_of_injective_not_surjective Subtype.val Subtype.val_injective
      fun hsurj => by
        obtain ⟨⟨h, hh⟩, h0⟩ := hsurj 0
        exact hh h0
  exact lt_of_le_of_lt hle hNonzeroCard

theorem nat_card_eq_card_mul_card_ker {α β : Type*} [AddCommGroup α] [AddCommGroup β]
    [Finite α] [Finite β] (ψ : α →+ β) (hsurj : Function.Surjective ψ) :
    Nat.card α = Nat.card β * Nat.card ψ.ker := by
  choose sec hsec using hsurj
  let e : β × ψ.ker ≃ α :=
    { toFun := fun p => sec p.1 + p.2.1
      invFun := fun a => (ψ a, ⟨a - sec (ψ a), by simp [hsec]⟩)
      left_inv := fun p => by
        apply Prod.ext
        · have h0 : ψ p.2.1 = 0 := p.2.2
          simp [hsec, h0]
        · apply Subtype.ext
          have h0 : ψ p.2.1 = 0 := p.2.2
          simp [hsec, h0]
      right_inv := fun a => add_sub_cancel (sec (ψ a)) a }
  rw [← Nat.card_prod, Nat.card_congr e]

theorem exists_no_isotropic_subspace (n m r : ℕ) (hr : 1 ≤ r)
    (hBound : 2 ^ (r * n) ≤
      (∏ i : Fin r, (2 ^ r - 2 ^ i.val)) * 2 ^ (m * Fintype.card (UpperIdx r))) :
    ∃ A : BilinArr n m, NoIsoR A r := by
  let SubR := { X : Submodule F2 (Vec n) // Module.finrank F2 X = r }
  have hSubLt : Fintype.card SubR < 2 ^ (m * Fintype.card (UpperIdx r)) := by
    have h1 := card_subspaces_mul_lt n r hr
    have h2 : Fintype.card SubR * (∏ i : Fin r, (2 ^ r - 2 ^ i.val)) <
        2 ^ (m * Fintype.card (UpperIdx r)) * (∏ i : Fin r, (2 ^ r - 2 ^ i.val)) := by
      calc
        Fintype.card SubR * (∏ i : Fin r, (2 ^ r - 2 ^ i.val)) < 2 ^ (r * n) := h1
        _ ≤ (∏ i : Fin r, (2 ^ r - 2 ^ i.val)) * 2 ^ (m * Fintype.card (UpperIdx r)) := hBound
        _ = 2 ^ (m * Fintype.card (UpperIdx r)) * (∏ i : Fin r, (2 ^ r - 2 ^ i.val)) :=
            mul_comm _ _
    exact (Nat.mul_lt_mul_right (by
      rw [← card_injHom r r le_rfl]
      exact Fintype.card_pos_iff.mpr ⟨⟨LinearMap.id, Function.injective_id⟩⟩)).mp h2

  have hTargetCard : Nat.card (UpperIdx r → Vec m) = 2 ^ (m * Fintype.card (UpperIdx r)) := by
    rw [Nat.card_eq_fintype_card]
    simp only [Fintype.card_pi, Fintype.card_fin, ZMod.card, Finset.prod_const,
      Finset.card_univ, ← pow_mul, mul_comm m]

  have hfinVecR : Module.finrank F2 (Vec r) = r := by
    simp

  have hFiber : ∀ X : SubR,
      Nat.card { A : BilinArr n m // IsotropicOn A X.1 } * Nat.card (UpperIdx r → Vec m) ≤
        Nat.card (BilinArr n m) := by
    intro X
    let eX : Vec r ≃ₗ[F2] X.1 := LinearEquiv.ofFinrankEq (Vec r) X.1 (hfinVecR.trans X.2.symm)
    let fX : Vec r →ₗ[F2] Vec n := X.1.subtype.comp eX.toLinearMap
    obtain ⟨Y, hXY⟩ := Submodule.exists_isCompl X.1
    let gX : Vec n →ₗ[F2] Vec r :=
      eX.symm.toLinearMap.comp
        ((LinearMap.fst F2 X.1 Y).comp (X.1.prodEquivOfIsCompl Y hXY).symm.toLinearMap)
    have hgf : ∀ w : Vec r, gX (fX w) = w := by
      intro w
      have hprod : (X.1.prodEquivOfIsCompl Y hXY) (eX w, (0 : Y)) = (eX w : Vec n) := by
        change (eX w : Vec n) + ((0 : Y) : Vec n) = (eX w : Vec n)
        simp
      have hsymm : (X.1.prodEquivOfIsCompl Y hXY).symm (eX w : Vec n) = (eX w, (0 : Y)) :=
        (X.1.prodEquivOfIsCompl Y hXY).symm_apply_eq.mpr hprod.symm
      dsimp [gX, fX]
      rw [hsymm]
      exact eX.symm_apply_apply w

    let ψ : BilinArr n m →+ (UpperIdx r → Vec m) :=
      { toFun := fun A pq =>
          evalA A (fX (Pi.single pq.1.1 1)) (fX (Pi.single pq.1.2 1)) +
            evalA A (fX (Pi.single pq.1.2 1)) (fX (Pi.single pq.1.1 1))
        map_zero' := by
          ext pq k
          simp
        map_add' := fun A₁ A₂ => by
          ext pq k
          simp only [evalA_add_B, Pi.add_apply]
          abel }

    have hψ_surj : Function.Surjective ψ := by
      intro tgt
      let A : BilinArr n m := fun i j k =>
        ∑ p : Fin r, ∑ q : Fin r,
          if h : p < q then
            gX (Pi.single i 1) p * gX (Pi.single j 1) q * tgt ⟨(p, q), h⟩ k
          else 0
      have heval : ∀ (u v : Vec n) (k : Fin m),
          evalA A u v k = ∑ p : Fin r, ∑ q : Fin r,
            if h : p < q then (gX u p * gX v q) * tgt ⟨(p, q), h⟩ k else 0 := by
        intro u v k
        have hu : u = ∑ i : Fin n, u i • Pi.single i 1 := by
          ext i₀
          simp [Pi.single_apply]
        have hv : v = ∑ j : Fin n, v j • Pi.single j 1 := by
          ext j₀
          simp [Pi.single_apply]
        have hgu : ∀ p : Fin r, gX u p = ∑ i : Fin n, u i * gX (Pi.single i 1) p := by
          intro p
          conv_lhs => rw [hu]
          simp [map_sum, map_smul, Finset.sum_apply]
        have hgv : ∀ q : Fin r, gX v q = ∑ j : Fin n, v j * gX (Pi.single j 1) q := by
          intro q
          conv_lhs => rw [hv]
          simp [map_sum, map_smul, Finset.sum_apply]
        let term : Fin n → Fin n → Fin r → Fin r → F2 := fun i j p q =>
          if h : p < q then
            (u i * gX (Pi.single i 1) p) * (v j * gX (Pi.single j 1) q) * tgt ⟨(p, q), h⟩ k
          else 0
        have hStep1 : evalA A u v k = ∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin r, ∑ q : Fin r, term i j p q := by
          dsimp [evalA, A, term]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ => ?_
          split_ifs <;> ring
        have hStep2 : (∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin r, ∑ q : Fin r, term i j p q) =
            ∑ i : Fin n, ∑ p : Fin r, ∑ q : Fin r, ∑ j : Fin n, term i j p q := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
        have hStep3 : (∑ i : Fin n, ∑ p : Fin r, ∑ q : Fin r, ∑ j : Fin n, term i j p q) =
            ∑ p : Fin r, ∑ q : Fin r, ∑ i : Fin n, ∑ j : Fin n, term i j p q := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
        rw [hStep1, hStep2, hStep3]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
        dsimp [term]
        by_cases h : p < q
        · simp only [h, ↓reduceDIte, hgu p, hgv q, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
        · simp [h]

      refine ⟨A, ?_⟩
      ext ⟨⟨p₀, q₀⟩, hpq⟩ k
      dsimp [ψ]
      rw [heval, heval, hgf, hgf]
      let ep : Vec r := Pi.single p₀ 1
      let eq : Vec r := Pi.single q₀ 1
      change (∑ p : Fin r, ∑ q : Fin r,
          if h : p < q then (ep p * eq q) * tgt ⟨(p, q), h⟩ k else 0) +
        (∑ p : Fin r, ∑ q : Fin r,
          if h : p < q then (eq p * ep q) * tgt ⟨(p, q), h⟩ k else 0) =
        tgt ⟨(p₀, q₀), hpq⟩ k
      have h1 : (∑ p : Fin r, ∑ q : Fin r,
          if h : p < q then (ep p * eq q) * tgt ⟨(p, q), h⟩ k else 0) = tgt ⟨(p₀, q₀), hpq⟩ k := by
        rw [Finset.sum_eq_single p₀]
        · rw [Finset.sum_eq_single q₀]
          · simp [ep, eq, hpq]
          · intro q _ hq
            simp [eq, Pi.single_eq_of_ne hq]
          · simp
        · intro p _ hp
          refine Finset.sum_eq_zero fun q _ => ?_
          simp [ep, Pi.single_eq_of_ne hp]
        · simp
      have h2 : (∑ p : Fin r, ∑ q : Fin r,
          if h : p < q then (eq p * ep q) * tgt ⟨(p, q), h⟩ k else 0) = 0 := by
        refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => ?_
        by_cases hp : p = q₀
        · by_cases hq : q = p₀
          · have hnot : ¬ p < q := by
              rw [hp, hq]
              exact Nat.not_lt.mpr (le_of_lt hpq)
            simp [hnot]
          · simp [ep, Pi.single_eq_of_ne hq]
        · simp [eq, Pi.single_eq_of_ne hp]
      rw [h1, h2, add_zero]

    have hCardKer := nat_card_eq_card_mul_card_ker ψ hψ_surj
    have hSubKer : ∀ A : BilinArr n m, IsotropicOn A X.1 → A ∈ ψ.ker := by
      intro A hIso
      change ψ A = 0
      ext pq k
      have hmem₁ : fX (Pi.single pq.1.1 1) ∈ X.1 := (eX (Pi.single pq.1.1 1)).2
      have hmem₂ : fX (Pi.single pq.1.2 1) ∈ X.1 := (eX (Pi.single pq.1.2 1)).2
      exact congr_fun (hIso _ hmem₁ _ hmem₂) k
    let inclKer : { A : BilinArr n m // IsotropicOn A X.1 } → ψ.ker :=
      fun a => ⟨a.1, hSubKer a.1 a.2⟩
    have hincl_inj : Function.Injective inclKer :=
      fun a b h => Subtype.ext (congr_arg (fun k : ψ.ker => (k : BilinArr n m)) h)
    have hLeKer : Nat.card { A : BilinArr n m // IsotropicOn A X.1 } ≤ Nat.card ψ.ker :=
      Nat.card_le_card_of_injective inclKer hincl_inj
    calc
      Nat.card { A : BilinArr n m // IsotropicOn A X.1 } * Nat.card (UpperIdx r → Vec m)
          ≤ Nat.card ψ.ker * Nat.card (UpperIdx r → Vec m) := Nat.mul_le_mul_right _ hLeKer
      _ = Nat.card (UpperIdx r → Vec m) * Nat.card ψ.ker := mul_comm _ _
      _ = Nat.card (BilinArr n m) := hCardKer.symm

  -- Union bound over SubR
  by_contra hNoEx
  have hAllBadR : ∀ A : BilinArr n m, ∃ X : SubR, IsotropicOn A X.1 := by
    intro A
    have hExY : ∃ Y : Submodule F2 (Vec n), IsotropicOn A Y ∧ r ≤ Module.finrank F2 Y := by
      by_contra hNone
      exact hNoEx ⟨A, fun Y hY => Nat.lt_of_not_ge fun hge => hNone ⟨Y, hY, hge⟩⟩
    obtain ⟨Y, hYiso, hYrk⟩ := hExY
    let d := Module.finrank F2 Y
    let bY : Module.Basis (Fin d) F2 Y := Module.finBasis F2 Y
    let emb0 : Vec r →ₗ[F2] Y :=
      { toFun := fun w => ∑ p : Fin r, w p • bY (Fin.castLE hYrk p)
        map_add' := fun w₁ w₂ => by simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun c w => by rcases f2_eq_zero_or_one c with rfl | rfl <;> simp }
    let emb : Vec r →ₗ[F2] Vec n := Y.subtype.comp emb0
    have hemb_inj : Function.Injective emb := by
      rw [injective_iff_map_eq_zero]
      intro w hw
      have hwY : (∑ p : Fin r, w p • bY (Fin.castLE hYrk p)) = 0 := Subtype.val_injective hw
      have hli := bY.linearIndependent.comp (Fin.castLE hYrk) (Fin.castLE_injective hYrk)
      ext p
      exact Fintype.linearIndependent_iff.mp hli w hwY p
    let Xsub : Submodule F2 (Vec n) := LinearMap.range emb
    have hXsub_rk : Module.finrank F2 Xsub = r := by
      have heq := (LinearEquiv.ofInjective emb hemb_inj).finrank_eq
      exact heq.symm.trans hfinVecR
    have hXsub_le : Xsub ≤ Y := by
      rintro _ ⟨w, rfl⟩
      exact (∑ p : Fin r, w p • bY (Fin.castLE hYrk p)).2
    refine ⟨⟨Xsub, hXsub_rk⟩, fun x hx y hy => hYiso x (hXsub_le hx) y (hXsub_le hy)⟩

  choose badX hbadX using hAllBadR
  let ι : BilinArr n m → Σ X : SubR, { A : BilinArr n m // IsotropicOn A X.1 } :=
    fun A => ⟨badX A, ⟨A, hbadX A⟩⟩
  have hι_inj : Function.Injective ι := by
    intro A₁ A₂ h
    exact congr_arg (fun s => s.2.1) h
  have hTotalLe : Nat.card (BilinArr n m) ≤
      ∑ X : SubR, Nat.card { A : BilinArr n m // IsotropicOn A X.1 } := by
    have hle := Nat.card_le_card_of_injective ι hι_inj
    rw [Nat.card_eq_fintype_card (α := Σ X : SubR, { A : BilinArr n m // IsotropicOn A X.1 }),
      Fintype.card_sigma] at hle
    refine le_trans hle (Finset.sum_le_sum fun X _ => ?_)
    rw [Nat.card_eq_fintype_card]
  have hMulLe : Nat.card (BilinArr n m) * Nat.card (UpperIdx r → Vec m) ≤
      Fintype.card SubR * Nat.card (BilinArr n m) := by
    calc
      Nat.card (BilinArr n m) * Nat.card (UpperIdx r → Vec m)
          ≤ (∑ X : SubR, Nat.card { A : BilinArr n m // IsotropicOn A X.1 }) *
              Nat.card (UpperIdx r → Vec m) := Nat.mul_le_mul_right _ hTotalLe
      _ = ∑ X : SubR, (Nat.card { A : BilinArr n m // IsotropicOn A X.1 } *
            Nat.card (UpperIdx r → Vec m)) := Finset.sum_mul _ _ _
      _ ≤ ∑ _X : SubR, Nat.card (BilinArr n m) :=
          Finset.sum_le_sum fun X _ => hFiber X
      _ = Fintype.card SubR * Nat.card (BilinArr n m) := by
          simp
  have hBilinPos : 0 < Nat.card (BilinArr n m) := Nat.card_pos_iff.mpr ⟨⟨0⟩, inferInstance⟩
  rw [mul_comm (Nat.card (BilinArr n m)) (Nat.card (UpperIdx r → Vec m)), hTargetCard] at hMulLe
  have hGe : 2 ^ (m * Fintype.card (UpperIdx r)) ≤ Fintype.card SubR :=
    Nat.le_of_mul_le_mul_right hMulLe hBilinPos
  exact absurd hSubLt (not_lt_of_ge hGe)

/-! ### 5. Muliarchyk's Proposition 6.1 ($|G_0| = 2^{145}$) & Smaller Order-$2^{141}$ Counterexamples -/

set_option exponentiation.threshold 512 in
theorem exists_muliarchyk_prop_6_1_group :
    ∃ (G : Type) (_ : Group G) (_ : Finite G),
      IsPGroup 2 G ∧ Nat.card G = 2 ^ 145 ∧
      (∀ H : Subgroup G, H.Normal ∧ IsMulCommutative H → Nat.card H ≤ 2 ^ 42) ∧
      (∃ H : Subgroup G, IsMulCommutative H ∧ Nat.card H = 2 ^ 85) := by
  have hUpper9 : Fintype.card (UpperIdx 9) = 36 := by decide
  have hProd9 : 2 ^ 79 ≤ ∏ i : Fin 9, (2 ^ 9 - 2 ^ i.val) := by decide
  have hBound : 2 ^ (9 * 59) ≤
      (∏ i : Fin 9, (2 ^ 9 - 2 ^ i.val)) * 2 ^ (13 * Fintype.card (UpperIdx 9)) := by
    rw [hUpper9]
    have hexp : 9 * 59 = 79 + 452 := by decide
    have hmul : 13 * 36 = 468 := by decide
    rw [hexp, hmul, pow_add]
    exact Nat.mul_le_mul hProd9 (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 452 ≤ 468))
  obtain ⟨A, hNoIso⟩ := exists_no_isotropic_subspace 59 13 9 (by decide) hBound
  refine ⟨MGroup 59 13 A, inferInstance, inferInstance, MGroup.isPGroup_two 59 13 A, ?_, ?_, ?_⟩
  · exact MGroup.card_mgroup 59 13 A
  · intro H ⟨hN, hAb⟩
    exact card_abelian_normal_le (by decide) (by decide) A hNoIso H hN hAb
  · refine ⟨MGroup.elemSubgroup 59 13 A, MGroup.elemSubgroup_comm 59 13 A, ?_⟩
    exact MGroup.card_elemSubgroup 59 13 A

set_option exponentiation.threshold 512 in
theorem exists_order_2_pow_141_counterexample :
    ∃ (G : Type) (_ : Group G) (_ : Finite G),
      IsPGroup 2 G ∧ Nat.card G = 2 ^ 141 ∧
      (∀ H : Subgroup G, H.Normal ∧ IsMulCommutative H → Nat.card H ≤ 2 ^ 40) ∧
      (∃ H : Subgroup G, IsMulCommutative H ∧ Nat.card H = 2 ^ 81) := by
  have hUpper10 : Fintype.card (UpperIdx 10) = 45 := by decide
  have hProd10 : 2 ^ 98 ≤ ∏ i : Fin 10, (2 ^ 10 - 2 ^ i.val) := by decide
  have hBound : 2 ^ (10 * 59) ≤
      (∏ i : Fin 10, (2 ^ 10 - 2 ^ i.val)) * 2 ^ (11 * Fintype.card (UpperIdx 10)) := by
    rw [hUpper10]
    have hexp : 10 * 59 = 98 + 492 := by decide
    have hmul : 11 * 45 = 495 := by decide
    rw [hexp, hmul, pow_add]
    exact Nat.mul_le_mul hProd10 (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 492 ≤ 495))
  obtain ⟨A, hNoIso⟩ := exists_no_isotropic_subspace 59 11 10 (by decide) hBound
  refine ⟨MGroup 59 11 A, inferInstance, inferInstance, MGroup.isPGroup_two 59 11 A, ?_, ?_, ?_⟩
  · exact MGroup.card_mgroup 59 11 A
  · intro H ⟨hN, hAb⟩
    exact card_abelian_normal_le (by decide) (by decide) A hNoIso H hN hAb
  · refine ⟨MGroup.elemSubgroup 59 11 A, MGroup.elemSubgroup_comm 59 11 A, ?_⟩
    exact MGroup.card_elemSubgroup 59 11 A

theorem kourovka_20_76_proof :
    ¬ (∀ p : ℕ, ∀ _hp : p.Prime, ∀ G : Type, ∀ _ : Group G, ∀ _hg : IsPGroup p G, ∀ _ : Finite G,
      ∀ k : ℕ, ∀ _h : ∀ H : Subgroup G, H.Normal ∧ IsMulCommutative H → Nat.card H ≤ p ^ k,
      (∀ H : Subgroup G, IsMulCommutative H → Nat.card H ≤ p ^ (2 * k))) := by
  intro hall
  obtain ⟨G, hGrp, hFin, hP, _, hNormBound, ⟨H, hHComm, hHCard⟩⟩ :=
    exists_muliarchyk_prop_6_1_group
  have hle := hall 2 Nat.prime_two G hGrp hP hFin 42 hNormBound H hHComm
  rw [hHCard] at hle
  have hlt : ¬ (2 ^ 85 ≤ 2 ^ (2 * 42)) := by
    intro hc
    have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hc
    omega
  exact hlt hle

end Kourovka2076Proofs
