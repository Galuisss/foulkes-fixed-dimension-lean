module

public import Foulkes.FrameInterpolation.Blocks
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

@[expose] public section

open scoped BigOperators
open Finset Matrix

namespace Foulkes.FrameInterpolation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {m : ι → ℕ} {c p : ℕ} [Fact p.Prime]
variable {K : Type*} [Field K] [CharP K p]

theorem disjointness_mul_self_of_charP {σ : Type*} [Fintype σ] [DecidableEq σ]
    (hc : c < p) (hsize : 2 * c ≤ Fintype.card σ)
    (hcong : Fintype.card σ ≡ 2 * c [MOD p]) :
    disjointness (σ := σ) (c := c) K * disjointness (σ := σ) (c := c) K = 1 := by
  let φ : ZMod p →+* K := ZMod.castHom (dvd_refl p) K
  have h := congrArg (fun A : Matrix (SizedSubsets σ c) _ (ZMod p) => A.map φ)
    (disjointness_mul_self hc hsize hcong)
  have hmap : (disjointness (σ := σ) (c := c) (ZMod p)).map φ = disjointness K := by
    ext s t
    simp [disjointness, Matrix.map_apply, apply_ite]
  rw [Matrix.map_mul, hmap] at h
  refine h.trans ?_
  ext s t
  simp [Matrix.map_apply, Matrix.one_apply, apply_ite]

/-- The action of disjointness on functions constant on each block profile. -/
def profileDisjointness (K : Type*) [CommSemiring K] : Matrix (BoxDegree m c) (BoxDegree m c) K :=
  fun α β => ∏ i, (((m i - α.val i).choose (β.val i) : ℕ) : K)

theorem disjointness_mulVec_profile (f : BoxDegree m c → K) :
    disjointness K *ᵥ (fun s => f (blockProfile s)) =
      fun s => (profileDisjointness K *ᵥ f) (blockProfile s) := by
  classical
  funext s
  simp only [mulVec, dotProduct, disjointness, profileDisjointness]
  rw [← sum_fiberwise univ (blockProfile (m := m) (c := c))]
  apply sum_congr rfl
  intro β _
  have h (t : SizedSubsets (Σ i, Fin (m i)) c)
      (ht : t ∈ univ.filter (fun t => blockProfile t = β)) :
      (if Disjoint s.val t.val then (1 : K) else 0) * f (blockProfile t) =
      (if Disjoint s.val t.val then f β else 0) := by
    rw [(mem_filter.1 ht).2]
    split_ifs <;> simp
  rw [sum_congr rfl h, ← sum_filter, filter_filter, sum_const, nsmul_eq_mul, card_disjoint_profile,
    Nat.cast_prod]

theorem profileDisjointness_mulVec_injective (hc : c < p) (hsize : 2 * c ≤ ∑ i, m i)
    (hcong : (∑ i, m i) ≡ 2 * c [MOD p]) :
    Function.Injective ((profileDisjointness (m := m) (c := c) K).mulVec) := by
  classical
  have hcard : Fintype.card (Σ i, Fin (m i)) = ∑ i, m i := by simp
  have hinv := disjointness_mul_self_of_charP (K := K)
    (σ := Σ i, Fin (m i)) hc (hcard ▸ hsize) (hcard ▸ hcong)
  intro f g hfg
  have h : disjointness K *ᵥ (fun s => f (blockProfile s)) =
      disjointness K *ᵥ (fun s => g (blockProfile s)) := by
    rw [disjointness_mulVec_profile, disjointness_mulVec_profile, hfg]
  have h' := congrArg (fun f => disjointness K *ᵥ f) h
  simp only [mulVec_mulVec, hinv, one_mulVec] at h'
  exact (blockProfile_surjective m c).injective_comp_right h'

/-- The top-coefficient pairing in the basis of truncated degree-(c) monomials. -/
def boxPairing (K : Type*) [Field K] : Matrix (BoxDegree m c) (BoxDegree m c) K :=
  fun α β => if ∀ i, (α.val i : ℕ) + β.val i ≤ m i then
    ∏ i, ((m i - (α.val i : ℕ) - (β.val i : ℕ)).factorial : K)⁻¹ else 0

theorem factorial_ne_zero_of_lt_char {n : ℕ} (hn : n < p) :
    (n.factorial : K) ≠ 0 := by
  intro h
  exact (not_le_of_gt hn) ((Fact.out : Nat.Prime p).dvd_factorial.1
    ((CharP.cast_eq_zero_iff K p _).1 h))

private def rowFactor (K : Type*) [Field K] (α : BoxDegree m c) : K :=
  ∏ i, ((m i - (α.val i : ℕ)).factorial : K)

private def colFactor (K : Type*) [Field K] (β : BoxDegree m c) : K :=
  ∏ i, ((β.val i : ℕ).factorial : K)⁻¹

omit [DecidableEq ι] in
private theorem profileDisjointness_eq_factor_mul (hm : ∀ i, m i < p)
    (α β : BoxDegree m c) :
    profileDisjointness K α β = rowFactor K α * boxPairing K α β * colFactor K β := by
  classical
  by_cases hab : ∀ i, (α.val i : ℕ) + β.val i ≤ m i
  · rw [boxPairing, ite_eq_left hab, profileDisjointness, rowFactor, colFactor,
      ← prod_mul_distrib, ← prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    have hle : (β.val i : ℕ) ≤ m i - α.val i := by
      have := hab i
      omega
    have hα : m i - (α.val i : ℕ) - (β.val i : ℕ) < p := lt_of_le_of_lt (by omega) (hm i)
    have hβ : (β.val i : ℕ) < p := lt_of_le_of_lt
      (Nat.le_of_lt_succ (β.val i).is_lt) (hm i)
    have hfactor := congrArg (fun t : ℕ => (t : K))
      (Nat.choose_mul_factorial_mul_factorial hle)
    push_cast at hfactor
    rw [← hfactor, mul_inv_cancel_right₀ (factorial_ne_zero_of_lt_char (K := K) hα),
      mul_inv_cancel_right₀ (factorial_ne_zero_of_lt_char (K := K) hβ)]
  · obtain ⟨i, hi⟩ := not_forall.1 hab
    have hi := lt_of_not_ge hi
    have hi' : m i - (α.val i : ℕ) < β.val i := by omega
    rw [boxPairing, ite_eq_right hab, mul_zero, zero_mul]
    unfold profileDisjointness
    exact prod_eq_zero (mem_univ i) (by simp [Nat.choose_eq_zero_of_lt hi'])

/-- The top-coefficient pairing has zero right kernel in characteristic (p). -/
theorem boxPairing_mulVec_injective (hc : c < p) (hm : ∀ i, m i < p)
    (hsize : 2 * c ≤ ∑ i, m i) (hcong : (∑ i, m i) ≡ 2 * c [MOD p]) :
    Function.Injective ((boxPairing (m := m) (c := c) K).mulVec) := by
  classical
  have hcol (β : BoxDegree m c) : colFactor K β ≠ 0 := by
    exact Finset.prod_ne_zero_iff.2 fun i _ => inv_ne_zero
      (factorial_ne_zero_of_lt_char (lt_of_le_of_lt (Nat.le_of_lt_succ (β.val i).is_lt) (hm i)))
  have hmul (f : BoxDegree m c → K) (α : BoxDegree m c) :
      (profileDisjointness K *ᵥ fun β => (colFactor K β)⁻¹ * f β) α =
        rowFactor K α * (boxPairing K *ᵥ f) α := by
    simp only [mulVec, dotProduct, Finset.mul_sum]
    apply sum_congr rfl
    intro β _
    rw [profileDisjointness_eq_factor_mul (p := p) hm, mul_assoc _ _ (_ * _),
      ← mul_assoc (colFactor K β), mul_inv_cancel₀ (hcol β), one_mul, mul_assoc]
  intro f g hfg
  have hh := profileDisjointness_mulVec_injective (K := K) hc hsize hcong
    (a₁ := fun β => (colFactor K β)⁻¹ * f β) (a₂ := fun β => (colFactor K β)⁻¹ * g β)
    (funext fun α => by rw [hmul f, hmul g, hfg])
  funext β
  exact mul_left_cancel₀ (inv_ne_zero (hcol β)) (congrFun hh β)

/-- The pairing identifies the degree-`c` box with its linear dual in monomial coordinates. -/
theorem boxPairing_mulVec_bijective (hc : c < p) (hm : ∀ i, m i < p)
    (hsize : 2 * c ≤ ∑ i, m i) (hcong : (∑ i, m i) ≡ 2 * c [MOD p]) :
    Function.Bijective ((boxPairing (m := m) (c := c) K).mulVec) :=
  ⟨boxPairing_mulVec_injective hc hm hsize hcong,
    (LinearMap.injective_iff_surjective
      (f := (boxPairing (m := m) (c := c) K).mulVecLin)).1
      (boxPairing_mulVec_injective hc hm hsize hcong)⟩

end Foulkes.FrameInterpolation
