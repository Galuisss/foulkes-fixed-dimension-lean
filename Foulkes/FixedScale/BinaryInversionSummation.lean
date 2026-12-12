import Foulkes.FixedScale.BinaryRealInversion
import Foulkes.FixedScale.BinaryComparison

open scoped BigOperators
open Filter Topology

namespace Foulkes.FixedScale

namespace Configuration

noncomputable def binaryRealTail {r : ℕ} (x : Configuration r) (i j : ℕ) (rows : BinarySmallShapes x.tail) : ℝ :=
  binaryCommonTailCoefficientInt (fun h : Fin (r+1) ↦ x.rows h.succ.succ) i j rows

noncomputable def binaryPrincipalMass {r : ℕ} (x : Configuration r) : ℝ :=
  ∑ m ∈ (binarySmallCountSet x.tail 0 0).filter (fun m ↦ 9*x.tail ≤ 10*(∑ v, m v)),
    ∑ rows ∈ binarySmallShapeSet m, x.binaryRealTail 0 0 rows*x.binaryRealTerm 0 0 m rows 0

noncomputable def binaryLongMass {r : ℕ} (x : Configuration r) (i j : ℕ) (f : ℝ → ℝ) : ℝ :=
  ∑ m ∈ (binarySmallCountSet x.tail i j).filter (fun m ↦ 9*x.tail ≤ 10*(∑ v, m v)),
    ∑ rows ∈ binarySmallShapeSet m, x.binaryRealTail i j rows*f (x.binaryRealTerm i j m rows 0)

noncomputable def binaryShortMass {r : ℕ} (x : Configuration r) (i j : ℕ) (f : ℝ → ℝ) : ℝ :=
  ∑ m ∈ (binarySmallCountSet x.tail i j).filter (fun m ↦ 10*(∑ v, m v) < 9*x.tail),
    ∑ rows ∈ binarySmallShapeSet m, x.binaryRealTail i j rows*f (x.binaryRealTerm i j m rows 0)

noncomputable def binaryLongError {r : ℕ} (x : Configuration r) : ℝ :=
  ∑ i ∈ Finset.range (r+2), ∑ j ∈ Finset.range (r+2),
    if 0 < i+j then (-1 : ℝ)^(i+j)*x.binaryLongMass i j id else 0

noncomputable def binaryShortError {r : ℕ} (x : Configuration r) : ℝ :=
  ∑ i ∈ Finset.range (r+2), ∑ j ∈ Finset.range (r+2),
    (-1 : ℝ)^(i+j)*x.binaryShortMass i j id

theorem binaryRealTail_nonneg {r : ℕ} (x : Configuration r) (i j : ℕ)
    {m : Fin x.tail → ℕ} {rows : BinarySmallShapes x.tail} (hrows : rows ∈ binarySmallShapeSet m) :
    0 ≤ x.binaryRealTail i j rows := by
  unfold binaryRealTail
  exact_mod_cast binaryCommonTailCoefficientInt_nonneg (tail := fun h : Fin (r+1) ↦ x.rows h.succ.succ)
    (fun a b h ↦ x.sorted (Fin.succ_le_succ_iff.mpr (Fin.succ_le_succ_iff.mpr h))) i j hrows

/-- The real inversion sum splits exactly at the same length and
cross-Weyl cutoffs as in the binary proof. -/
theorem multiplicity_difference_eq_binary_masses {r : ℕ} (x : Configuration r) (ha : 2*x.tail ≤ x.a) :
    (x.targetMultiplicity : ℝ)-(x.sourceMultiplicity : ℝ) =
      x.binaryPrincipalMass+x.binaryLongError+x.binaryShortError := by
  rw [x.multiplicity_difference_eq_binary_real_inversion ha (fun _ _ _ _ ↦ 0)]
  change (∑ i ∈ Finset.range (r+2), ∑ j ∈ Finset.range (r+2),
    ∑ m ∈ binarySmallCountSet x.tail i j, ∑ rows ∈ binarySmallShapeSet m,
      (-1 : ℝ)^(i+j)*x.binaryRealTail i j rows*x.binaryRealTerm i j m rows 0) = _
  have hsplit (i j : ℕ) :
      (∑ m ∈ binarySmallCountSet x.tail i j, ∑ rows ∈ binarySmallShapeSet m,
        (-1 : ℝ)^(i+j)*x.binaryRealTail i j rows*x.binaryRealTerm i j m rows 0) =
        (-1 : ℝ)^(i+j)*(x.binaryLongMass i j id+x.binaryShortMass i j id) := by
    unfold binaryLongMass binaryShortMass
    rw [Finset.sum_filter,Finset.sum_filter,← Finset.sum_add_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    by_cases h : 9*x.tail ≤ 10*(∑ v, m v)
    · rw [ite_eq_left h,ite_eq_right (not_lt.mpr h),add_zero,Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
    · rw [ite_eq_right h,ite_eq_left (lt_of_not_ge h),zero_add,Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
  simp_rw [hsplit,mul_add,Finset.sum_add_distrib]
  unfold binaryShortError binaryLongError
  congr 1
  have hpieces (i j : ℕ) : (-1 : ℝ)^(i+j)*x.binaryLongMass i j id =
      (if i = 0 ∧ j = 0 then x.binaryPrincipalMass else 0) +
      (if 0 < i+j then (-1 : ℝ)^(i+j)*x.binaryLongMass i j id else 0) := by
    by_cases h : i = 0 ∧ j = 0
    · obtain ⟨rfl,rfl⟩ := h
      simp only [pow_zero,one_mul,eq_self,true_and,ite_true,lt_irrefl,ite_false,add_zero]
      rfl
    · have hp : 0 < i+j := by omega
      simp only [h,hp,ite_false,ite_true,zero_add]
  calc
    _ = ∑ i ∈ Finset.range (r+2), ∑ j ∈ Finset.range (r+2),
      ((if i = 0 ∧ j = 0 then x.binaryPrincipalMass else 0) +
      (if 0 < i+j then (-1 : ℝ)^(i+j)*x.binaryLongMass i j id else 0)) := by
      exact Finset.sum_congr rfl (fun i _ ↦ Finset.sum_congr rfl (fun j _ ↦ hpieces i j))
    _ = _ := by
      simp only [Finset.sum_add_distrib]
      congr 1
      have h0 : 0 ∈ Finset.range (r+2) := Finset.mem_range.mpr (by omega)
      simp [h0,ite_and]

theorem abs_binaryLongError_le {r : ℕ} (x : Configuration r) :
    |x.binaryLongError| ≤ ∑ i ∈ Finset.range (r+2), ∑ j ∈ Finset.range (r+2),
      if 0 < i+j then x.binaryLongMass i j abs else 0 := by
  unfold binaryLongError
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  by_cases h : 0 < i+j
  · simp only [h,ite_true,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,binaryLongMass,id_eq]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun rows hrows ↦ ?_)
    rw [abs_mul,abs_of_nonneg (x.binaryRealTail_nonneg i j hrows)]
  · simp only [h,ite_false,abs_zero,le_refl]

theorem abs_binaryShortError_le {r : ℕ} (x : Configuration r) :
    |x.binaryShortError| ≤ ∑ i ∈ Finset.range (r+2), ∑ j ∈ Finset.range (r+2), x.binaryShortMass i j abs := by
  unfold binaryShortError
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  simp only [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,binaryShortMass,id_eq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun rows hrows ↦ ?_)
  rw [abs_mul,abs_of_nonneg (x.binaryRealTail_nonneg i j hrows)]

end Configuration

/-- The actual normalized inversion reduces to positive principal
mass and the total relative lengths of the two error sums. -/
theorem binary_actual_comparison_eventually {r : ℕ} (s : CaseSequence r) {εL εS : ℕ → ℝ}
    (hcut : ∀ᶠ n in atTop, 2*(s n).tail ≤ (s n).a)
    (hP : ∀ᶠ n in atTop, 0 < (s n).binaryPrincipalMass)
    (hL : ∀ᶠ n in atTop, ∑ i ∈ Finset.range (r+2), ∑ j ∈ Finset.range (r+2),
      (if 0 < i+j then (s n).binaryLongMass i j abs else 0) ≤ εL n*(s n).binaryPrincipalMass)
    (hS : ∀ᶠ n in atTop, ∑ i ∈ Finset.range (r+2), ∑ j ∈ Finset.range (r+2),
      (s n).binaryShortMass i j abs ≤ εS n*(s n).binaryPrincipalMass)
    (hεL : Tendsto εL atTop (𝓝 0)) (hεS : Tendsto εS atTop (𝓝 0)) :
    ∀ᶠ n in atTop, (s n).sourceMultiplicity < (s n).targetMultiplicity := by
  have h := binary_difference_eventually_pos (F := fun n ↦ ((s n).sourceMultiplicity : ℝ))
    (Q := fun n ↦ ((s n).targetMultiplicity : ℝ)) hP
    (hL.mono (fun n h ↦ (s n).abs_binaryLongError_le.trans h))
    (hS.mono (fun n h ↦ (s n).abs_binaryShortError_le.trans h)) hεL hεS
    (hcut.mono (fun n h ↦ (s n).multiplicity_difference_eq_binary_masses h))
  exact h.mono (fun _ hn ↦ by exact_mod_cast hn)

end Foulkes.FixedScale
