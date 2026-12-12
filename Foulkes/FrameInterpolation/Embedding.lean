module

public import Foulkes.FrameInterpolation.Directional

@[expose] public noncomputable section

open scoped BigOperators
open Finset MvPolynomial

namespace Foulkes.FrameInterpolation

variable {ι τ : Type*}
variable [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ]
variable {K : Type*} [Field K]
variable {p j : ℕ} [CharP K p]
variable {A : ι → τ → K} {m : ι → ℕ}

/-- The columns whose capacities have yet to be reached after fewer than `j` choices
span the whole space of directions. -/
def ColumnsSpanAfter (A : ι → τ → K) (m : ι → ℕ) (j : ℕ) : Prop :=
  ∀ (used : ι → ℕ), (∑ i, used i) < j →
    Submodule.span K (A '' {i | used i < m i}) = ⊤

omit [Fintype τ] [DecidableEq τ] in
private theorem columnsSpanAfter_sub_single {i : ι} (hi : 0 < m i)
    (h : ColumnsSpanAfter A m (j + 1)) :
    ColumnsSpanAfter A (m - Pi.single i 1) j := by
  intro used hused
  let used' : ι → ℕ := used + Pi.single i 1
  have hadd : (∑ k, used' k) = (∑ k, used k) + 1 := by
    simp [used', Pi.add_apply, Finset.sum_add_distrib, Pi.single_apply]
  have hset : {k | used k < (m k - (Pi.single (M := fun _ : ι => ℕ) i 1) k)} = {k | used' k < m k} := by
    ext k
    by_cases hk : k = i
    · subst k
      simp only [Set.mem_ofPred_eq, used', Pi.add_apply, Pi.single_eq_same]
      omega
    · simp [used', Pi.add_apply, Pi.single_eq_of_ne hk]
  simp only [Pi.sub_apply]
  rw [hset]
  exact h used' (by rw [hadd]; omega)

private theorem boxCoefficients_derivative_eq_zero
    {i : ι} (hi : 0 < m i) {P : MvPolynomial ι K}
    (hP : boxCoefficients m (j + 1) P = 0) :
    boxCoefficients (m - Pi.single i 1) j (pderiv i P) = 0 := by
  funext α
  let d := boxExponent α + Finsupp.single i 1
  have hle (k : ι) : d k ≤ m k := by
    have he := Nat.le_of_lt_succ (α.val k).is_lt
    by_cases hk : k = i
    · subst k
      simp only [Pi.sub_apply, Pi.single_eq_same] at he
      simp only [d, Finsupp.add_apply, Finsupp.single_eq_same, boxExponent_apply]
      omega
    · simpa [d, hk, Pi.sub_apply, Pi.single_eq_of_ne hk, Finsupp.single_eq_of_ne hk] using he
  have hdeg : (∑ k, d k) = j + 1 := by
    simp [d, Finsupp.add_apply, sum_add_distrib, Finsupp.single_apply, α.property]
  let β : BoxDegree m (j + 1) := ⟨fun k => ⟨d k, Nat.lt_succ_of_le (hle k)⟩, hdeg⟩
  have hindex : boxExponent β = d := by ext k; rfl
  have hβ : P.coeff d = 0 := hindex ▸ congrFun hP β
  change (pderiv i P).coeff (boxExponent α) = 0
  rw [coeff_pderiv]
  exact mul_eq_zero_of_left hβ _

/-- Substituting linear forms preserves every nonzero homogeneous polynomial of degree
below the characteristic in the truncation box when the remaining columns span at each step. -/
theorem eq_zero_of_boxCoefficients_columnSubstitution (hj : j < p)
    (hspan : ColumnsSpanAfter A m j) {G : MvPolynomial τ K} (hG : G.IsHomogeneous j)
    (hzero : boxCoefficients m j (columnSubstitution A G) = 0) :
    G = 0 := by
  induction j generalizing m G with
  | zero =>
    have hGC : G = C (G.coeff 0) :=
      totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hG.totalDegree_le)
    let α : BoxDegree m 0 := ⟨fun i => 0, by simp⟩
    have hindex : boxExponent α = 0 := by ext i; rfl
    have h := congrFun hzero α
    change (columnSubstitution A G).coeff (boxExponent α) = 0 at h
    rw [hindex, hGC, columnSubstitution, aeval_C] at h
    have hc : G.coeff 0 = 0 := by simpa using h
    rw [hGC, hc, map_zero]
  | succ j ih =>
    have hcol (i : ι) (hi : 0 < m i) : directionalAt G (A i) = 0 := by
      change directionalDerivative (A i) G = 0
      refine ih (by omega) (columnsSpanAfter_sub_single hi hspan)
        (by simpa using directionalDerivative_isHomogeneous (A i) hG) ?_
      rw [← pderiv_columnSubstitution]
      exact boxCoefficients_derivative_eq_zero hi hzero
    have hactive : Submodule.span K (A '' {i | 0 < m i}) = ⊤ := by
      simpa using hspan 0 (by simp)
    have hker : Submodule.span K (A '' {i | 0 < m i}) ≤ (directionalAt G).ker := by
      apply Submodule.span_le.2
      rintro _ ⟨i, hi, rfl⟩
      exact LinearMap.mem_ker.2 (hcol i hi)
    rw [hactive] at hker
    have hpartials (k : τ) : pderiv k G = 0 := by
      rw [← directionalDerivative_single]
      exact LinearMap.mem_ker.1 (hker (Submodule.mem_top (x := Pi.single k 1)))
    have hEuler := hG.sum_X_mul_pderiv
    simp only [hpartials, mul_zero, sum_const_zero, ← Nat.cast_smul_eq_nsmul K] at hEuler
    have hcast : ((j + 1 : ℕ) : K) ≠ 0 := fun h =>
      Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _) hj ((CharP.cast_eq_zero_iff K p _).1 h)
    exact (smul_eq_zero.1 hEuler.symm).resolve_left hcast

omit [DecidableEq ι] [Fintype τ] [DecidableEq τ] in
theorem columnSubstitution_isHomogeneous {G : MvPolynomial τ K} (hG : G.IsHomogeneous j) :
    (columnSubstitution A G).IsHomogeneous j := by
  rw [← one_mul j]
  apply hG.aeval
  intro k
  apply IsHomogeneous.sum
  intro i _
  exact (isHomogeneous_X K i).C_mul _

/-- The truncated linear substitution is injective on degree-`j` forms. -/
theorem boxCoefficients_columnSubstitution_injective (hj : j < p)
    (hspan : ColumnsSpanAfter A m j) :
    Function.Injective (fun G : homogeneousSubmodule τ K j =>
      boxCoefficients m j (columnSubstitution A G.val)) := by
  intro G H heq
  have h : G.val - H.val = 0 := by
    apply eq_zero_of_boxCoefficients_columnSubstitution hj hspan (IsHomogeneous.sub G.property H.property)
    funext α
    have h := congrFun heq α
    change (columnSubstitution A G.val).coeff _ = (columnSubstitution A H.val).coeff _ at h
    simpa [boxCoefficients] using sub_eq_zero.2 h
  exact Subtype.ext (sub_eq_zero.1 h)

end Foulkes.FrameInterpolation
