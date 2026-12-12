import Foulkes.FixedScale.BinarySaddleSelection
import Foulkes.FixedScale.BinaryPrincipalPoints
import Foulkes.FixedScale.BinaryPairedOuterArc

open scoped BigOperators
open MeasureTheory

namespace Foulkes.FixedScale

noncomputable def binaryContourUnit (u β M : ℝ) : ℝ :=
  if β = 0 then u/(M*Real.sqrt M)^3 else Real.exp (-(u*β))*β/(M*Real.sqrt M)

theorem binaryContourUnit_pos {u β M : ℝ} (hu : 0 < u) (hβ : 0 ≤ β) (hM : 0 < M) :
    0 < binaryContourUnit u β M := by
  unfold binaryContourUnit
  split_ifs with h
  · positivity
  · exact div_pos (mul_pos (Real.exp_pos _) (lt_of_le_of_ne hβ (Ne.symm h))) (by positivity)

/-- The translated binary frequency costs at most a linear factor
in the cross degree on the Gaussian integral scale. -/
theorem binaryContourUnit_upper (c : ℝ) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {p : ℕ} {u u₀ β v M : ℝ}, 1/2 ≤ u₀ → 0 < M → 0 ≤ β → β*(p : ℝ) ≤ 1 →
        |u-u₀| ≤ (p : ℝ)/2 → c*(M*Real.sqrt M) ≤ v →
        (if β = 0 then |u|/v^3 else Real.exp (-(u*β))*β/v) ≤
          C*(1+(p : ℝ))*binaryContourUnit u₀ β M := by
  let C := max (1/c^3) (Real.exp (1/2)/c)
  have hC : 0 < C := (by positivity : 0 < 1/c^3).trans_le (le_max_left _ _)
  refine ⟨C,hC,?_⟩
  intro p u u₀ β v M hu₀ hM hβ hp hu hv
  let S := M*Real.sqrt M
  have hSp : 0 < S := by unfold S; positivity
  have hcv := mul_pos hc hSp
  have hvp := hcv.trans_le hv
  have hu₀' : 0 < u₀ := by linarith only [hu₀]
  have huv : |u| ≤ (1+(p : ℝ))*u₀ := by
    have hu₁ := abs_add_le u₀ (u-u₀)
    rw [show u₀+(u-u₀)=u by ring,abs_of_pos hu₀'] at hu₁
    have h := mul_le_mul_of_nonneg_left hu₀ (Nat.cast_nonneg p (α := ℝ))
    nlinarith only [hu₁,hu,h]
  by_cases h : β = 0
  · rw [binaryContourUnit,ite_eq_left h,ite_eq_left h]
    calc
      _ ≤ (1+(p : ℝ))*u₀/v^3 := div_le_div_of_nonneg_right huv (by positivity)
      _ ≤ (1+(p : ℝ))*u₀/(c*S)^3 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ hcv.le hv _)
      _ = (1/c^3)*(1+(p : ℝ))*(u₀/S^3) := by field_simp [hc.ne',hSp.ne']
      _ ≤ _ := by gcongr; exact le_max_left _ _
  · rw [binaryContourUnit,ite_eq_right h,ite_eq_right h]
    have hE : Real.exp (-(u*β)) ≤ Real.exp (1/2)*Real.exp (-(u₀*β)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith only [mul_le_mul_of_nonneg_right (abs_le.mp hu).1 hβ,hp]
    calc
      _ ≤ (Real.exp (1/2)*Real.exp (-(u₀*β)))*β/v := by gcongr
      _ ≤ Real.exp (1/2)*Real.exp (-(u₀*β))*β/(c*S) := by gcongr
      _ = (Real.exp (1/2)/c)*(Real.exp (-(u₀*β))*β/S) := by field_simp [hc.ne',hSp.ne']
      _ ≤ C*(Real.exp (-(u₀*β))*β/S) := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      _ ≤ _ := by
        have hp' : (1 : ℝ) ≤ 1+(p : ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg _)
        exact mul_le_mul_of_nonneg_right (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hp' hC.le)
          (by positivity)

theorem binaryContourUnit_lower (C : ℝ) (hC : 0 < C) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {u β v M : ℝ}, 0 < u → 0 < M → 0 ≤ β → 0 < v → v ≤ C*(M*Real.sqrt M) →
        c*binaryContourUnit u β M ≤ (if β = 0 then u/v^3 else Real.exp (-(u*β))*β/v) := by
  let c := min (1/C^3) (1/C)
  refine ⟨c,lt_min (by positivity) (by positivity),?_⟩
  intro u β v M hu hM hβ hv h
  let S := M*Real.sqrt M
  have hS : 0 < S := by unfold S; positivity
  by_cases he : β = 0
  · rw [binaryContourUnit,ite_eq_left he,ite_eq_left he]
    calc
      _ ≤ (1/C^3)*(u/S^3) := mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
      _ = u/(C*S)^3 := by field_simp [hC.ne',hS.ne']
      _ ≤ _ := by gcongr
  · rw [binaryContourUnit,ite_eq_right he,ite_eq_right he]
    calc
      _ ≤ (1/C)*(Real.exp (-(u*β))*β/S) := mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = Real.exp (-(u*β))*β/(C*S) := by field_simp [hC.ne',hS.ne']
      _ ≤ _ := by gcongr

/-- A common power bound survives the real Weyl prefactor at either
tilt. -/
theorem binaryContourUnit_polynomial_lower {u β M a c : ℝ} (ha : 1 ≤ a) (hM : 4 ≤ M) (hMa : M ≤ a)
    (hu : 1/2 ≤ u) (hc : 0 < c) (hreg : β = 0 ∨ c/(M*Real.sqrt M) ≤ β) :
    (min (1/2) c)/a^6*Real.exp (-(u*β)) ≤ binaryContourUnit u β M := by
  let S := M*Real.sqrt M
  have hMp : 0 < M := by linarith only [hM]
  have hS : 0 < S := by unfold S; positivity
  have hS' : S ≤ a^2 := by
    have hsq : Real.sqrt M ≤ M := (Real.sqrt_le_left hMp.le).2 (by
      have hprod := mul_nonneg hMp.le (show 0 ≤ M-1 by linarith only [hM])
      nlinarith only [hprod])
    unfold S
    exact (mul_le_mul_of_nonneg_left hsq hMp.le).trans (by rw [pow_two]; gcongr)
  by_cases hβ : β = 0
  · rw [binaryContourUnit,ite_eq_left hβ,hβ,mul_zero,neg_zero,Real.exp_zero,mul_one]
    calc
      _ ≤ (1/2 : ℝ)/a^6 := div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)
      _ ≤ u/a^6 := div_le_div_of_nonneg_right hu (by positivity)
      _ ≤ _ := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        rw [show a^6 = (a^2)^3 by ring]
        exact pow_le_pow_left₀ hS.le hS' _
  · rw [binaryContourUnit,ite_eq_right hβ]
    have hb := hreg.resolve_left hβ
    calc
      _ ≤ c/a^6*Real.exp (-(u*β)) := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)) (by positivity)
      _ ≤ c/S^2*Real.exp (-(u*β)) := by
        gcongr
        calc
          _ ≤ (a^2)^2 := pow_le_pow_left₀ hS.le hS' _
          _ = a^4 := by ring
          _ ≤ a^6 := pow_le_pow_right₀ ha (by decide)
      _ = Real.exp (-(u*β))*(c/S)/S := by field_simp [hS.ne']
      _ ≤ _ := by gcongr

end Foulkes.FixedScale
