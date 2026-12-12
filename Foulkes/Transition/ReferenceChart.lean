import Foulkes.Transition.EmptyCountPole

namespace Foulkes.FixedScale.Transition

open Finset Real Spatial
open scoped BigOperators
noncomputable section

/-- The logarithmic chart at a spatial reference saddle uses the actual
individual geometric widths. -/
def referenceChart {r : ℕ} (w z : Fin (r+2) → ℝ) : Fin (r+2) → ℝ :=
  fun i => w i+(1-exp (w i))*z i

/-- On a bounded normalized chart the actual logarithms and geometric
widths remain comparable, uniformly in every short coordinate. -/
theorem referenceChart_width_comparable {r : ℕ} (w z : Fin (r+2) → ℝ)
    (hw : ∀ i, w i < 0) (hz : ∀ i, |z i| ≤ 1/2) (i : Fin (r+2)) :
    let v := referenceChart w z
    3*w i/2 ≤ v i ∧ v i ≤ w i/2 ∧ width w i/2 ≤ width v i ∧ width v i ≤ 2*width w i := by
  dsimp only
  let v := referenceChart w z
  have hD : 0 ≤ 1-exp (w i) := sub_nonneg.mpr (exp_le_one_iff.mpr (hw i).le)
  have hD' : 1-exp (w i) ≤ -w i := by linarith only [add_one_le_exp (w i)]
  have hu := mul_le_mul_of_nonneg_left ((le_abs_self (z i)).trans (hz i)) hD
  have hl := mul_le_mul_of_nonneg_left (by linarith only [neg_abs_le (z i),hz i] : -(1:ℝ)/2 ≤ z i) hD
  have hv₀ : 3*w i/2 ≤ v i := by unfold v referenceChart; linarith only [hl,hD']
  have hv₁ : v i ≤ w i/2 := by unfold v referenceChart; linarith only [hu,hD']
  have hvn : v i < 0 := hv₁.trans_lt (div_neg_of_neg_of_pos (hw i) (by norm_num))
  have hg : 0 < 1-exp (w i) := sub_pos.mpr (exp_lt_one_iff.mpr (hw i))
  have hg' : 0 < 1-exp (v i) := sub_pos.mpr (exp_lt_one_iff.mpr hvn)
  have hq : exp (w i/2)^2 = exp (w i) := by rw [pow_two,← exp_add]; congr 1; ring
  have ha : 1-exp (w i) ≤ (2:ℝ)*(1-exp (v i)) := by
    rw [← hq]
    have hs := sub_le_sub_left (exp_le_exp.mpr hv₁) 1
    have hr : exp (w i/2) ≤ 1 := exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (hw i).le (by norm_num))
    have he : 1-exp (w i/2)^2 ≤ 2*(1-exp (w i/2)) := by nlinarith only [sq_nonneg (1-exp (w i/2))]
    linarith only [he,hs]
  have hb : 1-exp (v i) ≤ 2*(1-exp (w i)) := by
    have he : 2*w i ≤ v i := by linarith only [hv₀,hw i]
    have ht := sub_le_sub_left (exp_le_exp.mpr he) 1
    rw [show 2*w i=w i+w i by ring,exp_add] at ht
    nlinarith only [ht,sq_nonneg (1-exp (w i))]
  refine ⟨hv₀,hv₁,?_,?_⟩
  · rw [width,width,← one_div,← one_div,div_div]
    exact (div_le_div_iff₀ (mul_pos hg (by norm_num)) hg').2 (by linarith only [hb])
  · rw [width,width,← one_div,← one_div,← mul_div_assoc,mul_one]
    exact (div_le_div_iff₀ hg' hg).2 (by linarith only [ha])

/-- The separation of positive colors from the count pole holds on
the entire real reference chart, including after permutations of
near-equal spatial logs. -/
theorem referenceChart_positiveWeight_le {r d : ℕ} (w z : Fin (r+2) → ℝ)
    (hw : ∀ i, w i < 0) (hsort : Antitone w) (hz : ∀ i, |z i| ≤ 1/2)
    {ξ : ℝ} (hξ : ξ ≤ 0) (α : PositiveAlphabet r d) :
    exp ξ*positiveWeight (fun j => exp (referenceChart w z j)) α ≤ exp (w (Fin.succ 0)/2) := by
  let v := referenceChart w z
  obtain ⟨i,hi⟩ := α.property
  rw [← exp_positiveSpatialLog,← exp_add]
  apply exp_le_exp.mpr
  rw [positiveSpatialLog_apply,← sum_erase_add _ _ (mem_univ i.succ)]
  have hv' (j : Fin (r+2)) : v j ≤ w j/2 := (referenceChart_width_comparable w z hw hz j).2.1
  have hv (j : Fin (r+2)) : v j ≤ 0 := (hv' j).trans (by linarith only [hw j])
  have hrest : (∑ j ∈ univ.erase i.succ, (α.val.2.val j:ℝ)*v j) ≤ 0 :=
    sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (hv j)
  have hi' : (1:ℝ) ≤ α.val.2.val i.succ := by exact_mod_cast hi
  have hlocal := mul_le_mul_of_nonpos_right hi' (hv i.succ)
  rw [one_mul] at hlocal
  linarith only [hrest,hlocal,hv' i.succ,hsort (Fin.succ_le_succ_iff.mpr (Fin.zero_le i)),hξ]

end
end Foulkes.FixedScale.Transition
