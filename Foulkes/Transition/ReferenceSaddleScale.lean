import Foulkes.Transition.ReferenceSaddle
import Foulkes.FixedScale.Scales

namespace Foulkes.FixedScale.Transition

open Finset Real Spatial
open scoped BigOperators
noncomputable section

/-- Coordinate load comparisons identify the volume of a real spatial
reference saddle with the configuration's implicit scale. -/
theorem volume_compare_configurationScale {r : ℕ} (x : Configuration r)
    (v : Fin (r+2) → ℝ) (hv : ∀ i, v i < 0) {C : ℝ} (hC : 0 < C)
    (hlo : ∀ i, (x.rows i.succ:ℝ) ≤ 2*(width v i-1)*volume v)
    (hhi : ∀ i, (width v i-1)*volume v ≤ C*(x.rows i.succ:ℝ)) :
    x.scale/2 ≤ volume v ∧ volume v ≤ max C ((2:ℝ)^(r+2))*x.scale := by
  let R := x.scale
  let W := volume v
  have hW : 0 < W := zero_lt_one.trans_le (volume_ge hv)
  have hR : 0 < R := x.scale_pos
  have hEq : R = ∏ i : Fin (r+2), max 1 ((x.rows i.succ:ℝ)/R) := x.scale_eq
  constructor
  · by_contra! h
    change W < R/2 at h
    have he (i : Fin (r+2)) : (x.rows i.succ:ℝ)/R ≤ width v i-1 := by
      apply (div_le_iff₀ hR).mpr
      have hh := mul_le_mul_of_nonneg_left (show 2*W ≤ R by linarith only [h])
        (sub_nonneg.mpr (width_ge hv i))
      calc
        _ ≤ 2*(width v i-1)*W := hlo i
        _ ≤ _ := by linarith only [hh]
    have hProd : R ≤ W := by
      rw [hEq]
      refine prod_le_prod₀ (fun _ _ => zero_le_one.trans (le_max_left _ _)) (fun i _ => ?_)
      exact max_le (width_ge hv i) ((he i).trans (sub_le_self _ zero_le_one))
    linarith only [h,hProd,hR]
  · by_contra! h
    change max C ((2:ℝ)^(r+2))*R < W at h
    have he (i : Fin (r+2)) : width v i-1 ≤ (x.rows i.succ:ℝ)/R := by
      apply (le_div_iff₀ hR).mpr
      have hh := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_right (le_max_left C ((2:ℝ)^(r+2))) hR.le).trans h.le)
        (sub_nonneg.mpr (width_ge hv i))
      apply (mul_le_mul_iff_of_pos_left hC).mp
      nlinarith only [hh,hhi i]
    have hProd : W ≤ ((2:ℝ)^(r+2))*R := by
      calc
        W ≤ ∏ i : Fin (r+2), 2*max 1 ((x.rows i.succ:ℝ)/R) := by
          apply prod_le_prod₀ (fun i _ => zero_le_one.trans (width_ge hv i))
          intro i _
          linarith only [he i,le_max_left (1:ℝ) ((x.rows i.succ:ℝ)/R),
            le_max_right (1:ℝ) ((x.rows i.succ:ℝ)/R)]
        _ = _ := by rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,← hEq]
    exact h.not_ge (hProd.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hR.le))

/-- The nonempty reference saddle has the expected width and volume
scales, including when its long-axis width is only o(a). -/
theorem nonemptyReference_width_volume {r : ℕ} (x : Configuration r)
    (v : Fin (r+2) → ℝ) (hv : ∀ i, v i < 0) (hfit : Fits v x.a) (hhead : -1 ≤ v 0)
    (hload : ∀ i, load (parts (r+2) x.a 1) 0 v i = (x.rows i.succ:ℝ)) :
    let C := Saddle.lowerConstant r 0
    (∀ i, (x.rows i.succ:ℝ) ≤ 2*(width v i-1)*volume v ∧
      (width v i-1)*volume v ≤ C*(x.rows i.succ:ℝ)) ∧
    x.scale/2 ≤ volume v ∧ volume v ≤ max C ((2:ℝ)^(r+2))*x.scale := by
  dsimp only
  have hL (i : Fin (r+2)) : (x.rows i.succ:ℝ) ≤ 2*(width v i-1)*volume v := by
    rw [← hload i]
    exact load_width _ le_rfl hv i
  have hU (i : Fin (r+2)) :
      (width v i-1)*volume v ≤ Saddle.lowerConstant r 0*(x.rows i.succ:ℝ) := by
    have hP := load_lower hv hfit le_rfl i
    rw [zero_add] at hP
    have he : exp (-2-((r:ℝ)+3)) ≤ exp (2*v 0-((r:ℝ)+3)) :=
      exp_le_exp.mpr (by linarith only [hhead])
    have hQ : exp (-2-((r:ℝ)+3))*((width v i-1)*volume v) ≤
        2^(r+3)*(x.rows i.succ:ℝ) := by
      rw [← hload i,← mul_assoc]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he
        (sub_nonneg.mpr (width_ge hv i))) (zero_le_one.trans (volume_ge hv))).trans
        (hP.trans (mul_le_mul_of_nonneg_left (load_parts_two_le_one hv 0 le_rfl i) (by positivity)))
    rw [Saddle.lowerConstant,neg_zero,zero_sub,div_mul_eq_mul_div,le_div_iff₀ (exp_pos _),mul_comm]
    exact hQ
  refine ⟨fun i => ⟨hL i,hU i⟩,volume_compare_configurationScale x v hv ?_ hL hU⟩
  unfold Saddle.lowerConstant
  positivity

end
end Foulkes.FixedScale.Transition
