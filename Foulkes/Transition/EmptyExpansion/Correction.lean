import Foulkes.Transition.EmptyExpansion.LocalWindow
import Foulkes.Transition.EmptyExpansion.Normalization
import Foulkes.Transition.EmptySign.Compare

namespace Foulkes.FixedScale.Transition.EmptyExpansion
open Filter Topology Finset Real CountCurve
noncomputable section
variable {r k : ℕ}

open Spatial EmptySign EmptyCenter EmptyMoments EmptyTaylor EmptyCurve
open LargeBox (Phases)

def momentCost (k : ℕ) (M D F : ℝ) :=
  k*(k.factorial:ℝ)*(M*D+exp 1*F)

theorem LocalCountWindow.correction_le {x : Sample r} {q : Configuration r} {t : ℝ}
    {p : Fin (r+2) → ℂ} {s ξ : ℂ} {V : Phases r} {ε Ω D F M : ℝ} (k : ℕ)
    (h : LocalCountWindow q x t p s ξ V ε Ω D F M) (hε : 0 < ε) (hΩ : 0 ≤ Ω)
    (hD : 0 ≤ D) (hF : 0 ≤ F) (hM : 0 ≤ M) (hl : 1 ≤ log q.a) :
    ‖correction q t s ξ (move p (x.phi false V)) k‖ ≤
      momentCost k M D F * log q.a * (q.a:ℝ)^(-(2*ε))*Ω := by
  have ha : (1:ℝ) ≤ q.a := by exact_mod_cast ((by decide : 1 ≤ 2).trans q.a_ge_two)
  let T := (q.a:ℝ)^(1/2+2*ε)
  let R := (q.a:ℝ)^(1/2+4*ε)
  have hR : 0 < R := rpow_pos_of_pos q.a_pos _
  have hT : 0 ≤ T := rpow_nonneg q.a_pos.le _
  have hh : T ≤ R := rpow_le_rpow_of_exponent_le ha (by linarith)
  have he : T/R = (q.a:ℝ)^(-(2*ε)) := by
    unfold T R;rw [← rpow_sub q.a_pos];congr 1;ring
  have hμ := h.axis_shift
  have h₁ := norm_higher_le (k:=k) hR hT hh (mul_nonneg hM hΩ) hD
    (fun n => norm_countCoeff_le hR hμ.insertion_analytic
      (fun u hu => hμ.insertion_bound u (Metric.sphere_subset_closedBall hu)) n)
    (fun n _ _ => h.color_moment n)
  have h₂ := norm_higher_le (k:=k) hR hT hh (exp_pos 1).le
    (mul_nonneg (mul_nonneg hF q.log_a_pos.le) hΩ)
    (fun n => norm_countCoeff_le hR hμ.multiplier_analytic
      (fun u hu => hμ.multiplier_bound u (Metric.sphere_subset_closedBall hu)) n)
    (fun n _ _ => h.shell_moment n)
  rw [he] at h₁ h₂
  refine (norm_sub_le _ _).trans ((add_le_add h₁ h₂).trans ?_)
  have hk := mul_le_mul_of_nonneg_left hl (show
      0 ≤ (k:ℝ)*(k.factorial:ℝ)*M*D*(q.a:ℝ)^(-(2*ε))*Ω by positivity)
  unfold momentCost;linarith only [hk]

theorem change_le {x : Sample r} {q : Configuration r} {t : ℝ} {p : Fin (r+2) → ℂ}
    {s ξ : ℂ} {V : Phases r} {ε Ω D F M L : ℝ} (k : ℕ)
    (h : LocalCountWindow q x t p s ξ V ε Ω D F M) (hε : 0 < ε) (hΩ : 0 ≤ Ω)
    (hD : 0 ≤ D) (hF : 0 ≤ F) (hM : 0 ≤ M) (hl : 1 ≤ log q.a)
    (hΔ : ‖complexInsertion q.a q.b (move p (x.phi false V)) s ξ -
       complexInsertion q.a q.b p s ξ‖ ≤ L*(q.a:ℝ)^(-3/8:ℝ)*Ω) :
    ‖change x q t s ξ p V k‖ ≤
      (momentCost k M D F * log q.a*(q.a:ℝ)^(-(2*ε)) + L*(q.a:ℝ)^(-3/8:ℝ))*Ω := by
  rw [change,inserted,add_comm,add_sub_assoc,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (h.correction_le k hε hΩ hD hF hM hl) hΔ)

theorem rate_small {a : ℕ → ℝ} (ha : Tendsto a atTop atTop)
    {ε L : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1/16) (hL : 0 < L) (B D : ℝ) :
    ∀ᶠ t in atTop, B*log (a t)*a t^(-(2*ε))+D*a t^(-3/8:ℝ) ≤ a t^(-ε)*L := by
  have hl := (ShiftSparse.log_div_power_zero ha hε).const_mul B
  have hg := ((tendsto_rpow_neg_atTop (show 0 < 3/8-ε by linarith)).comp ha).const_mul D
  rw [mul_zero] at hg hl
  have he := hl.add hg
  rw [add_zero] at he
  filter_upwards [ha.eventually_gt_atTop 0,he.eventually (ge_mem_nhds hL)] with t ht he
  have hh := mul_le_mul_of_nonneg_left he (rpow_nonneg ht.le (-ε))
  refine le_trans (le_of_eq ?_) hh
  simp only [Function.comp_apply,mul_add]
  rw [div_eq_mul_inv (log _),← rpow_neg ht.le,mul_left_comm _ B,mul_left_comm _ D,mul_left_comm _ (log _),
    ← rpow_add ht,← rpow_add ht]
  congr 1 <;> ring_nf

end
end Foulkes.FixedScale.Transition.EmptyExpansion
