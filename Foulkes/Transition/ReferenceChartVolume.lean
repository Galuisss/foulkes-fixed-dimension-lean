import Foulkes.Transition.ReferenceChart
import Foulkes.FixedScale.Spatial.Inflation

namespace Foulkes.FixedScale.Transition

open Finset Real Spatial
open scoped BigOperators
noncomputable section

/-- Geometric widths at all points of the closed reference chart. -/
theorem referenceChart_volume_le {r : ℕ} (b v : Fin (r+2) → ℝ) (hb : ∀ i, b i < 0)
    (hv : ‖v‖ ≤ 1/2) : volume (referenceChart b v) ≤ 2^(r+2)*volume b := by
  have hi (i : Fin (r+2)) : |v i| ≤ 1/2 := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm v i).trans hv
  have hw (i : Fin (r+2)) : referenceChart b v i < 0 :=
    (referenceChart_width_comparable b v hb hi i).2.1.trans_lt (div_neg_of_neg_of_pos (hb i) (by norm_num))
  have he := prod_le_prod₀ (s:=univ) (fun i _ => zero_lt_one.le.trans (width_ge hw i))
    (fun i _ => (referenceChart_width_comparable b v hb hi i).2.2.2)
  simpa only [volume,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin] using he

/-- Capping every row by a negative logarithm permits a common shift
for the degree shell, while preserving individual geometric scales. -/
theorem shifted_width_le_of_cap {k : ℕ} (v : Fin k → ℝ) {c : ℝ} (hc : c < 0)
    (hcap : ∀ i, v i ≤ c) (i : Fin k) :
    width (fun j => v j-c/2) i ≤ 2*width v i := by
  have h := hcap i
  have hi := h.trans_lt hc
  have hhalf : v i-c/2 ≤ v i/2 := by linarith only [h]
  have hneg : v i-c/2 < 0 := hhalf.trans_lt (div_neg_of_neg_of_pos hi (by norm_num))
  have hp : 0 < 1-exp (v i-c/2) := sub_pos.mpr (exp_lt_one_iff.mpr hneg)
  have hq : 0 < 1-exp (v i) := sub_pos.mpr (exp_lt_one_iff.mpr hi)
  have hsq : exp (v i) = exp (v i/2)^2 := by rw [pow_two,← exp_add];congr 1;ring
  change (1-exp (v i-c/2))⁻¹ ≤ 2*(1-exp (v i))⁻¹
  rw [← one_div,← one_div,mul_one_div,div_le_div_iff₀ hp hq]
  nlinarith only [hsq,sq_nonneg (1-exp (v i/2)),exp_le_exp.mpr hhalf]

theorem shifted_volume_le_of_cap {k : ℕ} (v : Fin k → ℝ) {c : ℝ} (hc : c < 0)
    (hcap : ∀ i, v i ≤ c) : volume (fun j => v j-c/2) ≤ 2^k*volume v := by
  have hneg (i : Fin k) : v i-c/2 < 0 := by linarith only [hc,hcap i]
  have h := prod_le_prod₀ (s:=univ) (fun i _ => zero_lt_one.le.trans (width_ge hneg i))
    (fun i _ => shifted_width_le_of_cap v hc hcap i)
  simpa only [volume,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin] using h

theorem referenceChart_exp_le {r : ℕ} (b v : Fin (r+2) → ℝ) (hb : ∀ i, b i < 0)
    (hv : ‖v‖ ≤ 1/2) (i : Fin (r+2)) : exp (referenceChart b v i) ≤ exp (1/2)*exp (b i) := by
  have h : v i ≤ 1/2 := (le_abs_self (v i)).trans
    ((Real.norm_eq_abs (v i)) ▸ ((norm_le_pi_norm v i).trans hv))
  rw [← exp_add,exp_le_exp]
  unfold referenceChart
  have hp := slack_pos hb i
  have hq : 1-exp (b i) ≤ 1 := sub_le_self _ (exp_pos _).le
  unfold slack at hp
  have h₁ := mul_le_mul_of_nonneg_left h hp.le
  have h₂ := mul_le_mul_of_nonneg_right hq (by norm_num : (0:ℝ) ≤ 1/2)
  linarith only [h₁,h₂]

end
end Foulkes.FixedScale.Transition
