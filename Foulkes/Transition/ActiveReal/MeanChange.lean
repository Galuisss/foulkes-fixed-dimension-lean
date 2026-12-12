import Foulkes.Transition.ActiveReal.Reference
import Foulkes.Transition.ActiveReal.Axis

namespace Foulkes.FixedScale.Transition.ActiveReal

open Finset Real Spatial

noncomputable section

variable {r d : ℕ}

theorem positive_log_le {α : Atom (r+2) d} (hα : α ∈ positiveParts r d)
    {u : ℝ} (hu : u ≤ 0) {v : Fin (r+2) → ℝ} (hv : ∀ i, v i < 0)
    (hs : Antitone v) : logAt α u v ≤ v 1 := by
  obtain ⟨j,hj⟩ := (mem_filter.mp hα).2
  have hj' : (1:Fin (r+2)) ≤ j.succ := by
    change 1 ≤ j.val+1
    omega
  have h := single_le_sum (s:=univ) (f:=fun i => -((part α i:ℝ)*v i))
    (fun i _ => neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (hv i).le))
    (mem_univ j.succ)
  have hm : (1:ℝ) ≤ part α j.succ := by exact_mod_cast hj
  have h₁ := mul_le_mul_of_nonpos_right hm (hv j.succ).le
  rw [one_mul] at h₁
  rw [sum_neg_distrib] at h
  unfold logAt
  linarith only [h,h₁,hs hj',hu]

def positiveVariance (d : ℕ) (u : ℝ) (v : Fin (r+2) → ℝ) :=
  ∑ α ∈ positiveParts r d, binaryCurvature (logAt α u v)

theorem positiveVariance_le (d : ℕ) {u : ℝ} (hu : u ≤ 0)
    {v : Fin (r+2) → ℝ} (hv : ∀ i, v i < 0) (hs : Antitone v) :
    positiveVariance d u v ≤ (width v 1)^2*volume v := by
  unfold positiveVariance
  calc
    _ ≤ ∑ α ∈ positiveParts r d, (width v 1)^2 * exp (logAt α u v) := by
      apply sum_le_sum
      intro α hα
      have hl := positive_log_le hα hu hv hs
      have hd : 0 < 1-exp (v 1) := sub_pos.mpr (exp_lt_one_iff.mpr (hv 1))
      have hq : 1-exp (v 1) ≤ 1-exp (logAt α u v) :=
        sub_le_sub_left (exp_le_exp.mpr hl) _
      unfold binaryCurvature width
      rw [div_eq_mul_inv,← inv_pow,mul_comm (exp _)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (inv_nonneg.mpr
        (hd.le.trans hq)) (inv_anti₀ hd hq) 2) (exp_pos _).le
    _ ≤ _ := by
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      exact (exp_sum_le _ _ hv).trans (mul_le_of_le_one_left
        (zero_le_one.trans (volume_ge hv)) (exp_le_one_iff.mpr hu))

theorem positiveMean_le (d : ℕ) {u : ℝ} (hu : u ≤ 0) {v : Fin (r+2) → ℝ}
    (hv : ∀ i, v i < 0) (hs : Antitone v) :
    positiveMean d u v ≤ width v 1 * volume v := by
  unfold positiveMean mean
  calc
    _ ≤ ∑ α ∈ positiveParts r d, width v 1 * exp (logAt α u v) := by
      apply sum_le_sum
      intro α hα
      have hl := positive_log_le hα hu hv hs
      have hd : 0 < 1-exp (v 1) := sub_pos.mpr (exp_lt_one_iff.mpr (hv 1))
      unfold binaryDensity width
      rw [div_eq_mul_inv,mul_comm (exp _)]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hd
        (sub_le_sub_left (exp_le_exp.mpr hl) _)) (exp_pos _).le
    _ ≤ _ := by
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans (width_ge hv 1))
      exact (exp_sum_le _ _ hv).trans (mul_le_of_le_one_left
        (zero_le_one.trans (volume_ge hv)) (exp_le_one_iff.mpr hu))

theorem positiveMean_change {u t : ℝ} {v z : Fin (r+2) → ℝ}
    (hu : u ≤ 0) (ht : t ≤ 0) (hv : ∀ i, v i < 0) (hz : ∀ i, z i < 0) :
    (positiveMean d u v-positiveMean d t z)^2 ≤
      energy (parts (r+2) d 2) u v t z * (positiveVariance d u v+positiveVariance d t z) := by
  let S := positiveParts r d
  let D (α : Atom (r+2) d) := binaryDensity (logAt α u v)-binaryDensity (logAt α t z)
  let V (α : Atom (r+2) d) := binaryCurvature (logAt α u v)+binaryCurvature (logAt α t z)
  have ha (α : Atom (r+2) d) (hα : α ∈ S) : logAt α u v < 0 :=
    logAt_neg hu hv (nonsingleton _ _ α (mem_filter.mp hα).1)
  have hb (α : Atom (r+2) d) (hα : α ∈ S) : logAt α t z < 0 :=
    logAt_neg ht hz (nonsingleton _ _ α (mem_filter.mp hα).1)
  have hV (α : Atom (r+2) d) (hα : α ∈ S) : 0 < V α :=
    add_pos (curvature_pos (ha α hα)) (curvature_pos (hb α hα))
  have hE : (∑ α ∈ S, divergence (logAt α u v) (logAt α t z)) ≤
      energy (parts (r+2) d 2) u v t z :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun α hα _ =>
      divergence_nonneg (logAt_neg hu hv (nonsingleton _ _ α hα))
        (logAt_neg ht hz (nonsingleton _ _ α hα)))
  simp only [positiveMean,mean,positiveVariance,← sum_sub_distrib,← sum_add_distrib]
  change (∑ α ∈ S, D α)^2 ≤ _*(∑ α ∈ S, V α)
  rcases S.eq_empty_or_nonempty with hS|hS
  · simp [hS]
  have h := (sq_sum_div_le_sum_sq_div S D hV).trans
    ((sum_le_sum (fun α hα => density_change (ha α hα) (hb α hα))).trans hE)
  exact (div_le_iff₀ (sum_pos hV hS)).mp h

theorem width_le_volume {k : ℕ} {v : Fin k → ℝ} (hv : ∀ i, v i < 0) (i : Fin k) :
    width v i ≤ volume v := by
  unfold volume
  rw [← mul_prod_erase _ _ (mem_univ i)]
  exact le_mul_of_one_le_right (zero_le_one.trans (width_ge hv i))
    (one_le_prod₀ fun j _ => width_ge hv j)

theorem total_mean_le_volume_log {u : ℝ} {v : Fin (r+2) → ℝ}
    (hu : u ≤ 0) (hv : ∀ i, v i < 0) :
    mean (parts (r+2) d 2) u v ≤ ((r:ℝ)+2)*volume v*log (2*volume v) +
      2^(r+3)*volume v := by
  have hV := volume_ge hv
  have hL : 0 ≤ log (2*volume v) := log_nonneg (by linarith)
  have ht := mean_upper (nonsingleton (r+2) d) hu hv
  have hsum : ∑ i, width v i*log (2*width v i) ≤ ((r:ℝ)+2)*volume v*log (2*volume v) := by
    have he (i) := width_le_volume hv i
    have hl (i) : log (2*width v i) ≤ log (2*volume v) :=
      log_le_log (by linarith only [width_ge hv i]) (by linarith only [he i])
    have h := sum_le_sum (s:=univ) (fun i _ => mul_le_mul (he i) (hl i)
      (log_nonneg (by linarith only [width_ge hv i])) (zero_le_one.trans hV))
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_ofNat,
      mul_assoc] using h
  refine ht.trans ((mul_le_mul_of_nonneg_left (add_le_add hsum le_rfl) (exp_pos _).le).trans ?_)
  rw [pow_succ]
  convert mul_le_of_le_one_left (by positivity : 0 ≤ ((r:ℝ)+2)*volume v*log (2*volume v) +
    2^(r+2)*volume v*2) (exp_le_one_iff.mpr hu) using 1 <;> ring

end
end Foulkes.FixedScale.Transition.ActiveReal
