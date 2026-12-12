import Foulkes.FixedScale.Spatial.Taylor
import Foulkes.Transition.Box.CountAxis

namespace Foulkes.FixedScale.Spatial.Saddle

open Finset Real Filter Topology Transition.Box
noncomputable section

variable {r d : ℕ} {w : Fin (r+2) → ℝ} {u M : ℝ} (z : Saddle d w u)

theorem headVariance_lower (hw : 2^(r+3) < w 0) (hm : -M ≤ u) (hu : u < 0)
    (hlarge : 4 ≤ width z.v 0 * (-u)) (hroom : 2*M*width z.v 0 ≤ (d:ℝ)) :
    axisVarianceRate 2 M*(width z.v 0/(-u)) ≤ z.variance := by
  let A := width z.v 0
  let m := ⌊A*(-u)⌋₊
  have hA : 0 < A := z.width_pos 0
  have hAm : (m:ℝ) ≤ A*(-u) := Nat.floor_le (by positivity)
  have hmA : A*(-u) < (m:ℝ)+1 := Nat.lt_floor_add_one _
  have hmlo : A*(-u)/2 ≤ (m:ℝ) := by linarith only [hmA,hlarge]
  have hm₂ : 2 ≤ m := by
    exact_mod_cast (show (2:ℝ) ≤ m by linarith only [hmlo,hlarge])
  have hdeg : 2*m ≤ d := by
    have hh := hAm.trans (mul_le_mul_of_nonneg_left (show -u ≤ M by linarith only [hm]) hA.le)
    exact_mod_cast (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 2)).trans
      (hroom.trans_eq' (by unfold A; ring))
  have ha : -(2/A) ≤ z.v 0 := by
    apply (neg_le).mp
    rw [le_div_iff₀ hA]
    have he := width_upper z.neg 0
    change (-z.v 0)*(A-1) ≤ 1 at he
    linarith only [he,z.large_head hw]
  have hs (j : ℕ) (hj : j ∈ Ico m (2*m)) :
      axisAtom (r:=r) 0 j (((mem_Ico.mp hj).2.le).trans hdeg) ∈ parts (r+2) d 2 :=
    axisAtom_nonSingleton _ _ (hm₂.trans (mem_Ico.mp hj).1)
  have hb := countVariance_axis_lower (v:=pad z.v) hA (neg_pos.mpr hu)
    (show -u ≤ M by linarith only [hm]) (show (0:ℝ) ≤ 2 by norm_num)
    rfl 0 ha (z.neg 0).le m hmlo hAm hdeg hs
  simpa only [neg_neg,z.variance_eq] using hb

theorem headWidth_div_tendsto {D : ℕ → ℕ} {W : ℕ → Fin (r+2) → ℝ} {u : ℕ → ℝ}
    (z : ∀ n, Saddle (D n) (W n) (u n)) (hd : Tendsto D atTop atTop)
    (h : Tendsto (fun n => width (z n).v 0 * log (D n:ℝ) / (D n:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n => width (z n).v 0 / (D n:ℝ)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · exact Eventually.of_forall fun n => div_nonneg ((z n).width_pos 0).le (Nat.cast_nonneg _)
  · have ht := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp hd
    filter_upwards [ht.eventually_ge_atTop (exp 1)] with n hn
    change exp 1 ≤ (D n:ℝ) at hn
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right ((z n).width_pos 0).le
      (by simpa only [log_exp] using log_le_log (exp_pos 1) hn)) (Nat.cast_nonneg _)

theorem eventually_headRoom {D : ℕ → ℕ} {W : ℕ → Fin (r+2) → ℝ} {u : ℕ → ℝ}
    (z : ∀ n, Saddle (D n) (W n) (u n)) (hd : Tendsto D atTop atTop)
    (h : Tendsto (fun n => width (z n).v 0 / (D n:ℝ)) atTop (𝓝 0)) (C : ℝ) :
    ∀ᶠ n in atTop, C*width (z n).v 0 ≤ (D n:ℝ) := by
  have hh := h.const_mul C
  rw [mul_zero] at hh
  filter_upwards [hd.eventually_ge_atTop 1,hh.eventually (gt_mem_nhds zero_lt_one)] with n hn hC
  have hd' : (0:ℝ) < D n := Nat.cast_pos.mpr (Nat.zero_lt_one.trans_le hn)
  exact ((div_le_iff₀ hd').mp (by simpa only [mul_div_assoc] using hC.le)).trans_eq (one_mul _)

theorem countPole_mul_sqrt_variance_tendsto {D : ℕ → ℕ} {W : ℕ → Fin (r+2) → ℝ}
    {u : ℕ → ℝ} (z : ∀ n, Saddle (D n) (W n) (u n)) {M : ℝ} (hM : 0 < M)
    (hw : Tendsto (fun n => W n 0) atTop atTop)
    (hu : ∀ᶠ n in atTop, -M ≤ u n ∧ u n < 0)
    (hA : Tendsto (fun n => width (z n).v 0*(-u n)) atTop atTop)
    (hroom : ∀ᶠ n in atTop, 2*M*width (z n).v 0 ≤ (D n:ℝ)) :
    Tendsto (fun n => countPole (u n)*√(z n).variance) atTop atTop := by
  have hh := variance_pole_tendsto hM (axisVarianceRate_pos (C:=2) (ξ₀:=M) (by norm_num)) hA
    (V:=fun n => (z n).variance) (by
      filter_upwards [hw.eventually_gt_atTop (2^(r+3)),hu,hA.eventually_ge_atTop 4,hroom]
        with n hn hun hAn hr
      exact ⟨(z n).width_pos 0,neg_pos.mpr hun.2,by linarith only [hun.1],
        (z n).headVariance_lower hn hun.1 hun.2 hAn hr⟩)
  refine (tendsto_sqrt_atTop.comp hh).congr' ?_
  filter_upwards [hu] with n hn
  change √((z n).variance*(countPole (-(-u n)))^2) = _
  rw [neg_neg,sqrt_mul (z n).variance_pos.le,sqrt_sq (countPole_pos hn.2).le,mul_comm]

end
end Foulkes.FixedScale.Spatial.Saddle
