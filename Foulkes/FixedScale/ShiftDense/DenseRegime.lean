import Foulkes.FixedScale.ShiftDense.LowRoute

namespace Foulkes.FixedScale.ShiftDense
open Finset Filter Topology Real Foulkes.Finite Parts Spatial ShiftSparse
noncomputable section
variable {r : ℕ}

structure DenseRegime (s : CaseSequence r) (κ C : ℝ) : Prop where
  large : Tendsto (fun n => (s n).a) atTop atTop
  normal : ∀ n, (s n).Normal
  small : Tendsto (fun n => (s n).m/((s n).a:ℝ)^2) atTop (𝓝 0)
  pos : 0 < κ
  bound : 0 < C
  lo : ∀ᶠ n in atTop, κ*(s n).a ≤ (s n).scale
  hi : ∀ᶠ n in atTop, (s n).scale ≤ C*(s n).a
  gain : Tendsto (fun n => (s n).hScale/log (s n).a) atTop atTop

namespace DenseRegime
variable {s : CaseSequence r} {κ C : ℝ} (h : DenseRegime s κ C)
include h

theorem comp {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) : DenseRegime (s ∘ φ) κ C :=
  ⟨h.large.comp hφ,fun _ => h.normal _,h.small.comp hφ,h.pos,h.bound,
    hφ.eventually h.lo,hφ.eventually h.hi,h.gain.comp hφ⟩

theorem a_large : Tendsto (fun n => ((s n).a:ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp h.large

theorem m_large : Tendsto (fun n => (s n).m) atTop atTop :=
  tendsto_atTop_mono (fun n => (h.normal n).1.le) h.a_large

theorem legal : ∀ᶠ n in atTop, (s n).Legal := Configuration.legal_eventually h.small

theorem log_large : Tendsto (fun n => log (s n).a) atTop atTop :=
  tendsto_log_atTop.comp h.a_large

theorem A_lower (n : ℕ) :
    ((s n).a:ℝ)^(headExponent r) ≤ (s n).aScale := by
  let x := s n
  have ht : Antitone (fun i : Fin (r+2) => (x.rows i.succ:ℝ)) :=
    fun _ _ hij => Nat.cast_le.mpr (x.sorted (Fin.succ_le_succ_iff.mpr hij))
  have ha : 1 ≤ (x.a:ℝ) := by exact_mod_cast (show 1 ≤ x.a from le_trans (by decide) x.a_ge_two)
  have hm : 1 ≤ x.m := ha.trans (h.normal n).1.le
  have hw : x.m ≤ x.aScale^(r+3) := (configuration_scale x).head_ratio_power ht hm
  rw [← pow_le_pow_iff_left₀ (rpow_nonneg (s n).a_pos.le _) (A_pos (h.normal n)).le
    (by omega : r+3 ≠ 0),← rpow_natCast (_ ^ headExponent r) (r+3),← rpow_mul (s n).a_pos.le]
  refine le_trans ?_ ((h.normal n).1.le.trans hw)
  conv_rhs => rw [← rpow_one ((s n).a:ℝ)]
  apply rpow_le_rpow_of_exponent_le ha
  unfold headExponent
  push_cast
  rw [inv_mul_le_iff₀ (by positivity)]
  linarith [Nat.cast_nonneg (α:=ℝ) r]

theorem A_large : Tendsto (fun n => (s n).aScale) atTop atTop :=
  tendsto_atTop_mono h.A_lower ((tendsto_rpow_atTop (headExponent_pos r)).comp h.a_large)

theorem log_over_A : Tendsto (fun n => log (s n).a/(s n).aScale) atTop (𝓝 0) :=
  squeeze_zero (fun n => div_nonneg (s n).log_a_pos.le (A_pos (h.normal n)).le)
    (fun n => div_le_div_of_nonneg_left (s n).log_a_pos.le (rpow_pos_of_pos (s n).a_pos _)
      (h.A_lower n)) (log_div_power_zero h.a_large (headExponent_pos r))

theorem log_cube_over_A :
    Tendsto (fun n => (log (s n).a)^3/(s n).aScale) atTop (𝓝 0) := by
  refine squeeze_zero (fun n => div_nonneg (pow_nonneg (s n).log_a_pos.le _)
    (A_pos (h.normal n)).le) (fun n => div_le_div_of_nonneg_left
      (pow_nonneg (s n).log_a_pos.le _) (rpow_pos_of_pos (s n).a_pos _) (h.A_lower n)) ?_
  simpa only [rpow_natCast] using log_power_div_power_zero (p:=((3:ℕ):ℝ))
    h.a_large (headExponent_pos r)

theorem A_log : Tendsto (fun n => (s n).aScale*log (s n).a/(s n).a) atTop (𝓝 0) := by
  apply h.gain.inv_tendsto_atTop.congr
  intro n
  change ((s n).hScale / log (s n).a)⁻¹ = _
  rw [Configuration.hScale]
  simp only [div_eq_mul_inv,mul_inv,inv_inv];ring

theorem m_over_a : Tendsto (fun n => (s n).m/(s n).a) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ (h.A_large.const_mul_atTop h.pos)
  filter_upwards [h.lo] with n ht
  rw [le_div_iff₀ (s n).a_pos]
  have hu := mul_le_mul_of_nonneg_right ht (A_pos (h.normal n)).le
  rw [Configuration.aScale,mul_div_cancel₀ _ (s n).scale_pos.ne'] at hu
  simpa only [Configuration.aScale,mul_assoc,mul_left_comm,mul_comm] using hu

theorem room : ∀ᶠ n in atTop, Room (s n) := by
  have hb := h.small.const_mul 2
  rw [mul_zero] at hb
  have ht := h.log_over_A.const_mul (2*(r+3:ℝ))
  rw [mul_zero] at ht
  filter_upwards [h.m_over_a.eventually_ge_atTop (4*(r+2:ℝ)),h.a_large.eventually_ge_atTop
      (2*buffer r),h.m_large.eventually_gt_atTop (2*2^(r+3)),
      hb.eventually (gt_mem_nhds (endpoint_pos r 1)),ht.eventually (ge_mem_nhds zero_lt_one)]
    with n hn hs hl hu he
  have ha := (s n).a_pos
  refine ⟨h.normal n,?_,hs,by linarith only [hl],?_,?_⟩
  · have hd := (le_div_iff₀ ha).mp hn
    have hx : 1 ≤ ((s n).a:ℝ) := by
      exact_mod_cast (show 1 ≤ (s n).a by have := (s n).a_ge_two;omega)
    have hm : 2*((r+2:ℝ)*((s n).a+1)) ≤ (s n).m := by
      linarith only [hd,mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ (r:ℝ)+2)]
    exact_mod_cast hm
  · rw [← mul_div_assoc,div_lt_iff₀ (sq_pos_of_pos ha)] at hu
    exact hu
  rw [← mul_div_assoc,div_le_one (A_pos (h.normal n))] at he
  exact he

theorem small_of_le {f : ℕ → ℝ} (hp : ∀ n, 0 ≤ f n) {D : ℝ}
    (hf : ∀ᶠ n in atTop, f n ≤ D*(s n).aScale) :
    Tendsto (fun n => f n*log (s n).a/(s n).a) atTop (𝓝 0) := by
  have ht := h.A_log.const_mul D
  rw [mul_zero] at ht
  refine squeeze_zero' (Eventually.of_forall fun n =>
    div_nonneg (mul_nonneg (hp n) (s n).log_a_pos.le) (s n).a_pos.le) ?_ ht
  filter_upwards [hf] with n hn
  rw [← mul_div_assoc,← mul_assoc D]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hn (s n).log_a_pos.le)
    (s n).a_pos.le

theorem room_layer {f : ℕ → ℕ} {c : ℝ} (hc : 0 < c)
    (hf : ∀ᶠ n in atTop, c*(s n).a ≤ (f n:ℝ)) :
    ∀ᶠ n in atTop, 1 ≤ f n ∧ 2*(s n).tailSize ≤ (f n-1-(r+2))*(s n).a := by
  have ht := (h.small.const_mul (2*(r+2:ℝ))).add
    ((tendsto_const_nhds (x:=(r+3:ℝ))).div_atTop h.a_large)
  rw [mul_zero,zero_add] at ht
  filter_upwards [hf,ht.eventually (ge_mem_nhds hc)] with n hn hu
  let x := s n
  have ha : 0 < (x.a:ℝ) := x.a_pos
  have hm : (x.tailSize:ℝ) ≤ (r+2:ℝ)*x.m := by
    have hh := sum_le_sum (s:=univ) (fun i _ => show x.rows (Fin.succ (i : Fin (r+2))) ≤ x.second from
      x.sorted (Fin.succ_le_succ_iff.mpr (Fin.zero_le _)))
    rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at hh
    exact_mod_cast hh
  change 2*(r+2:ℝ)*(x.m/(x.a:ℝ)^2)+(r+3:ℝ)/(x.a:ℝ) ≤ c at hu
  field_simp at hu
  have hh : 2*(x.tailSize:ℝ)+(1+(r+2:ℝ))*x.a ≤ (f n:ℝ)*x.a := by
    linarith only [hm,hu,mul_le_mul_of_nonneg_right hn ha.le]
  have ht : 2*x.tailSize+(1+(r+2))*x.a ≤ f n*x.a := by exact_mod_cast hh
  have hge : 1+(r+2) ≤ f n := Nat.le_of_mul_le_mul_right ((Nat.le_add_left _ _).trans ht)
    (by have := x.a_ge_two;omega)
  refine ⟨by omega,?_⟩
  rw [Nat.sub_sub,Nat.sub_mul]
  exact Nat.le_sub_of_add_le ht

end DenseRegime
end
end Foulkes.FixedScale.ShiftDense
