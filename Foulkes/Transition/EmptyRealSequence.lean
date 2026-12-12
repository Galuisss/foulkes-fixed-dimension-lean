import Foulkes.Transition.EmptyReferenceGeometry
import Foulkes.Transition.EmptyReferenceData

namespace Foulkes.FixedScale.Transition

open Real Filter Topology Spatial
noncomputable section

private theorem log_pow_mul_rpow_neg (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun x : ℝ => (log x)^k*x^(-ε)) atTop (𝓝 0) := by
  apply (isLittleO_log_rpow_rpow_atTop (k:ℝ) hε).tendsto_div_nhds_zero.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  simp only [div_eq_mul_inv,rpow_neg hx.le,rpow_natCast]

private theorem halfPole_inv_le {r : ℕ} (b : Fin (r+2) → ℝ) (hb : ∀ i, b i < 0) (i : Fin (r+2)) :
    (1-exp (b i/2))⁻¹ ≤ 2*width b i := by
  have hp := sub_pos.mpr (exp_lt_one_iff.mpr (hb i))
  have hq : 0 < 1-exp (b i/2) := sub_pos.mpr (exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (hb i) (by norm_num)))
  have he := slack_half (a:=b i) (D:=-b i) le_rfl
  rw [show b i+ -(b i)/2=b i/2 by ring] at he
  rw [width,← one_div,← one_div,mul_one_div,div_le_div_iff₀ hq hp,one_mul]
  exact he

set_option maxHeartbeats 900000 in
/-- A sequence in the logarithmic empty-count regime admits genuine real
mixed saddles uniformly in the interpolation parameter. Their normalized
spatial displacement and count tilt are bounded by fixed negative powers
of the left degree. -/
theorem eventually_emptyCountStationary {r : ℕ} (q : CaseSequence r)
    (ha : Tendsto (fun n => (q n).a) atTop atTop) (hn : ∀ n, (q n).Normal)
    (hm : Tendsto (fun n => (q n).m/((q n).a:ℝ)^2) atTop (𝓝 0))
    (hk : UpperBound (fun n => (q n).scale) (fun n => (q n).k))
    (hR : UpperBound (fun n => (q n).scale) (fun n => (q n).a))
    (hH : UpperBound (fun n => (q n).hScale) (fun n => log (q n).a))
    (hH' : UpperBound (fun n => log (q n).a) (fun n => (q n).hScale))
    {δ η : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1/2) (hη : 0 < η)
    (hmean : ∀ᶠ n in atTop, ∀ z : ActiveReal.Reference (q n),
      ActiveReal.referenceMean (q n) z ≤ (1-δ-η)*(q n).a) :
    ∃ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ z : ActiveReal.Reference (q n),
      let J := (1-δ)*(q n).a
      let ρ := ((q n).a:ℝ)^(-ε)
      let U := referenceChart z.v (fun _ => ρ)
      (∀ i, U i < 0) ∧
        ∀ t ∈ Set.Icc (0:ℝ) 1,
          interpolatedCountMean (q n).a (q n).b (fun k => exp (U k)) t 0 < J ∧
          ∃ y : EmptyCountStationary (q n) t J (ActiveReal.loads (q n)),
            (∀ i, y.w i ≤ U i ∧ |(y.w i-z.v i)*width z.v i| < ρ) ∧
            y.xi ≤ 0 ∧ |y.xi| ≤ 4*ρ^2 := by
  obtain ⟨C,D,hC,hD,hG⟩ := eventually_emptyReference_geometry q ha hn hm hk hR hH hH'
  let ε := min (δ*D/8) (1/4)
  have hε : 0 < ε := lt_min (div_pos (mul_pos hδ hD) (by norm_num)) (by norm_num)
  have hε₀ : 2*ε ≤ δ*D/4 := by unfold ε; linarith only [min_le_left (δ*D/8) (1/4:ℝ)]
  have hε₁ : 2*ε ≤ 1/2 := by unfold ε; linarith only [min_le_right (δ*D/8) (1/4:ℝ)]
  have hδ₂ : δ ≤ 1 := hδ₁.trans (by norm_num)
  have hδ' : δ ∈ Set.Icc (0:ℝ) 1 := ⟨hδ.le,hδ₂⟩
  have hD' : 2*ε ≤ D/4 := hε₀.trans (div_le_div_of_nonneg_right (mul_le_of_le_one_left hD.le hδ₂) (by norm_num))
  let F : ℝ := (2:ℝ)^(r+2)
  let K := Spatial.Saddle.lowerConstant r 0
  let B := referenceSecantInverseCost r
  have hK : 0 < K := Spatial.Saddle.lowerConstant_pos r 0
  have hB : 0 < B := referenceSecantInverseCost_pos r
  let M₁ := 8*exp 1*F*K*(2*C)^2
  let M₂ := 32*exp 1*K+8*exp 1*F^2*K+2*exp 1*K*C
  let S₁ := (r+1:ℝ)*C
  let S₂ := (2*C)^2*(r+2:ℝ)*(2*exp 1*F)*C
  let S₃ := 2*F^2*C
  let charge (a : ℝ) := B*(r+3)*(M₁*(log a)^2*a^(-ε)+M₂*a^(-ε))
  let count (a : ℝ) := S₁*(log a*a^(-(1:ℝ)))+S₂*((log a)^2*a^(-ε))+S₃*(a^(-ε))^2
  have hₐ : Tendsto (fun n => ((q n).a:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp ha
  have hp₀ := tendsto_rpow_neg_atTop hε
  have htail := log_pow_mul_rpow_neg 2 hε
  have hCharge : Tendsto charge atTop (𝓝 0) := by
    have h := ((htail.const_mul M₁).add (hp₀.const_mul M₂)).const_mul (B*(r+3))
    simpa only [charge,mul_zero,add_zero,mul_assoc] using h
  have hCount : Tendsto count atTop (𝓝 0) := by
    simpa only [zero_add,mul_zero,add_zero,zero_pow (by decide : 2 ≠ 0),pow_one] using
      (((log_pow_mul_rpow_neg 1 (show (0:ℝ)<1 by norm_num)).const_mul S₁).add (htail.const_mul S₂)).add
        ((hp₀.pow 2).const_mul S₃)
  have hρ_lim := (hp₀.comp hₐ).eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))
  refine ⟨ε,hε,?_⟩
  filter_upwards [hG,hmean,hρ_lim,(hCharge.comp hₐ).eventually (gt_mem_nhds zero_lt_one),
    (hCount.comp hₐ).eventually (gt_mem_nhds hη)] with n hgeom hmean hρ_raw hLoadSmall hCountSmall
  intro z
  let x := q n
  let a : ℝ := x.a
  let ρ := a^(-ε)
  let b := z.v
  let P := 1-exp (b (Fin.succ 0)/2)
  let G := exp ((b 0/4)*(δ*a))
  let S := exp ((b 0/4)*a)
  have ha₀ : 0 < a := x.a_pos
  have ha₁ : 1 ≤ a := by
    change (1:ℝ) ≤ (x.a:ℝ)
    exact_mod_cast (show 1 ≤ x.a from (by decide : 1 ≤ 2).trans x.a_ge_two)
  have hlog : 0 < log a := x.log_a_pos
  have hρ : 0 < ρ := rpow_pos_of_pos ha₀ _
  have hρ' : ρ ≤ 1/2 := hρ_raw.le
  have hρ₂ : ρ^2 = a^(-(2*ε)) := by
    unfold ρ
    rw [pow_two,← rpow_add ha₀]
    congr 1
    ring
  have hρsmall : ρ^2 ≤ 1/2 := (pow_le_pow_left₀ hρ.le hρ' 2).trans (by norm_num)
  obtain ⟨hL,hb₀,hBLog,hWidth,hVolume₁,hVolume₂⟩ := hgeom z
  have hP : 0 < P := sub_pos.mpr (exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (z.neg _) (by norm_num)))
  have hP' : (P^2)⁻¹ ≤ (2*C)^2*(log a)^2 := by
    have hp := (halfPole_inv_le b z.neg (Fin.succ 0)).trans
      (mul_le_mul_of_nonneg_left hWidth (by norm_num : (0:ℝ) ≤ 2))
    simpa only [inv_pow,mul_pow,mul_assoc] using
      (pow_le_pow_left₀ (inv_nonneg.mpr hP.le) hp 2)
  have hGT : G ≤ ρ^2 := by
    rw [hρ₂,rpow_def_of_pos ha₀]
    apply exp_le_exp.mpr
    have h₁ := mul_le_mul_of_nonneg_left hBLog (div_nonneg hδ.le (by norm_num : (0:ℝ) ≤ 4))
    have h₂ := mul_le_mul_of_nonneg_right hε₀ hlog.le
    linarith only [h₁,h₂]
  have hST : S ≤ ρ^2 := by
    rw [hρ₂,rpow_def_of_pos ha₀]
    apply exp_le_exp.mpr
    have h₁ := mul_le_mul_of_nonneg_left hBLog (by norm_num : (0:ℝ) ≤ 1/4)
    have h₂ := mul_le_mul_of_nonneg_right hD' hlog.le
    linarith only [h₁,h₂]
  have hCap : exp ((b 0/2)*a) ≤ 1/2 := by
    have he : exp ((b 0/2)*a) ≤ S := exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by linarith only [z.neg 0] : b 0/2 ≤ b 0/4) ha₀.le)
    exact he.trans (hST.trans hρsmall)
  have hInvV : (volume b)⁻¹ ≤ C*ρ^2 := by
    have hVol : 0 < volume b := z.volume_pos
    calc
      _ ≤ C*a^(-(1/2:ℝ)) := by
        rw [rpow_neg ha₀.le,← div_eq_mul_inv,← one_div,div_le_div_iff₀ hVol (rpow_pos_of_pos ha₀ _),one_mul]
        exact hVolume₁
      _ ≤ _ := by
        rw [hρ₂]
        exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le ha₁ (neg_le_neg hε₁)) hC.le
  have hLoad : emptyReferenceLoadError x.a b δ ≤ (M₁*(log a)^2+M₂)*ρ^2 := by
    have h₁ := mul_le_mul hP' hGT (exp_pos _).le (by positivity)
    have h₂ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 8*exp 1*F*K by unfold F; positivity)
    have h₃ := mul_le_mul_of_nonneg_left hGT (show 0 ≤ 32*exp 1*K by positivity)
    have h₄ := mul_le_mul_of_nonneg_left hST (show 0 ≤ 8*exp 1*F^2*K by positivity)
    have h₅ := mul_le_mul_of_nonneg_left hInvV (show 0 ≤ 2*exp 1*K by positivity)
    change 8*exp 1*F*K*(P^2)⁻¹*G+32*exp 1*K*G+8*exp 1*F^2*K*S+2*exp 1*K/volume b ≤ _
    unfold M₁ M₂
    rw [div_eq_mul_inv (2*exp 1*K)]
    nlinarith only [h₂,h₃,h₄,h₅]
  have hLoad' : B*((r+3:ℝ)*emptyReferenceLoadError x.a b δ) < ρ := by
    have hChargeSmall : charge a < 1 := hLoadSmall
    have hRho := mul_lt_mul_of_pos_right hChargeSmall hρ
    change _ < 1*ρ at hRho
    have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLoad
      (show 0 ≤ (r:ℝ)+3 by positivity)) hB.le
    linarith only [h,show B*((r+3:ℝ)*((M₁*(log a)^2+M₂)*ρ^2)) = charge a*ρ by unfold charge ρ; ring,hRho]
  have hMeanErr : emptyReferenceCountError x.a b ρ ≤ count a*a := by
    have h₁ := mul_le_mul_of_nonneg_left (sub_le_self (width b (Fin.succ 0)) (by norm_num : (0:ℝ) ≤ 1) |>.trans hWidth)
      (show 0 ≤ (r:ℝ)+1 by positivity)
    have h₂ := mul_le_mul hP' hVolume₂ z.volume_pos.le (by positivity)
    have h₂' := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ ρ*((r+2:ℝ)*(2*exp 1*F)) by unfold F; positivity)
    have h₃ := mul_le_mul hST hVolume₂ z.volume_pos.le (sq_nonneg ρ)
    have h₃' := mul_le_mul_of_nonneg_left h₃ (show 0 ≤ 2*F^2 by positivity)
    have hcancel : a^(-(1:ℝ))*a = 1 := by rw [rpow_neg ha₀.le,rpow_one,inv_mul_cancel₀ ha₀.ne']
    have hE : count a*a = S₁*log a+S₂*(log a)^2*ρ*a+S₃*ρ^2*a := by
      unfold count
      rw [add_mul,add_mul,show (S₁*(log a*a^(-(1:ℝ))))*a=S₁*log a*(a^(-(1:ℝ))*a) by ring,hcancel,mul_one]
      unfold ρ
      ring
    rw [hE]
    change ((r+1:ℝ)*(width b (Fin.succ 0)-1)+ρ*(P^2)⁻¹*((r+2:ℝ)*(2*exp 1*F)*volume b)+2*S*F^2*volume b) ≤ _
    unfold S₁ S₂ S₃
    nlinarith only [h₁,h₂',h₃']
  have hRoom : ActiveReal.referenceMean x z+emptyReferenceCountError x.a b ρ < (1-δ)*a := by
    have hCountSmall' : count a < η := hCountSmall
    have hC' := hMeanErr.trans_lt (mul_lt_mul_of_pos_right hCountSmall' ha₀)
    linarith only [hmean z,hC']
  obtain ⟨hU,hS⟩ := emptyCountStationary_on_referenceChart x z hL hb₀ hρ hρ' hδ'
    (hGT.trans hρsmall) hCap hLoad' hRoom
  exact ⟨hU,fun t ht => ⟨(hS t ht).1,by
    obtain ⟨y,hy,hξ,hξ'⟩ := (hS t ht).2
    exact ⟨y,hy,hξ,hξ'.trans (mul_le_mul_of_nonneg_left hGT (by norm_num))⟩⟩⟩

end
end Foulkes.FixedScale.Transition
