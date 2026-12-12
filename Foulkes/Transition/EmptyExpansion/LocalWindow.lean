import Foulkes.Transition.EmptyExpansion.DiskGeometry
import Foulkes.Transition.EmptyExpansion.Analytic
import Foulkes.Transition.EmptyMoments.Uniform
import Foulkes.Transition.EmptyCurve.Path
import Foulkes.Transition.EmptyTails.Tilt

namespace Foulkes.FixedScale.Transition.EmptyExpansion

open Real Filter Topology Spatial EmptyCenter EmptyMoments EmptyTaylor
open LargeBox (Phases)
noncomputable section

variable {r : ℕ}

/-- Analytic control of the unshifted or shifted axis functions on
one and the same count Taylor disk. -/
structure AxisTaylorDisk (q : Configuration r) (t : ℝ) (v s ξ : ℂ) (ε Ω M : ℝ) : Prop where
  multiplier_analytic : DifferentiableOn ℂ (multiplier q v s ξ t)
    (Metric.closedBall 0 ((q.a:ℝ)^(1/2+4*ε)))
  multiplier_bound : ∀ u ∈ Metric.closedBall (0:ℂ) ((q.a:ℝ)^(1/2+4*ε)),
    ‖multiplier q v s ξ t u‖ ≤ exp 1
  insertion_analytic : DifferentiableOn ℂ (insertionMultiplier q v s ξ t)
    (Metric.closedBall 0 ((q.a:ℝ)^(1/2+4*ε)))
  insertion_bound : ∀ u ∈ Metric.closedBall (0:ℂ) ((q.a:ℝ)^(1/2+4*ε)),
    ‖insertionMultiplier q v s ξ t u‖ ≤ M*Ω
  multiplier_power : ∀ u ∈ Metric.sphere (0:ℂ) ((q.a:ℝ)^(1/2+4*ε)),
    ‖multiplier q v s ξ t u‖ ≤ (q.a:ℝ)^2
  insertion_power : ∀ u ∈ Metric.sphere (0:ℂ) ((q.a:ℝ)^(1/2+4*ε)),
    ‖insertionMultiplier q v s ξ t u‖ ≤ (q.a:ℝ)^2

/-- Analytic data and Cauchy bounds at the same complex count center
and spatial phase. -/
structure LocalCountWindow (q : Configuration r) (ref : Sample r) (t : ℝ)
    (p : Fin (r+2) → ℂ) (s ξ : ℂ) (V : Phases r) (ε Ω D F M : ℝ) : Prop where
  count_left : diskAdmissible q.a p ξ (countRadius q.a ε)
  count_right : diskAdmissible q.b p ξ (countRadius q.a ε)
  color_admissible : ColorAdmissible q p ξ
  color_shift_admissible : ColorAdmissible q (move p (ref.phi false V)) ξ
  pole : emptyCountPole q (radii p) ξ.re ((q.a:ℝ)^(-ε/2))
  head_gap : ((q.a:ℝ)^(-(2:ℝ))) ≤ 1-exp (p 0).re
  axis : AxisTaylorDisk q t (p 0) s ξ ε Ω M
  axis_shift : AxisTaylorDisk q t (move p (ref.phi false V) 0) s ξ ε Ω M
  color_moment : ∀ k : ℕ, ‖color q t s ξ (move p (ref.phi false V)) k‖ ≤
    (k.factorial:ℝ)*D*(((q.a:ℝ)^(1/2+2*ε))^k)
  shell_moment : ∀ k : ℕ, ‖extra q t s ξ (move p (ref.phi false V)) k‖ ≤
    (k.factorial:ℝ)*(F*log q.a*Ω)*(((q.a:ℝ)^(1/2+2*ε))^k)

private theorem colorAdmissible_of_disks {q : Configuration r} {p : Fin (r+2) → ℂ}
    {ξ : ℂ} {R : ℝ} (hR : 0 ≤ R) (ha : diskAdmissible q.a p ξ R)
    (hb : diskAdmissible q.b p ξ R) : ColorAdmissible q p ξ := by
  have hD {d : ℕ} (h : diskAdmissible d p ξ R) (i : PositiveAlphabet r d) : (ξ+spatialLog i p).re < 0 := by
    have he : ‖Complex.exp ξ*positiveWeight (radii p) i‖ = exp (ξ+spatialLog i p).re := by
      rw [norm_atom_log_eq,← exp_positiveSpatialLog,← exp_add,Complex.add_re]
      congr 2
      exact (EmptyComplex.colorLog_re p i).symm
    apply exp_lt_one_iff.mp
    rw [← he]
    exact (le_mul_of_one_le_right (norm_nonneg _) (one_le_exp_iff.mpr hR)).trans_lt (h i)
  exact ⟨hD ha,hD hb⟩

private theorem pole_of_momentWindow {q : Configuration r} {ref : Sample r} {t : ℝ}
    {p : Fin (r+2) → ℂ} {s ξ : ℂ} {V : Phases r} {C ε δ : ℝ}
    (h : MomentWindow q ref t s ξ p V 0 C ε δ) : emptyCountPole q (radii p) ξ.re ((q.a:ℝ)^(-ε/2)) := by
  have ha : 1 ≤ (q.a:ℝ) := by exact_mod_cast ((by decide : 1 ≤ 2).trans q.a_ge_two)
  have hδ : (q.a:ℝ)^(-ε/2) ≤ δ := (rpow_le_rpow_of_exponent_le ha (by linarith only [h.epsilon])).trans h.gap
  have hR : 0 ≤ countRadius q.a ε := (rpow_pos_of_pos q.a_pos _).le
  have hD {d : ℕ} (hcolor : ∀ i : PositiveAlphabet r d,
      ‖Complex.exp ξ*positiveWeight (radii p) i‖*exp (countRadius q.a ε) ≤ 1-δ)
      (i : PositiveAlphabet r d) : exp ξ.re*positiveWeight (fun k => ‖radii p k‖) i ≤ 1-(q.a:ℝ)^(-ε/2) := by
    simp only [radii,Complex.norm_exp,← norm_atom_log_eq]
    exact ((le_mul_of_one_le_right (norm_nonneg _) (one_le_exp_iff.mpr hR)).trans (hcolor i)).trans
      (sub_le_sub_left hδ _)
  exact ⟨hD h.left,hD h.right⟩

private theorem omega_le_scale (q : Configuration r) {ν s : ℝ} (hν : ν ≤ 0) (hs : s ≤ q.a) :
    EmptySign.omega q ν s ≤ q.scale := by
  have hA : q.aScale ≤ q.scale := by
    unfold Configuration.aScale
    exact (div_le_iff₀ q.scale_pos).mpr (by simpa only [pow_two] using q.m_le_scale_sq)
  have ha : 0 ≤ q.aScale := div_nonneg (Nat.cast_nonneg _) q.scale_pos.le
  have he := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hν (sub_nonneg.mpr hs))
  have hg : 1-exp ν^(q.b-q.a) ≤ 1 := sub_le_self _ (pow_nonneg (exp_pos _).le _)
  exact ((mul_le_of_le_one_right (mul_nonneg ha (exp_pos _).le) hg).trans
    (mul_le_of_le_one_right ha he)).trans hA

set_option maxHeartbeats 650000 in
/-- On any selected real interpolation sequence, the spatial disk, the
count moments, and both axis Taylor multipliers use the same complex
center. The spatial exponent can be smaller than the count exponent. -/
theorem eventually_localCountWindow (q : CaseSequence r) (ref : ℕ → Sample r)
    (hr : Assembly.RangeData q)
    (hH' : UpperBound (fun n => log (q n).a) (fun n => (q n).hScale))
    {κ ε₀ : ℝ} {w : ℕ → ℝ → Fin (r+2) → ℝ} {s₀ : ℕ → ℝ → ℝ}
    (path : EmptyCurve.RealPath q ref κ ε₀ w s₀) (θ : ℕ → ℝ)
    (hθ : ∀ᶠ n in atTop, θ n ∈ Set.Icc (0:ℝ) 1) {K : ℝ} (hK : 0 ≤ K) :
    ∃ εbound > (0:ℝ), ∀ ε ∈ Set.Ioc (0:ℝ) εbound, ∀ τ ∈ Set.Ioc (0:ℝ) ε,
      ∃ D F M : ℝ, 0 < D ∧ 0 < F ∧ 0 < M ∧ ∀ᶠ n in atTop,
        ∀ p ∈ EmptyComplex.actualDisk (ref n).z.v (w n (θ n)) (((q n).a:ℝ)^(-τ)),
        ∀ s ξ : ℂ, ‖s-(s₀ n (θ n):ℂ)‖ ≤ K*(q n).aScale →
        ξ = EmptyComplex.tilt (q n).a (q n).b (θ n) (p 0) s →
        s = EmptyComplex.mean (q n).a (q n).b (θ n) p ξ →
        ‖ξ‖ ≤ referenceCountGap (ref n).z.v/4 →
        ∀ V : Phases r, ‖V‖ ≤ ((q n).a:ℝ)^τ →
          LocalCountWindow (q n) (ref n) (θ n) p s ξ V ε
            (EmptySign.omega (q n) (w n (θ n) 0) (s₀ n (θ n))) D F M := by
  let ν (n : ℕ) := w n (θ n)
  let sreal (n : ℕ) := s₀ n (θ n)
  have href : ∀ᶠ n in atTop, EmptyReferenceSample (q n) (ref n) :=
    Eventually.of_forall fun n => ⟨path.degree n,path.reference_tilt n,path.index n⟩
  obtain ⟨C₀,hC₀,hGeom₀⟩ := eventually_referenceGeometry q ref hr href
  let C := 2*C₀
  have hC₀' : 0 < C₀ := zero_lt_one.trans_le hC₀
  have hC : 1 ≤ C := by unfold C; linarith
  have hC' : 0 < C := zero_lt_one.trans_le hC
  have hCC : C₀ ≤ C := by unfold C; linarith
  obtain ⟨B,hB,hH⟩ := hH'
  let εbound := min (1/32) ((2*κ)/(16*C*B))
  have hεbound : 0 < εbound := lt_min (by norm_num) (by have := path.buffer_pos; positivity)
  refine ⟨εbound,hεbound,fun ε hε τ hτ => ?_⟩
  have hε₀ : ε ≤ 1/32 := hε.2.trans (min_le_left _ _)
  have hε₁ : 16*ε ≤ (2*κ)/(C*B) := by
    have h := mul_le_mul_of_nonneg_left (hε.2.trans (min_le_right _ _)) (by norm_num : (0:ℝ) ≤ 16)
    exact h.trans_eq (by field_simp)
  have hPoint : ∀ᶠ n in atTop, EmptyCurve.PathPoint (q n) (ref n) κ ε₀ (θ n) (ν n) (sreal n) :=
    (path.point.and hθ).mono fun n h => h.1 (θ n) h.2
  have hClose : ∀ᶠ n in atTop, ∀ i, |ν n i-(ref n).z.v i| ≤ slack (ref n).z.v i/4 := by
    have h := ((tendsto_rpow_neg_atTop path.rate_pos).comp hr.a_large).eventually_le_const (by norm_num : (0:ℝ) < 1/4)
    filter_upwards [hPoint,h] with n hp h i
    have hc (j : Fin (r+2)) : |(ν n j-(ref n).z.v j)*width (ref n).z.v j| ≤ 1/4 := by
      rw [abs_mul,abs_of_pos ((ref n).z.width_pos j)]
      exact (hp.close j).trans h
    exact (abs_sub_le_slack_of_width (ref n).z.v (ν n) (ref n).z.neg hc i).trans_eq (by ring)
  have hAxisReal : ∀ᶠ n in atTop, 1/(C*(q n).aScale) ≤ -ν n 0 ∧ -ν n 0 ≤ C/(q n).aScale :=
    (hGeom₀.and hClose).mono fun n h => h.1.actualHead hC₀' (hr.a_scale_pos n) (ν n) (h.2 0)
  have hCountReal : ∀ᶠ n in atTop, 0 ≤ sreal n ∧ sreal n ≤ (1-2*κ)*((q n).a:ℝ) :=
    hPoint.mono fun n h => ⟨h.count.1.le,h.count.2.le⟩
  have hTaylorRef : ∀ᶠ n in atTop, (q n).m ≤ (ref n).w 0 ∧
      (q n).aScale ≤ C*width (ref n).z.v 0 ∧ width (ref n).z.v 0 ≤ C*(q n).aScale :=
    hGeom₀.mono fun n h => ⟨h.load,h.taylor_head.2.1.trans
      (mul_le_mul_of_nonneg_right hCC ((ref n).z.width_pos 0).le),
      h.widthUpper.trans (mul_le_mul_of_nonneg_right hCC (hr.a_scale_pos n).le)⟩
  have hTail := eventually_actual_disk_bound_wide q ref (fun n => ν n 0) sreal hr.large hr.normal hr.scale hr.horizon
    hC hB (by have := path.buffer_pos; positivity) hK hε.1 hτ.1 hε₀ hε₁ hH hAxisReal hCountReal hTaylorRef
  have hVol : ∀ᶠ n in atTop, volume (ref n).z.v ≤ C₀*(q n).scale := hGeom₀.mono fun _ h => h.volumeScale
  have hLoad : ∀ᶠ n in atTop, (q n).m ≤ (ref n).w 0 := hGeom₀.mono fun _ h => h.load
  have hHead : ∀ᶠ n in atTop, width (ref n).z.v 0 ≤ C₀*(q n).aScale := hGeom₀.mono fun _ h => h.widthUpper
  obtain ⟨D,hD,F,hF,hMoment⟩ := eventually_moment_and_shell_le ref hr.large hr.normal hr.scale hr.horizon
    hr.H_large hC₀' hε.1 hτ.1 (path.regime hr) hVol hLoad hHead
  obtain ⟨C',_,hWindow⟩ := eventually_momentWindow_of_reference ref hr.large hr.normal hr.scale hr.horizon
    hC₀' hε.1 (path.regime hr) hVol hLoad
  let M := 24*C*atomFactor C K*exp 1
  have hM : 0 < M := by have := exp_pos (1+2*C*(K+1)); unfold M atomFactor; positivity
  obtain ⟨C_R,hC_R,hScale⟩ := hr.scale
  let χ := max (exp 1) (max (M*C_R) (2*C₀*C_R))
  have hχ := hr.a_large.eventually_ge_atTop χ
  have hρ := ((tendsto_rpow_neg_atTop hτ.1).comp hr.a_large).eventually_le_const (by norm_num : (0:ℝ) < 1/8)
  refine ⟨D,F,M,hD,hF,hM,?_⟩
  filter_upwards [hTail,hMoment,hWindow,hθ,hClose,hPoint,hρ,hTaylorRef,hGeom₀,hχ,hScale]
    with n hTail hMoment hWindow hθ hClose hPoint hρ hTaylorRef hGeom hχ hScale
  intro p hp s ξ hs hξ hCount hξb V hV
  let x := q n
  let a : ℝ := x.a
  let Ω := EmptySign.omega x (ν n 0) (sreal n)
  have ha₁ : 1 ≤ a := by
    change (1:ℝ) ≤ (x.a:ℝ)
    exact_mod_cast ((by decide : 1 ≤ 2).trans x.a_ge_two)
  have hφV : ‖V‖ ≤ a^ε := hV.trans (rpow_le_rpow_of_exponent_le ha₁ hτ.2)
  have hWin : MomentWindow x (ref n) (θ n) s ξ p V 0 C' ε (referenceCountGap (ref n).z.v) :=
    hCount.symm ▸ hWindow (θ n) hθ (ν n) hClose (a^(-τ)) hρ p hp ξ hξb V hφV
  have hDiscA := (diskAdmissible_move_iff _ _ _ _ _).mp hWin.admissible_left
  have hDiscB := (diskAdmissible_move_iff _ _ _ _ _).mp hWin.admissible_right
  have hColor := colorAdmissible_of_disks (rpow_nonneg x.a_pos.le _) hDiscA hDiscB
  have hVHead := head_close_of_actualDisk x (ref n) (ν n) (hr.a_scale_pos n) hTaylorRef.2.1 hp
  have hT (V' : Phases r) (hv : ‖V'‖ ≤ a^ε) :
      AxisTaylorDisk x (θ n) (move p ((ref n).phi false V') 0) s ξ ε Ω M := by
    obtain ⟨⟨hG,hGb⟩,⟨hF,hFb⟩⟩ := hTail hθ hVHead hs hξ V' hv
    have hEq : move p ((ref n).phi false V') 0 = p 0+(((ref n).phi false V' 0:ℝ):ℂ)*Complex.I := by
      simp only [move,phase,mul_comm]
    rw [hEq]
    have hMul : exp 1 ≤ a^2 := (le_max_left _ _).trans (hχ.trans (by nlinarith only [ha₁,sq_nonneg (a-1)]))
    have hIns : M*Ω ≤ a^2 := by
      have hs₁ : sreal n ≤ a := hPoint.count.2.le.trans (mul_le_of_le_one_left x.a_pos.le
        (sub_le_self _ (by have := path.buffer_pos; positivity)))
      have hω : Ω ≤ x.scale := omega_le_scale x (hPoint.neg 0).le hs₁
      have h := mul_le_mul_of_nonneg_left (hω.trans hScale) hM.le
      have hP : M*C_R ≤ a := ((le_max_left _ _).trans (le_max_right _ _)).trans hχ
      exact h.trans ((by ring : M*(C_R*a) = (M*C_R)*a).le.trans
        ((mul_le_mul_of_nonneg_right hP x.a_pos.le).trans_eq (by ring)))
    exact ⟨hG,hGb,hF,hFb,fun _ hu => (hGb _ (Metric.sphere_subset_closedBall hu)).trans hMul,
      fun _ hu => (hFb _ (Metric.sphere_subset_closedBall hu)).trans hIns⟩
  have hT₀ : AxisTaylorDisk x (θ n) (p 0) s ξ ε Ω M := by
    have h0 : ‖(0:Phases r)‖ ≤ a^ε := by rw [norm_zero]; exact rpow_nonneg x.a_pos.le _
    have h := hT 0 h0
    have hφ : (ref n).phi false (0:Phases r) 0 = 0 := by
      simp [Spatial.Sample.phi,Spatial.Saddle.angle]
    simpa only [move,Pi.add_apply,phase,hφ,Complex.ofReal_zero,mul_zero,zero_mul,add_zero] using h
  have hGap : a^(-(2:ℝ)) ≤ 1-exp (p 0).re := by
    have he := sub_le_sub_left (exp_le_exp.mpr (hWin.spatial 0)) 1
    have hδ := slack_half (slack_le (ref n).z.v 0)
    have hS : slack (ref n).z.v 0 ≤ 2*(1-exp (p 0).re) := hδ.trans (mul_le_mul_of_nonneg_left he (by norm_num))
    have hW : width (ref n).z.v 0 ≤ C₀*(C_R*a) := by
      have hA : x.aScale ≤ x.scale := by unfold Configuration.aScale; rw [div_le_iff₀ x.scale_pos,← pow_two]; exact x.m_le_scale_sq
      exact hGeom.widthUpper.trans (mul_le_mul_of_nonneg_left (hA.trans hScale) hC₀'.le)
    have hI := mul_le_mul hW hS (slack_pos (ref n).z.neg 0).le (mul_nonneg hC₀'.le (mul_nonneg hC_R.le x.a_pos.le))
    change (slack (ref n).z.v 0)⁻¹*slack (ref n).z.v 0 ≤ _ at hI
    rw [inv_mul_cancel₀ (slack_pos (ref n).z.neg 0).ne'] at hI
    have hCsmall : 2*C₀*C_R ≤ a := ((le_max_right _ _).trans (le_max_right _ _)).trans hχ
    have hp₀ := sub_nonneg.mpr (exp_le_one_iff.mpr ((hWin.spatial 0).trans_lt (inflate_neg (ref n).z.neg 0)).le)
    rw [rpow_neg x.a_pos.le,rpow_ofNat,← one_div,div_le_iff₀ (sq_pos_of_pos x.a_pos)]
    exact hI.trans ((by ring : C₀*(C_R*a)*(2*(1-exp (p 0).re)) =
      (1-exp (p 0).re)*(2*C₀*C_R*a)).le.trans
      (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hCsmall x.a_pos.le).trans_eq (by ring)) hp₀))
  refine ⟨hDiscA,hDiscB,hColor,(colorAdmissible_move_iff _).mpr hColor,pole_of_momentWindow hWin,
    hGap,hT₀,hT V hφV,?_,?_⟩
  · intro j
    have ht := hMoment (θ n) hθ (ν n) hClose (a^(-τ)) (le_min hρ le_rfl) p hp ξ hξb V hφV j
      (sreal n) hPoint.count.1.le
    rw [← hCount] at ht
    exact ht.1
  · intro j
    have ht := hMoment (θ n) hθ (ν n) hClose (a^(-τ)) (le_min hρ le_rfl) p hp ξ hξb V hφV j
      (sreal n) hPoint.count.1.le
    rw [← hCount] at ht
    exact ht.2

end
end Foulkes.FixedScale.Transition.EmptyExpansion
