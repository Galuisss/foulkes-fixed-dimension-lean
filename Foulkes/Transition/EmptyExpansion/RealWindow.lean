import Foulkes.Transition.EmptyExpansion.Window
import Foulkes.Transition.EmptyExpansion.LocalWindow
import Foulkes.Transition.EmptyExpansion.Normalization
import Foulkes.Transition.EmptyTaylor.AxisPrefactor
import Foulkes.Transition.EmptyCurve.Bounds

namespace Foulkes.FixedScale.Transition.EmptyExpansion

open Filter Topology Set Real Spatial CountCurve EmptyCurve EmptyCenter EmptyMoments EmptyTaylor EmptyLocal
open LargeBox (Phases)
noncomputable section

private theorem eventually_realTilt_in_countDisk {r : ℕ} {q : CaseSequence r} {z : ℕ → Sample r}
    {κ e : ℝ} {w : ℕ → ℝ → Fin (r+2) → ℝ} {s : ℕ → ℝ → ℝ}
    (hr : Assembly.RangeData q) (H : RealPath q z κ e w s)
    (θ : ℕ → ℝ) (hθ : ∀ n, θ n ∈ Icc (0:ℝ) 1) :
    ∀ᶠ n in atTop, ‖(EmptyCurve.tilt (q n) (w n (θ n)) (s n (θ n)) (θ n):ℂ)‖ ≤
      referenceCountGap (z n).z.v/4 := by
  obtain ⟨C,hC,hGeom⟩ := eventually_referenceGeometry q z hr (Eventually.of_forall H.referenceSample)
  have hGap := eventually_referenceCountGap_dominates z hr.large hr.normal hr.scale hr.horizon
    (zero_lt_one.trans_le hC) (ε:=4*e) (by have := H.rate_pos; positivity)
    (hGeom.mono fun _ h => h.volumeScale) (hGeom.mono fun _ h => h.load)
  have hSmall := ((tendsto_rpow_neg_atTop H.rate_pos).comp hr.a_large).eventually_le_const
    (by norm_num : (0:ℝ) < 1/16)
  filter_upwards [hGap,hSmall,H.point] with n hGap hSmall hp
  have hTilt := (hp (θ n) (hθ n)).small_tilt
  let a : ℝ := (q n).a
  change a^(-e) ≤ 1/16 at hSmall
  change _ ≤ 4*(a^(-e))^2 at hTilt
  have hA : 0 ≤ a^(-e) := rpow_nonneg (q n).a_pos.le _
  have hle := mul_le_mul_of_nonneg_right hSmall hA
  have hRef : a^(-e) ≤ referenceCountGap (z n).z.v := by
    simpa only [show -(4*e)/4 = -e by ring] using hGap.1
  rw [Complex.norm_real,Real.norm_eq_abs]
  exact hTilt.trans (by nlinarith only [hle,hRef])

private theorem eventually_degree_le_two_square {r : ℕ} {q : CaseSequence r}
    (hr : Assembly.RangeData q) : ∀ᶠ n in atTop, (q n).b ≤ 2*(q n).a^2 := by
  filter_upwards [Configuration.legal_eventually hr.small] with n hLegal
  let x := q n
  have hTail : x.tail ≤ x.tailSize := by
    rw [Configuration.tailSize,Fin.sum_univ_succ,Configuration.tail]
    exact Nat.le_add_left _ _
  have hGap : x.b-x.a ≤ x.tail := (hr.normal n).2.2.2
  have hB : x.b ≤ x.a+x.tail := by omega
  have hA : x.a ≤ x.a^2 := by
    rw [pow_two]
    exact Nat.le_mul_of_pos_right _ (lt_of_lt_of_le (by decide : 0 < 2) x.a_ge_two)
  have hSize : x.tailSize ≤ x.a^2 := (Nat.le_add_right _ _).trans hLegal
  change x.b ≤ 2*x.a^2
  omega

/-- Uniform arbitrary-power accuracy of the real normalized count
expansion on the spatial phase window of the actual saddle path. -/
theorem eventually_realWindow_approximation {r : ℕ}
    (q : CaseSequence r) (z : ℕ → Sample r) (κ e : ℝ)
    (w : ℕ → ℝ → Fin (r+2) → ℝ) (s : ℕ → ℝ → ℝ)
    (hr : Assembly.RangeData q) (he : Assembly.Empty q) (H : RealPath q z κ e w s)
    (θ : ℕ → ℝ) (hθ : ∀ n, θ n ∈ Icc (0:ℝ) 1) :
    ∃ ε₀ > (0:ℝ), ∀ ε ∈ Ioc (0:ℝ) ε₀, ∀ N : ℝ, ∃ k : ℕ,
      ∀ᶠ n in atTop, ∀ V : Phases r, ‖V‖ ≤ ((q n).a:ℝ)^ε →
        let ν := w n (θ n)
        let s₀ := s n (θ n)
        let ξ := EmptyCurve.tilt (q n) ν s₀ (θ n)
        let ω := actualInsertion (q n) ν s₀ (θ n)
        ‖actualAmplitudeAt (z n) ν (q n) (cutoff (q n) κ) (θ n)
            (EmptyEndpoints.action (q n) (z n).w ν s₀ (θ n)) ω V -
          carrier (z n) (q n) (θ n) s₀ ξ (base ν) V -
          correctionTerm (z n) (q n) (θ n) s₀ ξ (base ν) V k ω‖ ≤ ((q n).a:ℝ)^(-N) := by
  obtain ⟨C,δ,hC,_,_,hEmpty⟩ := he
  have hH' : UpperBound (fun n => log (q n).a) (fun n => (q n).hScale) :=
    ⟨C⁻¹,inv_pos.mpr hC,hEmpty.mono fun n hn => (le_inv_mul_iff₀ hC).mpr hn.1⟩
  obtain ⟨εmax,hεmax,hwindow⟩ :=
    eventually_localCountWindow q z hr hH' H θ (Eventually.of_forall hθ) (K:=0) le_rfl
  obtain ⟨M,hM⟩ := H.eventually_insertion_polynomial hr
  refine ⟨min (1/32) εmax,lt_min (by norm_num) hεmax,?_⟩
  intro ε hε N
  have hε' : ε < 1/16 := (hε.2.trans (min_le_left _ _)).trans_lt (by norm_num)
  obtain ⟨D,F,B,_,_,_,hwindow⟩ :=
    hwindow ε ⟨hε.1,hε.2.trans (min_le_right _ _)⟩ ε ⟨hε.1,le_rfl⟩
  let N' := N+M
  let L : ℝ := N'+2+((4*(r+3)+4:ℕ)+ε/2)+1
  obtain ⟨k,hk⟩ := exists_nat_ge (L/(2*ε))
  have hk' : L ≤ (2*ε)*(k+1) := by
    have h := (div_le_iff₀ (show 0 < 2*ε from mul_pos (by norm_num) hε.1)).mp hk
    linarith only [h,hε.1]
  have hApprox := norm_negativeDerivativeKernel_sub_inserted_le r k
    (δ:=κ) (P:=2) (D:=2) (N:=N') H.buffer_pos hε.1 hε' hk'
  have hRad := ((tendsto_rpow_atTop (show 0 < 1/2+4*ε by have := hε.1; positivity)).comp
    hr.a_large).eventually_ge_atTop (4*exp 1)
  refine ⟨k,?_⟩
  filter_upwards [H.point,hwindow,hM,eventually_realTilt_in_countDisk hr H θ hθ,
    eventually_degree_le_two_square hr,hr.a_large.eventually hApprox,hRad]
    with n hn hwin hω hSmall hb hApprox hRad
  intro V hV
  dsimp only
  let x := q n
  let a : ℝ := x.a
  let t := θ n
  let ν := w n t
  let s₀ := s n t
  let ξ := EmptyCurve.tilt x ν s₀ t
  let ω := actualInsertion x ν s₀ t
  let φ := (z n).phi false V
  let p := move (base ν) φ
  have hp : PathPoint x (z n) κ e t ν s₀ := hn t (hθ n)
  have hpoint (i : Fin (r+2)) : (p i).re = ν i := by
    simp only [p,move,phase,base,Complex.add_re,Complex.ofReal_re,Complex.mul_re,
      Complex.I_re,Complex.I_im,Complex.ofReal_im,zero_mul,mul_zero,sub_zero,add_zero]
  have hdisk : base ν ∈ EmptyComplex.actualDisk (z n).z.v ν (a^(-ε)) :=
    EmptyComplex.real_mem_actualDisk (z n).z.neg (rpow_pos_of_pos x.a_pos _)
  have hξ : (ξ:ℂ) = EmptyComplex.tilt x.a x.b t (base ν 0) (s₀:ℂ) :=
    (EmptyComplex.tilt_ofReal _ _ _ _ _).symm
  have hcount : (s₀:ℂ) = EmptyComplex.mean x.a x.b t (base ν) ξ := by
    change _ = EmptyComplex.mean x.a x.b t (fun i => (ν i:ℂ)) ξ
    rw [EmptyComplex.mean_ofReal,hp.mean]
  have hWW := hwin (base ν) hdisk (s₀:ℂ) (ξ:ℂ)
    (by change ‖(s₀:ℂ)-(s₀:ℂ)‖ ≤ 0*_; simp) hξ hcount hSmall V hV
  have hNorm (i : Fin (r+2)) : ‖radii p i‖ = ‖radii (base ν) i‖ := by
    rw [show ‖radii p i‖ = exp (p i).re from Complex.norm_exp _,hpoint i]
    exact (Complex.norm_exp (base ν i)).symm
  have hPole : emptyCountPole x (radii p) ξ (a^(-ε/2)) := by
    have h := hWW.pole
    simpa only [Complex.ofReal_re,emptyCountPole,hNorm] using h
  have hHead : a^(-(2:ℝ)) ≤ 1-exp (p 0).re := by
    rw [hpoint]
    exact hWW.head_gap
  have hDisks : ∃ R > 0, diskAdmissible x.a p ξ R ∧ diskAdmissible x.b p ξ R :=
    ⟨countRadius x.a ε,rpow_pos_of_pos x.a_pos _,
      (diskAdmissible_move_iff _ _ _ _ _).mpr hWW.count_left,
      (diskAdmissible_move_iff _ _ _ _ _).mpr hWW.count_right⟩
  have hPref := real_axis_prefactor_le x (hp.neg 0) (hθ n) (hpoint 0)
    hp.count.1.le (hp.countPoint H.buffer_pos.le (hθ n)).high rfl hRad
    hWW.axis_shift.multiplier_analytic hWW.axis_shift.multiplier_bound
  have hUnscaled := hApprox x t p s₀ ξ rfl hb (hθ n) hp.count.2.le
    (by rw [hpoint]; rfl) (by simpa only [hpoint] using hp.mean) hHead hPole hDisks
    hWW.axis_shift.insertion_analytic hWW.axis_shift.multiplier_analytic
    (by simpa only [rpow_two] using hWW.axis_shift.insertion_power)
    (by simpa only [rpow_two] using hWW.axis_shift.multiplier_power)
    (by simpa only [hpoint,t,ξ,EmptyCurve.tilt] using hPref)
  have hRadii : radii p = mixedPoint ν φ := by
    funext i
    simp only [radii,p,move,base,phase,mixedPoint,Complex.exp_add,Complex.ofReal_exp]
  have hActual : ‖negativeDerivativeKernel x (cutoff x κ) t (mixedPoint ν φ) -
      total (z n) x t ν s₀ ξ V k‖ ≤ a^(-N')*exp (work x t ν s₀ ξ) := by
    simpa only [total,work,← hRadii,hpoint,cutoff,emptyCountCutoff] using hUnscaled
  have hω' : a^(-M) ≤ ω := hω t (hθ n)
  have hPos : 0 < ω := (rpow_pos_of_pos x.a_pos _).trans_le hω'
  have hNormalized := real_approximation (z n) x t ν s₀ hp H.buffer_pos.le
    (hθ n) (J:=cutoff x κ) rfl hPos V hActual
  refine hNormalized.trans ?_
  apply (div_le_iff₀ hPos).mpr
  show a^(-N') ≤ a^(-N)*ω
  rw [show -N' = -N + -M by unfold N'; ring,rpow_add x.a_pos]
  exact mul_le_mul_of_nonneg_left hω' (rpow_nonneg x.a_pos.le _)

end
end Foulkes.FixedScale.Transition.EmptyExpansion
