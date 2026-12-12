import Foulkes.Transition.EmptyCurve.Path

namespace Foulkes.FixedScale.Transition.EmptyCurve

open Real Filter Topology Set Spatial
open scoped Topology
noncomputable section

variable {r : ℕ} {q : CaseSequence r} {z : ℕ → Sample r} {κ ε : ℝ}
    {w : ℕ → ℝ → Fin (r+2) → ℝ} {s : ℕ → ℝ → ℝ}

private theorem realCut_le (q : Configuration r) {κ : ℝ} (hκ : 0 ≤ κ) :
    (1-2*κ)*(q.a:ℝ) ≤ q.a :=
  mul_le_of_le_one_left q.a_pos.le (sub_le_self _ (mul_nonneg (by norm_num) hκ))

private theorem eventually_count_scale_lower (hr : Assembly.RangeData q)
    (hz : ∀ n, EmptyReferenceSample (q n) (z n)) (hκ : 0 < κ) (hε : 0 < ε)
    (hpoint : ∀ᶠ n in atTop, ∀ θ ∈ Icc (0:ℝ) 1, PathPoint (q n) (z n) κ ε θ (w n θ) (s n θ)) :
    ∃ p > (0:ℝ), ∀ᶠ n in atTop, ∀ θ ∈ Icc (0:ℝ) 1, p*(q n).scale ≤ s n θ := by
  obtain ⟨K,hK,hcolors⟩ := hr.colors
  obtain ⟨C,hC,hgeo⟩ := ActiveReal.saddle_geometry r 0 hK
  let M : ℝ := -1-1/2-3*((r:ℝ)+2)/2
  let p := exp M/(C^2*2^(r+2))
  have hp : 0 < p := div_pos (exp_pos _) (by positivity)
  refine ⟨p,hp,?_⟩
  have hρ := ((tendsto_rpow_neg_atTop hε).comp hr.a_large).eventually
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))
  filter_upwards [hcolors, hpoint, hρ, ActiveReal.eventually_regular hr.large hr.normal hr.small 0]
    with n hc hpt hsmall hreg θ hθ
  let x := q n
  let b := (hz n).ref
  have hG := hgeo x b (hr.normal n) hc (hreg x.a le_rfl).lower (by norm_num)
  have hy := hpt θ hθ
  let y : EmptyCountStationary x θ ((1-2*κ)*x.a) (ActiveReal.loads x) :=
    ⟨w n θ,s n θ,hy.neg,hy.count,hy.mean.symm,fun i => (hy.loads i).trans (congrFun (hz n).loads i)⟩
  have hNear (i : Fin (r+2)) : |(y.w i-b.v i)*width b.v i| ≤ 1/2 := by
    rw [abs_mul,abs_of_pos (b.width_pos i)]
    exact (hy.close i).trans hsmall.le
  have hL := y.countLower_of_reference b hθ (realCut_le x hκ.le) hNear
  let i : Fin (r+2) := Fin.succ 0
  have hi : 1/C ≤ exp (b.v i) := hG.2.2.2.2.2
  have hxi : -1 ≤ y.xi := by
    have h := (neg_le_abs y.xi).trans hy.small_tilt
    have h2 := pow_le_pow_left₀ (rpow_nonneg x.a_pos.le (-ε)) hsmall.le 2
    norm_num at h2
    linarith only [h,h2]
  have hw : b.v i-1/2 ≤ y.w i := by
    have he := (neg_le_abs (y.w i-b.v i)).trans (abs_sub_le_slack_of_width b.v y.w b.neg hNear i)
    have hs : slack b.v i ≤ 1 := by unfold slack; linarith only [exp_pos (b.v i)]
    linarith only [he,hs]
  have hExp : exp M/C ≤ exp (y.xi+y.w i-3*((r:ℝ)+2)/2) := by
    rw [div_eq_mul_one_div]
    exact (mul_le_mul_of_nonneg_left hi (exp_pos _).le).trans
      (by rw [← exp_add]; apply exp_le_exp.mpr; unfold M; linarith only [hxi,hw])
  have hV : x.scale/C ≤ volume b.v := (div_le_iff₀ hC).mpr (hG.1.trans_eq (mul_comm _ _))
  refine le_trans ?_ hL
  change p*x.scale ≤ exp (y.xi+y.w i-3*((r:ℝ)+2)/2)*volume b.v/2^(r+2)
  calc
    _ = (exp M/C)*(x.scale/C)/2^(r+2) := by unfold p; ring
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul hExp hV (div_nonneg x.scale_pos.le hC.le) (exp_pos _).le) (by positivity)

/-- The genuine real mixed saddles, selected on a common reference sequence,
produce the analytic paths used by the exact derivative certificate. -/
theorem exists_realPath (hr : Assembly.RangeData q) (he : Assembly.Empty q)
    (hz : ∀ n, EmptyReferenceSample (q n) (z n)) :
    ∃ κ ε w s, RealPath q z κ ε w s := by
  obtain ⟨κ,ε,hκ,hκ',hε,hstat⟩ :=
    eventually_emptyCountStationary_of_samples q hr he z (Eventually.of_forall hz)
  let P (n : ℕ) (curves : (ℝ → Fin (r+2) → ℝ) × (ℝ → ℝ)) : Prop :=
    (∀ θ ∈ Icc (0:ℝ) 1, PathPoint (q n) (z n) κ ε θ (curves.1 θ) (curves.2 θ)) ∧
    (∀ θ ∈ Icc (0:ℝ) 1, HasDerivAt
      (fun u => EmptyEndpoints.action (q n) (z n).w (curves.1 u) (curves.2 u) u)
      (-(actualInsertion (q n) (curves.1 θ) (curves.2 θ) θ)) θ)
  have hP : ∀ᶠ n in atTop, ∃ curves, P n curves := by
    filter_upwards [hstat] with n hn
    let x := q n
    let J := (1-2*κ)*(x.a:ℝ)
    have hpi (θ : ℝ) (hθ : θ ∈ Icc (0:ℝ) 1) := (hn.2 θ hθ).2
    let y (θ : ℝ) (hθ : θ ∈ Icc (0:ℝ) 1) : EmptyCountStationary x θ J (ActiveReal.loads x) :=
      Classical.choose (hpi θ hθ)
    obtain ⟨u,v,hpt,_,hDerivative⟩ := exists_action_curve x (ActiveReal.loads x) (realCut_le x hκ.le) y
    refine ⟨(u,v),fun θ hθ => ?_,fun θ hθ => ?_⟩
    · have hWild := Classical.choose_spec (hpi θ hθ)
      have hpt' := hpt θ hθ
      change PathPoint x (z n) κ ε θ (u θ) (v θ)
      rw [hpt'.1,hpt'.2]
      refine ⟨(y θ hθ).neg,(y θ hθ).count_mem,(y θ hθ).count_eq.symm,?_,?_,hWild.2.2⟩
      · rw [(hz n).loads]
        exact (y θ hθ).loads
      · intro i
        have hc := (hWild.1 i).2.le
        rw [abs_mul,abs_of_pos ((z n).z.width_pos i)] at hc
        exact hc
    · rw [(hz n).loads]
      exact hDerivative θ hθ
  let curves (n : ℕ) := Classical.epsilon (P n)
  let w' (n : ℕ) := (curves n).1
  let s' (n : ℕ) := (curves n).2
  have hSelected : ∀ᶠ n in atTop, P n (curves n) :=
    hP.mono fun _ hn => Classical.epsilon_spec hn
  have hp : ∀ᶠ n in atTop, ∀ θ ∈ Icc (0:ℝ) 1, PathPoint (q n) (z n) κ ε θ (w' n θ) (s' n θ) :=
    hSelected.mono fun _ hn => hn.1
  exact ⟨κ,ε,w',s',hκ,hκ',hε,fun n => (hz n).degree,fun n => (hz n).tilt,
    fun n => (hz n).index,hp,eventually_count_scale_lower hr hz hκ hε hp,hSelected.mono fun _ hn => hn.2⟩

end
end Foulkes.FixedScale.Transition.EmptyCurve
