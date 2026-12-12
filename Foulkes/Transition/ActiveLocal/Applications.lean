import Foulkes.Transition.ActiveLocal.Comparison
import Foulkes.Transition.ActiveLocal.Lower
import Foulkes.Transition.ActiveLocal.ShellEstimate
import Foulkes.Transition.ActiveShell.Asymptotic

namespace Foulkes.FixedScale.Transition.ActiveLocal

open Finset Real Filter Topology Spatial ActiveGapReal ActiveShell Foulkes.Finite
open scoped Classical
noncomputable section

variable {r : ℕ} {s : ℕ → Sample r} {M : ℝ} {b n : ℕ → ℕ}

theorem eventually_centered_shellEstimate (q : CaseSequence r)
    (ha : Tendsto (fun t => (q t).a) atTop atTop) (hq : ∀ t, (q t).Normal)
    (hk : UpperBound (fun t => (q t).scale) (fun t => (q t).k))
    (hscale : UpperBound (fun t => (q t).scale) (fun t => (q t).a))
    (hH : UpperBound (fun t => (q t).hScale) (fun t => log (q t).a))
    (hreg : Regime s M)
    (hcenter : ∀ᶠ t in atTop, ActiveReal.Centered (q t) (n t) (q t).a (s t))
    (hb : ∀ᶠ t in atTop, b t ≤ (q t).b)
    (hgap : ∀ᶠ t in atTop, ((b t-(q t).a:ℕ):ℝ) ≤ ((q t).a:ℝ)^(1/16:ℝ))
    (hpole : ∀ᶠ t in atTop, ((q t).a:ℝ)^(-1/64:ℝ) ≤ 1-exp (s t).u) :
    ∀ᶠ t in atTop, ShellEstimate (s t) (b t) M := by
  filter_upwards [eventually_centered_insertion_error q ha hq hk hscale hH hreg hcenter hb hgap hpole,
    hcenter] with t ht ht'
  unfold ShellEstimate
  simpa only [ht'.degree] using ht

theorem eventually_exp_finiteAction_le_M_of_shell (q : CaseSequence r) (n : ℕ → ℕ)
    (hr : Regime s M) (hc : CountWindow s true) (hd : HeadRoom s true)
    (ha : Tendsto (fun t => (q t).a) atTop atTop)
    (hdata : ∀ᶠ t in atTop, (q t).Legal ∧ (q t).a ≤ n t ∧ ActiveReal.Centered (q t) (n t) (q t).a (s t))
    (hw : ∀ᶠ t in atTop, (s t).w 0 ≤ ((s t).d:ℝ)^2)
    (he : ∀ᶠ t in atTop, ShellEstimate (s t) (s t).d M) :
    ∀ᶠ t in atTop,
      exp (finiteAction (q t) (n t) (q t).a (s t).u (s t).z.v - lossDegree r*log (q t).a) ≤
        (q t).M (n t) (q t).a := by
  have hda : Tendsto (fun t => (s t).d) atTop atTop :=
    ha.congr' (hdata.mono fun _ h => h.2.2.degree.symm)
  exact eventually_exp_finiteAction_le_M q n hr hc hd hda (hc.neg rfl) hdata hw
    (tendsto_shell_error hr hc hd hda (hc.neg rfl) (fun t => (s t).d) he)

theorem eventually_exp_finiteAction_le_M_centered (q : CaseSequence r) (n : ℕ → ℕ)
    (hr : Regime s M) (hc : CountWindow s true) (hd : HeadRoom s true)
    (ha : Tendsto (fun t => (q t).a) atTop atTop) (hq : ∀ t, (q t).Normal)
    (hk : UpperBound (fun t => (q t).scale) (fun t => (q t).k))
    (hscale : UpperBound (fun t => (q t).scale) (fun t => (q t).a))
    (hH : UpperBound (fun t => (q t).hScale) (fun t => log (q t).a))
    (hpole : ∀ᶠ t in atTop, ((q t).a:ℝ)^(-1/64:ℝ) ≤ 1-exp (s t).u)
    (hdata : ∀ᶠ t in atTop, (q t).Legal ∧ (q t).a ≤ n t ∧ ActiveReal.Centered (q t) (n t) (q t).a (s t))
    (hw : ∀ᶠ t in atTop, (s t).w 0 ≤ ((s t).d:ℝ)^2) :
    ∀ᶠ t in atTop,
      exp (finiteAction (q t) (n t) (q t).a (s t).u (s t).z.v - lossDegree r*log (q t).a) ≤
        (q t).M (n t) (q t).a := by
  have hcenter := hdata.mono fun _ h => h.2.2
  have hE := eventually_centered_shellEstimate (b:=fun t => (q t).a) q ha hq hk hscale hH hr hcenter
    (Eventually.of_forall fun t => (q t).a_le_b)
    (Eventually.of_forall fun t => by
      simp only [Nat.sub_self,Nat.cast_zero]
      positivity) hpole
  refine eventually_exp_finiteAction_le_M_of_shell q n hr hc hd ha hdata hw ?_
  filter_upwards [hE,hcenter] with t hE ht
  simpa only [ht.degree] using hE

private theorem eventually_error_lt_gap {a : ℕ → ℝ} (ha : Tendsto a atTop atTop)
    {c C : ℝ} (hc : 0 < c) :
    ∀ᶠ t in atTop,
      2*(C*(a t)^(-1/3:ℝ)) < (1-exp (-((a t)^(-1/6:ℝ))))*c := by
  have hη : Tendsto (fun t => (a t)^(-1/6:ℝ)) atTop (𝓝 0) :=
    by
      refine ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/6)).comp ha).congr
        fun t => ?_
      change (a t)^(-(1/6:ℝ)) = (a t)^(-1/6:ℝ)
      rw [neg_div]
  have hh := hη.const_mul (4*C)
  rw [mul_zero] at hh
  filter_upwards [ha.eventually_gt_atTop 0,hη.eventually (gt_mem_nhds zero_lt_one),
    hh.eventually (gt_mem_nhds hc)] with t ha hη hh
  let η := (a t)^(-1/6:ℝ)
  change η < 1 at hη
  change 4*C*η < c at hh
  have hpos : 0 < η := rpow_pos_of_pos ha _
  have hη' : η/2 ≤ 1-exp (-η) := by
    refine (div_le_div_of_nonneg_left hpos.le (by positivity : 0 < 1+η) (by linarith)).trans ?_
    rw [show η/(1+η) = 1-(1+η)⁻¹ by field_simp; ring,exp_neg]
    exact sub_le_sub_left (inv_anti₀ (by positivity) (by simpa only [add_comm] using add_one_le_exp η)) 1
  have hsq : (a t)^(-1/3:ℝ) = η*η := by
    rw [← rpow_add ha]
    congr 1
    norm_num
  rw [hsq]
  suffices 2*(C*(η*η)) < η/2*c from this.trans_le (mul_le_mul_of_nonneg_right hη' hc.le)
  have hm := mul_lt_mul_of_pos_right hh hpos
  nlinarith only [hm]

/-- Close degrees are compared at the target point using the same leading
integral and the actual real pressure increment. -/
theorem eventually_strict_near_diagonal (q : CaseSequence r)
    (hr : Regime s M) (hc : CountWindow s true) (hd : HeadRoom s true)
    (ha : Tendsto (fun t => (q t).a) atTop atTop)
    (hdata : ∀ᶠ t in atTop, (q t).Legal ∧ ActiveReal.Centered (q t) (q t).b (q t).a (s t))
    (hsmall : ∀ᶠ t in atTop, ShellEstimate (s t) (q t).a M ∧ ShellEstimate (s t) (q t).b M)
    (hgap : ∀ᶠ t in atTop,
      finitePressure (q t).b (s t).u (s t).z.v - finitePressure (q t).a (s t).u (s t).z.v +
        ((q t).a:ℝ)^(-1/6:ℝ) ≤ (((q t).b:ℝ)-((q t).a:ℝ))*(-(s t).u)) :
    ∀ᶠ t in atTop, (q t).sourceMultiplicity < (q t).targetMultiplicity := by
  apply eventually_of_subseq
  intro φ hφ
  obtain ⟨ψ,hψ,B,L,hprof⟩ := profile_subsequence (s ∘ φ)
  obtain ⟨τ,hτ,hodds⟩ := odds_subsequence (s ∘ (φ ∘ ψ))
  let k := φ ∘ ψ ∘ τ
  have hk : StrictMono k := hφ.comp (hψ.comp hτ)
  have hh := hk.tendsto_atTop
  let Q (t : ℕ) := q (k t)
  let caps (t : ℕ) : Finset ℕ := {(Q t).a,(Q t).b}
  have hErr : ∀ᶠ t in atTop, ∀ j ∈ caps t, ShellEstimate ((s ∘ k) t) j M := by
    filter_upwards [hh.eventually hsmall] with t ht j hj
    rcases mem_insert.mp hj with rfl|hj
    · exact ht.1
    · rw [mem_singleton.mp hj]
      exact ht.2
  obtain ⟨C,hC,ht⟩ := eventually_shell_error_on_profile (hr.comp hk) (hc.comp hk)
    (fun h => hh.eventually (hd h)) (hprof.comp hτ) hodds (hh.eventually (hc.neg rfl)) caps hErr
  obtain ⟨c,hc₀,hm⟩ := eventually_inversion_mass_pos (hr.comp hk) (hc.comp hk)
    (fun h => hh.eventually (hd h))
  have ha' : Tendsto (fun t => ((Q t).a:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (ha.comp hh)
  refine ⟨ψ ∘ τ,hψ.comp hτ,?_⟩
  filter_upwards [ht,hm,eventually_error_lt_gap (C:=C) ha' hc₀,hh.eventually hdata,
    hh.eventually hgap,hh.eventually (hc.neg rfl)] with t ht hm herr hdata hgap hu
  let x := s (k t)
  let p := Q t
  have hx := hdata.2
  let η := (p.a:ℝ)^(-1/6:ℝ)
  let ε := C*(p.a:ℝ)^(-1/3:ℝ)
  have hη : 0 < η := rpow_pos_of_pos p.a_pos _
  have hεeq : C*(x.d:ℝ)^(-(1:ℝ)/3) = ε := by
    unfold ε
    rw [show (x.d:ℝ) = (p.a:ℝ) by exact_mod_cast hx.degree]
  have hs : shellPressure x p.b =
      finitePressure p.b x.u x.z.v - finitePressure p.a x.u x.z.v := by
    have he := shellPressure_eq_pressure_sub x
      (hx.degree ▸ ((by decide : 1 ≤ 2).trans p.a_ge_two)) (hx.degree ▸ p.a_le_b)
    exact he.trans (congrArg (fun d => finitePressure p.b x.u x.z.v - finitePressure d x.u x.z.v) hx.degree)
  refine strict_near_diagonal x p hdata.1 hu hx.degree hx.count
    (fun i => congrFun hx.index i) (η:=η) (ε:=ε) hη (mul_nonneg hC (rpow_nonneg p.a_pos.le _))
    (by rwa [hs]) ?_ ?_ ?_
  · exact (ht p.a (by simp [caps,p])).trans_eq hεeq
  · exact (ht p.b (by simp [caps,p])).trans_eq hεeq
  · exact herr.trans_le (mul_le_mul_of_nonneg_left hm
      (sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr hη.le))))


theorem eventually_near_gain_threshold (q : CaseSequence r)
    (ha : Tendsto (fun t => (q t).a) atTop atTop)
    (hpole : ∀ᶠ t in atTop, ((q t).a:ℝ)^(-1/64:ℝ) ≤ 1-exp (s t).u)
    {c : ℝ} (hc : 0 < c) :
    ∀ᶠ t in atTop, ((q t).a:ℝ)^(-1/6:ℝ) ≤ c*(1-exp (s t).u) := by
  let e : ℝ := 1/6-1/64
  have he : 0 < e := by norm_num [e]
  have ha' : Tendsto (fun t => ((q t).a:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp ha
  have ht := ((tendsto_rpow_atTop he).comp ha').eventually_ge_atTop c⁻¹
  filter_upwards [ht,hpole] with t ht hp
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hp hc.le)
  have ha₀ := (q t).a_pos
  change c⁻¹ ≤ ((q t).a:ℝ)^e at ht
  have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht hc.le)
    (rpow_nonneg ha₀.le (-1/6:ℝ))
  have hadd : e+(-1/6:ℝ) = -1/64 := by unfold e; ring
  rwa [mul_inv_cancel₀ hc.ne',one_mul,mul_assoc,← rpow_add ha₀,hadd] at h


theorem eventually_strict_near_diagonal_centered (q : CaseSequence r)
    (hr : Regime s M) (hc : CountWindow s true) (hd : HeadRoom s true)
    (ha : Tendsto (fun t => (q t).a) atTop atTop) (hq : ∀ t, (q t).Normal)
    (hk : UpperBound (fun t => (q t).scale) (fun t => (q t).k))
    (hscale : UpperBound (fun t => (q t).scale) (fun t => (q t).a))
    (hH : UpperBound (fun t => (q t).hScale) (fun t => log (q t).a))
    (hpole : ∀ᶠ t in atTop, ((q t).a:ℝ)^(-1/64:ℝ) ≤ 1-exp (s t).u)
    (hdata : ∀ᶠ t in atTop, (q t).Legal ∧ ActiveReal.Centered (q t) (q t).b (q t).a (s t))
    (hsmall : ∀ᶠ t in atTop, (((q t).b-(q t).a:ℕ):ℝ) ≤ ((q t).a:ℝ)^(1/16:ℝ))
    (hGain : ∀ᶠ t in atTop, ((q t).a:ℝ)^(-1/6:ℝ) ≤
      finiteAction (q t) (q t).b (q t).a (s t).u (s t).z.v -
        finiteAction (q t) (q t).a (q t).b (s t).u (s t).z.v) :
    ∀ᶠ t in atTop, (q t).sourceMultiplicity < (q t).targetMultiplicity := by
  have hcenter := hdata.mono fun _ h => h.2
  have ht := eventually_centered_shellEstimate (b:=fun t => (q t).a) q ha hq hk hscale hH hr hcenter
    (Eventually.of_forall fun t => (q t).a_le_b)
    (Eventually.of_forall fun t => by
      simp only [Nat.sub_self,Nat.cast_zero]
      positivity) hpole
  have hs := eventually_centered_shellEstimate (b:=fun t => (q t).b) q ha hq hk hscale hH hr hcenter
    (Eventually.of_forall fun _ => le_rfl) hsmall hpole
  refine eventually_strict_near_diagonal q hr hc hd ha hdata (ht.and hs) ?_
  filter_upwards [hGain] with t hg
  have he := same_point_gain (q t) (q t).b (q t).a (q t).b (s t).u (s t).z.v
  linarith only [hg,he]


end
end Foulkes.FixedScale.Transition.ActiveLocal
