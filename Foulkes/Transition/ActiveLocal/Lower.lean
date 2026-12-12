import Foulkes.Transition.ActiveLocal.Coefficient
import Foulkes.Transition.ActiveLocal.Estimate
import Foulkes.Transition.ActiveGapReal.Pressure

namespace Foulkes.FixedScale.Transition.ActiveLocal

open Finset Real Filter Topology Spatial ActiveGapReal ActiveShell Foulkes.Finite
open scoped Classical
noncomputable section

variable {r : ℕ}

theorem exp_finiteAction_le_M (q : Configuration r) (x : Sample r) (hq : q.Legal)
    {n : ℕ} (hn : q.a ≤ n) (hu : x.u < 0) (hx : ActiveReal.Centered q n q.a x)
    (hw : x.w 0 ≤ (x.d:ℝ)^2)
    (hm : exp (-log (x.d:ℝ)) ≤
      (∫ v, insertedKernel x (insertion x.d x.d x.u) v).re) :
    exp (finiteAction q n q.a x.u x.z.v - lossDegree r*log q.a) ≤ q.M n q.a := by
  have hL : ∀ i, x.L i = q.rows i.succ+weightStaircase (r+2) i := by
    rw [hx.index]
    intro i
    rfl
  have hW : x.w = ActiveReal.loads q := by
    unfold Sample.w ActiveReal.loads
    rw [hx.index]
  have hpoly := x.inversionPrefactor_polynomial true (hx.index ▸ ActiveReal.indices_strict q) hw
  have hP : exp (finiteAction q n q.a x.u x.z.v - 2*(Sample.prefactorDegree r:ℝ)*log q.a) ≤
      fullPrefactor x n q.a := by
    refine le_trans (le_trans ?_ hpoly) ?_
    · apply le_of_eq
      congr 1
      have hi : x.inversionPressure = finitePressure q.a x.u x.z.v :=
        congrArg (fun d => finitePressure d x.u x.z.v) hx.degree
      rw [hi,hW,hx.count,congrArg (fun d : ℕ => log (d:ℝ)) hx.degree]
      simp only [finiteAction,objective,finitePressure,ite_true,mul_neg,sum_neg_distrib]
      ring
    · rw [← hx.count,← hx.degree]
      exact inversionPrefactor_le_fullPrefactor x hu
  rw [M_eq_shellInsertion x q hq hu hn le_rfl hx.degree (by rw [hx.count,hx.degree]) hL]
  have hmass : exp (-log (q.a:ℝ)) ≤ (∫ v, insertedKernel x (insertion x.d q.a x.u) v).re := by
    simpa only [hx.degree] using hm
  refine le_trans (le_of_eq ?_) (mul_le_mul hP hmass (exp_pos _).le (fullPrefactor_pos x hu _ _).le)
  rw [← exp_add]
  congr 1
  unfold lossDegree
  ring

theorem eventually_exp_finiteAction_le_M {s : ℕ → Sample r} {M : ℝ}
    (q : CaseSequence r) (n : ℕ → ℕ)
    (hr : Regime s M) (hc : CountWindow s true) (hd : HeadRoom s true)
    (ha : Tendsto (fun t => (s t).d) atTop atTop)
    (hneg : ∀ᶠ t in atTop, (s t).u < 0)
    (hdata : ∀ᶠ t in atTop, (q t).Legal ∧ (q t).a ≤ n t ∧ ActiveReal.Centered (q t) (n t) (q t).a (s t))
    (hw : ∀ᶠ t in atTop, (s t).w 0 ≤ ((s t).d:ℝ)^2)
    (ht : Tendsto (fun t => (∫ v, insertedKernel (s t) (insertion (s t).d (s t).d (s t).u) v) -
       ∫ v, (s t).inversionKernel true v) atTop (𝓝 0)) :
    ∀ᶠ t in atTop,
      exp (finiteAction (q t) (n t) (q t).a (s t).u (s t).z.v - lossDegree r*log (q t).a) ≤
        (q t).M (n t) (q t).a := by
  obtain ⟨c,hc',hm⟩ := eventually_inversion_mass_pos hr hc hd
  have hdecay : Tendsto (fun t => exp (-log ((s t).d:ℝ))) atTop (𝓝 0) := by
    refine (tendsto_natCast_atTop_atTop.comp ha).inv_tendsto_atTop.congr' ?_
    filter_upwards [ha.eventually_gt_atTop 0] with t ht
    rw [exp_neg, exp_log (Nat.cast_pos.mpr ht)]
    rfl
  have hh := (Complex.continuous_re.tendsto _).comp ht
  rw [Complex.zero_re] at hh
  filter_upwards [hm,hneg,hdata,hw,hdecay.eventually (gt_mem_nhds (half_pos hc')),
    hh.eventually (lt_mem_nhds (by linarith only [hc'] : -c/2 < (0:ℝ)))]
    with t hm hneg hdata hw hdecay hh
  refine exp_finiteAction_le_M (q t) (s t) hdata.1 hdata.2.1 hneg hdata.2.2 hw ?_
  simp only [Function.comp_apply,Complex.sub_re] at hh
  linarith only [hm,hdecay,hh]

end
end Foulkes.FixedScale.Transition.ActiveLocal
