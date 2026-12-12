import Foulkes.Transition.EmptyMoments.Cauchy
import Mathlib.Analysis.Calculus.FDeriv.Analytic

namespace Foulkes.FixedScale.Transition.EmptyMoments

open Finset Filter Topology EmptyCenter
open scoped Classical

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private def countPartial (F : E × ℂ → ℂ) (u : E × ℂ) : ℂ := fderiv ℂ F u (0,1)

private theorem analyticAt_countPartial {F : E × ℂ → ℂ} {u : E × ℂ} (hf : AnalyticAt ℂ F u) :
    AnalyticAt ℂ (countPartial F) u :=
  ((ContinuousLinearMap.apply ℂ ℂ ((0,1):E × ℂ)).analyticAt (fderiv ℂ F u)).comp hf.fderiv

private theorem analyticAt_iterate_countPartial {F : E × ℂ → ℂ} {u : E × ℂ} (hf : AnalyticAt ℂ F u) (k : ℕ) :
    AnalyticAt ℂ ((countPartial^[k]) F) u := by
  induction k with
  | zero => simpa only [Function.iterate_zero, id_eq] using hf
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact analyticAt_countPartial ih

private theorem iteratedDeriv_eq_iterate_countPartial {F : E × ℂ → ℂ} (k : ℕ) {u : E × ℂ}
    (hf : AnalyticAt ℂ F u) : iteratedDeriv k (fun w ↦ F (u.1,w)) u.2 = (countPartial^[k]) F u := by
  induction k generalizing u with
  | zero => cases u; rfl
  | succ k ih =>
    have hFiber : Tendsto (fun w : ℂ ↦ (u.1,w)) (𝓝 u.2) (𝓝 u) := by
      have h : Continuous (fun w : ℂ ↦ (u.1,w)) := continuous_const.prodMk continuous_id
      simpa only [Prod.eta] using (h.continuousAt (x:=u.2)).tendsto
    have hEq : iteratedDeriv k (fun w ↦ F (u.1,w)) =ᶠ[𝓝 u.2]
        fun w ↦ (countPartial^[k]) F (u.1,w) := by
      filter_upwards [hFiber.eventually hf.eventually_analyticAt] with w hw
      exact ih hw
    rw [iteratedDeriv_succ,Filter.EventuallyEq.deriv_eq hEq,Function.iterate_succ_apply']
    have he := (analyticAt_iterate_countPartial hf k).differentiableAt.hasFDerivAt
    have hLine : HasDerivAt (fun w : ℂ ↦ (u.1,w)) ((0,1):E × ℂ) u.2 :=
      (hasDerivAt_const u.2 u.1).prodMk (hasDerivAt_id u.2)
    exact (he.comp_hasDerivAt u.2 hLine).deriv

/-- A derivative along the count coordinate of a jointly analytic function
is analytic in the remaining parameters. -/
theorem analyticAt_iteratedDeriv_count {F : E × ℂ → ℂ} {u : E}
    (hf : AnalyticAt ℂ F (u,0)) (k : ℕ) :
    AnalyticAt ℂ (fun x ↦ iteratedDeriv k (fun w ↦ F (x,w)) 0) u := by
  have hLine : AnalyticAt ℂ (fun x : E ↦ (x,(0:ℂ))) u := analyticAt_id.prod analyticAt_const
  have hG : AnalyticAt ℂ (fun x : E ↦ (countPartial^[k]) F (x,0)) u :=
    (analyticAt_iterate_countPartial hf k).comp_of_eq hLine rfl
  refine hG.congr ?_
  filter_upwards [hLine.continuousAt.tendsto.eventually hf.eventually_analyticAt] with z hz
  exact (iteratedDeriv_eq_iterate_countPartial k hz).symm

variable {r : ℕ}

private theorem analyticAt_positivePressure {u : E} {p : E → Fin (r+2) → ℂ} {ξ : E → ℂ}
    (hp : AnalyticAt ℂ p u) (hξ : AnalyticAt ℂ ξ u) (d : ℕ)
    (ha : ∀ i : PositiveAlphabet r d, ‖Complex.exp (ξ u)*positiveWeight (radii (p u)) i‖ < 1) :
    AnalyticAt ℂ (fun z ↦ complexPositiveCountPressure d (radii (p z)) (Complex.exp (ξ z))) u := by
  unfold complexPositiveCountPressure
  apply ContDiffAt.analyticAt
  apply ContDiffAt.sum
  intro i _
  have hWeight : AnalyticAt ℂ (fun z ↦ positiveWeight (radii (p z)) i) u := by
    unfold positiveWeight radii
    have hProduct (S : Finset (Fin (r+2))) : AnalyticAt ℂ
        (fun z ↦ ∏ k ∈ S, Complex.exp (p z k) ^ i.val.2.val k) u := by
      induction S using Finset.induction_on with
      | empty => simpa only [prod_empty] using (analyticAt_const : AnalyticAt ℂ (fun _ : E ↦ (1:ℂ)) u)
      | insert j S hj ih =>
        simp only [prod_insert hj]
        exact ((analyticAt_cexp.comp ((analyticAt_pi_iff.mp hp) j)).pow _).mul ih
    exact hProduct univ
  have hz := (analyticAt_cexp.comp hξ).mul hWeight
  have hlog : 1-Complex.exp (ξ u)*positiveWeight (radii (p u)) i ∈ Complex.slitPlane := by
    apply Complex.mem_slitPlane_of_norm_lt_one (z:= -(Complex.exp (ξ u)*positiveWeight (radii (p u)) i))
    simpa only [norm_neg] using ha i
  exact ((analyticAt_const.sub hz).clog hlog).neg.contDiffAt

private theorem analyticAt_pressure {u : E} {p : E → Fin (r+2) → ℂ} {ξ : E → ℂ}
    (hp : AnalyticAt ℂ p u) (hξ : AnalyticAt ℂ ξ u) (q : Configuration r) (t : ℝ)
    (ha : ∀ i : PositiveAlphabet r q.a, ‖Complex.exp (ξ u)*positiveWeight (radii (p u)) i‖ < 1)
    (hb : ∀ i : PositiveAlphabet r q.b, ‖Complex.exp (ξ u)*positiveWeight (radii (p u)) i‖ < 1) :
    AnalyticAt ℂ (fun z ↦ pressure q t (ξ z) (p z)) u := by
  exact (analyticAt_const.mul (analyticAt_positivePressure hp hξ q.a ha)).add
    (analyticAt_const.mul (analyticAt_positivePressure hp hξ q.b hb))

private theorem analyticAt_joint_center {u : E} {p : E → Fin (r+2) → ℂ} {ξ s : E → ℂ}
    (hp : AnalyticAt ℂ p u) (hξ : AnalyticAt ℂ ξ u) (hs : AnalyticAt ℂ s u) (q : Configuration r) (t : ℝ)
    (ha : ∀ i : PositiveAlphabet r q.a, ‖Complex.exp (ξ u)*positiveWeight (radii (p u)) i‖ < 1)
    (hb : ∀ i : PositiveAlphabet r q.b, ‖Complex.exp (ξ u)*positiveWeight (radii (p u)) i‖ < 1) :
    AnalyticAt ℂ (fun z : E × ℂ ↦ center q t (s z.1) (ξ z.1) (p z.1) z.2) (u,0) := by
  have hp' := hp.comp (analyticAt_fst (𝕜:=ℂ) (p:=(u,(0:ℂ))))
  have hξ' := hξ.comp (analyticAt_fst (𝕜:=ℂ) (p:=(u,(0:ℂ))))
  have hs' := hs.comp (analyticAt_fst (𝕜:=ℂ) (p:=(u,(0:ℂ))))
  have hZ : AnalyticAt ℂ (fun z : E × ℂ ↦ ξ z.1+z.2) (u,0) := hξ'.add analyticAt_snd
  have hP := analyticAt_pressure hp' hZ q t (by simpa using ha) (by simpa using hb)
  exact (hP.sub (analyticAt_pressure hp' hξ' q t ha hb)).sub (hs'.mul analyticAt_snd)

/-- The centered moments are holomorphic in the complex saddle data.
The disk need only be admissible at the parameter point under study. -/
theorem analyticAt_center_moment {u : E} {p : E → Fin (r+2) → ℂ} {ξ s : E → ℂ}
    (hp : AnalyticAt ℂ p u) (hξ : AnalyticAt ℂ ξ u) (hs : AnalyticAt ℂ s u) (q : Configuration r) (t : ℝ)
    (ha : ∀ i : PositiveAlphabet r q.a, ‖Complex.exp (ξ u)*positiveWeight (radii (p u)) i‖ < 1)
    (hb : ∀ i : PositiveAlphabet r q.b, ‖Complex.exp (ξ u)*positiveWeight (radii (p u)) i‖ < 1) (k : ℕ) :
    AnalyticAt ℂ (fun z ↦ iteratedDeriv k (fun w ↦ Complex.exp (center q t (s z) (ξ z) (p z) w)) 0) u :=
  analyticAt_iteratedDeriv_count ((analyticAt_cexp).comp (analyticAt_joint_center hp hξ hs q t ha hb)) k

/-- The same pointwise holomorphy holds with the actual shell insertion. -/
theorem analyticAt_center_shell_moment {u : E} {p : E → Fin (r+2) → ℂ} {ξ s : E → ℂ}
    (hp : AnalyticAt ℂ p u) (hξ : AnalyticAt ℂ ξ u) (hs : AnalyticAt ℂ s u) (q : Configuration r) (t : ℝ)
    (ha : ∀ i : PositiveAlphabet r q.a, ‖Complex.exp (ξ u)*positiveWeight (radii (p u)) i‖ < 1)
    (hb : ∀ i : PositiveAlphabet r q.b, ‖Complex.exp (ξ u)*positiveWeight (radii (p u)) i‖ < 1) (k : ℕ) :
    AnalyticAt ℂ (fun z ↦ iteratedDeriv k
      (fun w ↦ Complex.exp (center q t (s z) (ξ z) (p z) w)*shell q (ξ z+w) (p z)) 0) u := by
  have hc := analyticAt_cexp.comp (analyticAt_joint_center hp hξ hs q t ha hb)
  have hp' := hp.comp (analyticAt_fst (𝕜:=ℂ) (p:=(u,(0:ℂ))))
  have hξ' := hξ.comp (analyticAt_fst (𝕜:=ℂ) (p:=(u,(0:ℂ))))
  have hZ : AnalyticAt ℂ (fun z : E × ℂ ↦ ξ z.1+z.2) (u,0) := hξ'.add analyticAt_snd
  have hS := (analyticAt_positivePressure hp' hZ q.b (by simpa using hb)).sub
    (analyticAt_positivePressure hp' hZ q.a (by simpa using ha))
  exact analyticAt_iteratedDeriv_count (hc.mul hS) k

end
end Foulkes.FixedScale.Transition.EmptyMoments
