import Foulkes.Transition.EmptyCurve.Action
import Foulkes.Transition.EmptyEndpoints.Assemble
import Foulkes.Transition.EmptyLocal.Actual

namespace Foulkes.FixedScale.Transition.EmptyCurve

open Real Filter Topology Spatial MeasureTheory Set Foulkes.Finite
open scoped Topology
noncomputable section

def actualInsertion {r : ℕ} (q : Configuration r) (w : Fin (r+2) → ℝ) (s θ : ℝ) : ℝ :=
  EmptySign.insertion q.a q.b w s (interpolatedCountTilt q.a q.b (w 0) θ s)

def actualIntegral {r : ℕ} (q : Configuration r) (J : ℕ) (z : Sample r)
    (w : Fin (r+2) → ℝ) (s θ : ℝ) : ℝ :=
  (∫ V, EmptyLocal.actualKernelAt z w q J θ
    (EmptyEndpoints.action q z.w w s θ) (actualInsertion q w s θ) V).re

def ActualIntegralBound {r : ℕ} (q : CaseSequence r) (J : ℕ → ℕ) (z : ℕ → Sample r)
    (w : ℕ → ℝ → Fin (r+2) → ℝ) (s : ℕ → ℝ → ℝ) : Prop :=
  ∃ c > (0:ℝ), ∀ᶠ n in atTop, ∀ θ ∈ Icc (0:ℝ) 1,
    c ≤ actualIntegral (q n) (J n) (z n) (w n θ) (s n θ) θ

/-- Positive subsequential limits for arbitrary mixing parameters imply a
uniform positive lower bound over the entire closed mixing interval. -/
theorem actualIntegralBound_of_subseq {r : ℕ} (q : CaseSequence r) (J : ℕ → ℕ) (z : ℕ → Sample r)
    (w : ℕ → ℝ → Fin (r+2) → ℝ) (s : ℕ → ℝ → ℝ)
    (h : ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ θ : ℕ → ℝ, (∀ n, θ n ∈ Icc (0:ℝ) 1) →
      ∃ (ψ : ℕ → ℕ), StrictMono ψ ∧ ∃ c > (0:ℝ),
        Tendsto (fun n => actualIntegral (q (φ (ψ n))) (J (φ (ψ n))) (z (φ (ψ n)))
          (w (φ (ψ n)) (θ (ψ n))) (s (φ (ψ n)) (θ (ψ n))) (θ (ψ n))) atTop (𝓝 c)) :
    ActualIntegralBound q J z w s := by
  unfold ActualIntegralBound
  by_contra! hf
  have hg (n : ℕ) : ∃ᶠ k in atTop, ∃ θ ∈ Icc (0:ℝ) 1,
      actualIntegral (q k) (J k) (z k) (w k θ) (s k θ) θ < 1/((n:ℝ)+1) := by
    simpa only [not_eventually,not_forall,not_le,and_assoc] using hf (1/((n:ℝ)+1)) (by positivity)
  obtain ⟨φ,hφ,hφ'⟩ := extraction_forall_of_frequently hg
  choose θ hθ hUpper using hφ'
  obtain ⟨ψ,hψ,c,hc,hlim⟩ := h φ hφ θ hθ
  have hsmall : Tendsto (fun n : ℕ => 1/((ψ n:ℝ)+1)) atTop (𝓝 0) := by
    simp only [one_div]
    exact (tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.comp hψ.tendsto_atTop)).inv_tendsto_atTop
  obtain ⟨n,hn,hn'⟩ := ((hlim.eventually (lt_mem_nhds (half_lt_self hc))).and
    (hsmall.eventually (gt_mem_nhds (half_pos hc)))).exists
  exact lt_asymm hn ((hUpper (ψ n)).trans hn')

/-- A positive normalized integral and inverse-polynomial real factors
give the actual derivative certificate, with both endpoint errors. -/
theorem eventually_emptyCount_of_actualIntegral {r : ℕ} (q : CaseSequence r) (J : ℕ → ℕ)
    (z : ℕ → Sample r) (w : ℕ → ℝ → Fin (r+2) → ℝ) (s : ℕ → ℝ → ℝ)
    (ha : Tendsto (fun n => (q n).a) atTop atTop) (hn : ∀ n, (q n).Normal)
    (hLegal : ∀ᶠ n in atTop, (q n).Legal)
    (hR : UpperBound (fun n => (q n).scale) (fun n => (q n).a))
    (hH : UpperBound (fun n => (q n).hScale) (fun n => log (q n).a))
    {C κ D E : ℝ} (hC : 0 < C) (hκ : 0 < κ)
    (hRef : ∀ᶠ n in atTop, (∀ i, (z n).z.v i < 0) ∧ volume (z n).z.v ≤ C*(q n).scale ∧
      (q n).m ≤ 2*(width (z n).z.v 0-1)*volume (z n).z.v)
    (hMixed : ∀ᶠ n in atTop, EmptyEndpoints.MixedEndpointData (q n) (J n) (z n).w (z n).z.v (w n) (s n) κ)
    (hCut : ∀ᶠ n in atTop, J n ≤ (q n).a)
    (hRow : ∀ᶠ n in atTop, ∀ i, (z n).L i = (q n).rows i.succ+weightStaircase (r+2) i)
    (hStat : ∀ᶠ n in atTop, ∀ θ ∈ Icc (0:ℝ) 1,
      HasDerivAt (fun u => EmptyEndpoints.action (q n) (z n).w (w n u) (s n u) u)
        (-(actualInsertion (q n) (w n θ) (s n θ) θ)) θ)
    (hGap : ∀ᶠ n in atTop, ∀ θ ∈ Icc (0:ℝ) 1, ((q n).a:ℝ)^(-D) ≤ actualInsertion (q n) (w n θ) (s n θ) θ)
    (hPref : ∀ᶠ n in atTop, ∀ θ ∈ Icc (0:ℝ) 1, ((q n).a:ℝ)^(-E) ≤ EmptyLocal.spatialPrefactorAt (z n) (w n θ))
    (hIntegral : ActualIntegralBound q J z w s) :
    ∀ᶠ n in atTop, Nonempty (EmptyCount (q n)) := by
  obtain ⟨c,hc,hIntegral⟩ := hIntegral
  let A (n : ℕ) (θ : ℝ) := axisLogReal (w n θ 0) (q n).a (q n).b (s n θ) -
    axisLogReal (w n θ 0) (q n).b (q n).a (s n θ)
  let B (n : ℕ) (θ : ℝ) :=
    let ξ := interpolatedCountTilt (q n).a (q n).b (w n θ 0) θ (s n θ)
    positiveCountPressure (q n).b (fun i => exp (w n θ i)) ξ -
      positiveCountPressure (q n).a (fun i => exp (w n θ i)) ξ
  let P (n : ℕ) (θ : ℝ) := EmptyLocal.spatialPrefactorAt (z n) (w n θ) *
    actualIntegral (q n) (J n) (z n) (w n θ) (s n θ) θ
  let δ (n : ℕ) := min 1 (min (((q n).a:ℝ)^(-D)) ((c/2)*((q n).a:ℝ)^(-E)))
  let G := max 0 (max D E)+1
  have hδ : ∀ᶠ n in atTop, ((q n).a:ℝ)^(-G) ≤ δ n := by
    have ha' : Tendsto (fun n => ((q n).a:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp ha
    filter_upwards [ha'.eventually_ge_atTop (2/c)] with n hnlarge
    have ha₁ : (1:ℝ) ≤ (q n).a := by exact_mod_cast ((by decide : 1 ≤ 2).trans (q n).a_ge_two)
    have hG₀ : 0 ≤ G := by unfold G; linarith only [le_max_left 0 (max D E)]
    have hGD : D ≤ G := by unfold G; linarith only [(le_max_left D E).trans (le_max_right 0 (max D E))]
    have hGE : E+1 ≤ G := by unfold G; linarith only [(le_max_right D E).trans (le_max_right 0 (max D E))]
    have hn' : ((q n).a:ℝ)⁻¹ ≤ c/2 := by
      rw [← one_div, div_le_iff₀ (q n).a_pos]
      have hd := (div_le_iff₀ hc).mp hnlarge
      linarith only [hd]
    refine le_min ((rpow_le_rpow_of_exponent_le ha₁ (neg_nonpos.mpr hG₀)).trans_eq (rpow_zero _))
      (le_min (rpow_le_rpow_of_exponent_le ha₁ (neg_le_neg hGD)) ?_)
    refine (rpow_le_rpow_of_exponent_le ha₁ (neg_le_neg hGE)).trans ?_
    rw [show -(E+1) = -E+(-1) by ring, rpow_add (q n).a_pos, rpow_neg_one, mul_comm]
    exact mul_le_mul_of_nonneg_right hn' (rpow_nonneg (q n).a_pos.le _)
  have hδ₀ (n : ℕ) : 0 < δ n :=
    lt_min zero_lt_one (lt_min (rpow_pos_of_pos (q n).a_pos _)
      (mul_pos (half_pos hc) (rpow_pos_of_pos (q n).a_pos _)))
  have hIns : ∀ᶠ n in atTop, ∀ θ ∈ Icc (0:ℝ) 1, B n θ+δ n ≤ A n θ ∧ 2*δ n ≤ P n θ := by
    filter_upwards [hGap,hPref,hIntegral] with n hg hp hi
    intro θ hθ
    have h1 : δ n ≤ ((q n).a:ℝ)^(-D) := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : δ n ≤ (c/2)*((q n).a:ℝ)^(-E) := (min_le_right _ _).trans (min_le_right _ _)
    have hI : ((q n).a:ℝ)^(-D) ≤ A n θ-B n θ := hg θ hθ
    have hP := mul_le_mul (hp θ hθ) (hi θ hθ) hc.le
      ((rpow_pos_of_pos (q n).a_pos _).le.trans (hp θ hθ))
    exact ⟨by linarith only [h1,hI], by dsimp only [P]; nlinarith only [h2,hP]⟩
  have hError : ∀ᶠ n in atTop, ∀ θ ∈ Icc (0:ℝ) 1,
      |deriv (CountCurve.curve (q n) (J n)) θ +
        P n θ*exp (EmptyEndpoints.action (q n) (z n).w (w n θ) (s n θ) θ)*(A n θ-B n θ)| ≤
      (P n θ*exp (EmptyEndpoints.action (q n) (z n).w (w n θ) (s n θ) θ)*(A n θ-B n θ))/2 := by
    filter_upwards [hMixed,hRow,hPref,hGap,hIns] with n hm hr hp hg hi
    intro θ hθ
    have hω : 0 < actualInsertion (q n) (w n θ) (s n θ) θ :=
      (rpow_pos_of_pos (q n).a_pos _).trans_le (hg θ hθ)
    have hlead : EmptyLocal.leadingAt (w n θ) ≠ 0 := by
      intro hz
      have hh := hp θ hθ
      simp only [EmptyLocal.spatialPrefactorAt,hz,mul_zero,zero_mul,zero_div] at hh
      exact (rpow_pos_of_pos (q n).a_pos _).not_ge hh
    have he := EmptyLocal.neg_deriv_eq_actualKernelAt (z n) (w n θ) (hm.neg θ hθ 0) hlead
      (q n) (J n) θ (EmptyEndpoints.action (q n) (z n).w (w n θ) (s n θ) θ)
      (actualInsertion (q n) (w n θ) (s n θ) θ) hr hω.ne'
    change -deriv (CountCurve.curve (q n) (J n)) θ =
      EmptyLocal.spatialPrefactorAt (z n) (w n θ) *
        exp (EmptyEndpoints.action (q n) (z n).w (w n θ) (s n θ) θ) *
        (A n θ-B n θ) * actualIntegral (q n) (J n) (z n) (w n θ) (s n θ) θ at he
    have hzero : deriv (CountCurve.curve (q n) (J n)) θ +
        P n θ*exp (EmptyEndpoints.action (q n) (z n).w (w n θ) (s n θ) θ)*(A n θ-B n θ) = 0 := by
      dsimp only [P]
      linear_combination -he
    have hP₀ : 0 ≤ P n θ := (by linarith only [hδ₀ n] : 0 ≤ 2*δ n).trans (hi θ hθ).2
    rw [hzero,abs_zero]
    exact div_nonneg (mul_nonneg (mul_nonneg hP₀ (exp_pos _).le) hω.le) (by norm_num)
  exact EmptyEndpoints.eventually_emptyCount_of_relative_derivative q J (fun n => (z n).w)
    (fun n => (z n).z.v) w s ha hn hLegal hR hH hC hκ hRef hMixed A B P δ hδ
    (hCut.mono fun _ h => ⟨h,min_le_left _ _⟩) hIns hStat hError

end
end Foulkes.FixedScale.Transition.EmptyCurve
