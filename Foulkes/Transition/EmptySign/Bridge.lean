import Foulkes.Transition.EmptySign.PhaseRange
import Foulkes.Transition.EmptyTaylor.Axis
import Foulkes.Transition.CountProfile

namespace Foulkes.FixedScale.Transition.EmptySign

open Finset Real Spatial Filter Topology
noncomputable section

variable {r a b : ℕ}

@[simp] theorem axisInsertion_eq_axisDifference (q : Configuration r) (p s : ℂ) :
    axisInsertion q.a q.b p s = EmptyTaylor.axisDifference q p s := rfl

theorem complexInsertion_eq_mixedPressure_sub (q : Configuration r)
    (p : Fin (r+2) → ℂ) (s ξ : ℂ) :
    complexInsertion q.a q.b p s ξ =
      EmptyCenter.mixedPressure q 0 s ξ p-EmptyCenter.mixedPressure q 1 s ξ p := by
  rw [EmptyCenter.mixedPressure_eq,EmptyCenter.mixedPressure_eq]
  simp [complexInsertion,complexCountInsertion,complexMixedAxisPressure,complexMixedColorPressure]
  ring

private theorem axisInsertion_ofReal (hab : a ≤ b) {v s : ℝ} (hv : v < 0)
    (hs : s < (a:ℝ)+1) :
    axisInsertion a b (v:ℂ) (s:ℂ) = ((axisLogReal v a b s-axisLogReal v b a s:ℝ):ℂ) := by
  rw [axisInsertion,axisLogComplex_swap _ hab,axisLogReal_swap _ hab]
  unfold axisNumeratorAt
  rw [← sum_sub_distrib,Complex.ofReal_sum]
  apply sum_congr rfl
  intro i _
  change Complex.log (1-Complex.exp ((v:ℂ)*((a:ℂ)+i+1-0-0))) -
      Complex.log (1-Complex.exp ((v:ℂ)*((a:ℂ)+i+1-0-(s:ℂ)))) =
    ((log (1-exp (v*((a+i:ℕ)-0+1))) - log (1-exp (v*((a+i:ℕ)-s+1))):ℝ):ℂ)
  rw [Complex.ofReal_sub]
  have hEq (z : ℝ) (hz : z ≤ s ∨ z = 0) :
      Complex.log (1-Complex.exp ((v:ℂ)*((a:ℂ)+i+1-(z:ℂ)))) =
        (log (1-exp (v*((a:ℝ)+i-z+1))):ℝ) := by
    have hu : 0 < (a:ℝ)+i-z+1 := by
      rcases hz with h|rfl
      · linarith only [h,hs,Nat.cast_nonneg (α:=ℝ) i]
      · linarith only [Nat.cast_nonneg (α:=ℝ) a,Nat.cast_nonneg (α:=ℝ) i]
    rw [show (v:ℂ)*((a:ℂ)+i+1-(z:ℂ)) = ((v*((a:ℝ)+i-z+1):ℝ):ℂ) by push_cast; ring,
      ← Complex.ofReal_exp,← Complex.ofReal_one,← Complex.ofReal_sub,
      Complex.ofReal_log (sub_pos.mpr (exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos hv hu))).le]
  simpa only [Nat.cast_add,sub_zero,Complex.ofReal_zero] using
    congrArg₂ HSub.hSub (hEq 0 (Or.inr rfl)) (hEq s (Or.inl le_rfl))

theorem colorPressure_ofReal (d : ℕ) {w : Fin (r+2) → ℝ} {ξ : ℝ}
    (hw : ∀ i, w i < 0) (hξ : ξ ≤ 0) :
    complexPositiveCountPressure d (fun i => Complex.exp (w i:ℂ)) (Complex.exp (ξ:ℂ)) =
      (positiveCountPressure d (fun i => exp (w i)) ξ:ℂ) := by
  simp only [complexPositiveCountPressure,positiveCountPressure,Complex.ofReal_sum,Complex.ofReal_neg]
  apply sum_congr rfl
  intro i _
  have hu : (1:ℝ)-exp ξ*positiveWeight (fun i => exp (w i)) i > 0 := by
    rw [← exp_positiveSpatialLog,← exp_add]
    exact sub_pos.mpr (exp_lt_one_iff.mpr (add_neg_of_nonpos_of_neg hξ (positiveSpatialLog_neg w hw i)))
  rw [Complex.ofReal_log hu.le]
  simp only [positiveWeight,Complex.ofReal_one,Complex.ofReal_sub,Complex.ofReal_mul,
    Complex.ofReal_exp,Complex.ofReal_prod,Complex.ofReal_pow]

theorem complexInsertion_ofReal (hab : a ≤ b) {w : Fin (r+2) → ℝ} {s ξ : ℝ}
    (hw : ∀ i, w i < 0) (hξ : ξ ≤ 0) (hs : s < (a:ℝ)+1) :
    complexInsertion a b (fun i => (w i:ℂ)) (s:ℂ) (ξ:ℂ) = (insertion a b w s ξ:ℂ) := by
  change axisInsertion a b (w 0:ℂ) (s:ℂ) -
    (complexPositiveCountPressure b (fun i => Complex.exp (w i:ℂ)) (Complex.exp (ξ:ℂ)) -
      complexPositiveCountPressure a (fun i => Complex.exp (w i:ℂ)) (Complex.exp (ξ:ℂ))) = _
  rw [axisInsertion_ofReal hab (hw 0) hs,colorPressure_ofReal b hw hξ,colorPressure_ofReal a hw hξ]
  simp only [insertion,Complex.ofReal_sub]

/-- The reference in the phase estimate is supplied directly by the
standard sequence conditions for the transition region. -/
theorem eventually_reference_geometry (q : CaseSequence r) (ref : ∀ t, ActiveReal.Reference (q t))
    (ha : Tendsto (fun t => (q t).a) atTop atTop) (hn : ∀ t, (q t).Normal)
    (hm : Tendsto (fun t => (q t).m/((q t).a:ℝ)^2) atTop (𝓝 0))
    (hk : UpperBound (fun t => (q t).scale) (fun t => (q t).k)) :
    ∃ C > (0:ℝ), ∀ᶠ t in atTop,
      2^(r+3) < ActiveReal.loads (q t) 0 ∧
        Geometry (q t) (ref t).v C ∧ (q t).scale ≤ C*volume (ref t).v := by
  obtain ⟨K,hK,hk⟩ := hk
  obtain ⟨C,hC,h⟩ := ActiveReal.saddle_geometry r 0 hK
  refine ⟨C,hC,?_⟩
  filter_upwards [hk,ActiveReal.eventually_regular ha hn hm 0] with t hkt hr
  have hw := (hr (q t).a le_rfl).lower
  obtain ⟨hvol,hvol',hL,hU,hTail,hFirst⟩ :=
    h (q t) (ref t) (hn t) hkt hw (by norm_num : -(0:ℝ) ≤ 0)
  exact ⟨hw,⟨hL.trans (mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) hC.le),
    hU, fun i => hTail i.succ (Fin.succ_ne_zero _),hvol',hFirst⟩,hvol⟩

theorem eventually_insertion_phase_of_transition (q : CaseSequence r)
    (ref : ∀ t, ActiveReal.Reference (q t)) (ν : ℕ → Fin (r+2) → ℝ) (s₀ : ℕ → ℝ)
    {ε η κ : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1/64) (hη : 0 < η) (hκ : 0 ≤ κ)
    (ha : Tendsto (fun t => (q t).a) atTop atTop) (hn : ∀ t, (q t).Normal)
    (hm : Tendsto (fun t => (q t).m/((q t).a:ℝ)^2) atTop (𝓝 0))
    (hk : UpperBound (fun t => (q t).scale) (fun t => (q t).k))
    (hscale : UpperBound (fun t => (q t).scale) (fun t => (q t).a))
    (hH : UpperBound (fun t => (q t).hScale) (fun t => log (q t).a))
    (hclose : ∀ᶠ t in atTop, ∀ i, |ν t i-(ref t).v i| ≤ slack (ref t).v i/4)
    (hcount : ∀ᶠ t in atTop, 0 ≤ s₀ t ∧ s₀ t ≤ (1-η)*(q t).a) :
    ∃ D > (0:ℝ), ∀ᶠ t in atTop, ∀ V : LargeBox.Phases r, ‖V‖ ≤ ((q t).a:ℝ)^ε →
      ∀ p ∈ EmptyComplex.actualDisk (ref t).v (ν t) (((q t).a:ℝ)^(-ε)),
      ∀ s ξ : ℂ, ‖s-(s₀ t:ℂ)‖ ≤ κ*(q t).aScale → ξ.re ≤ 1 →
      ‖complexInsertion (q t).a (q t).b (EmptyCenter.move p (referenceAngle (ref t) V)) s ξ-
        complexInsertion (q t).a (q t).b p s ξ‖ ≤
        D*((q t).a:ℝ)^(-3/8:ℝ)*omega (q t) (ν t 0) (s₀ t) := by
  obtain ⟨C,hC,hgeo⟩ := eventually_reference_geometry q ref ha hn hm hk
  exact eventually_insertion_phase_of_reference q ref ν s₀ hε hε' hη hκ hC ha hn hscale hH
    (hScale_tendsto_atTop q hn hm) (hgeo.mono fun _ h => h.1) (hgeo.mono fun _ h => h.2) hclose hcount

end
end Foulkes.FixedScale.Transition.EmptySign
