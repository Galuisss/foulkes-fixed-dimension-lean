import Foulkes.Transition.EmptyExpansion.Series
import Foulkes.Transition.EmptyCurve.Path
import Foulkes.Transition.EmptySign.Bridge

namespace Foulkes.FixedScale.Transition.EmptyExpansion
open Filter Topology Finset Real CountCurve
noncomputable section
variable {r k : ℕ}
open EmptyCenter EmptyMoments EmptyTaylor EmptySign EmptyCurve EmptyLocal Spatial
open LargeBox (Phases)
open LargeBox.Saddle (chord norm_chord)
variable (x : Sample r) (q : Configuration r) (t : ℝ) (ν : Fin (r+2) → ℝ) (s ξ : ℝ)

theorem axisReal {v s : ℝ} {d n : ℕ} (hv : v < 0) (hs : s < (n:ℝ)+1) :
    axisLogComplex v d n 0 (s:ℂ) = (axisLogReal v d n s:ℂ) := by
  have ha (a b : ℕ) (z : ℝ) (hz : z < (a:ℝ)+1) :
      Complex.log (1-Complex.exp ((v:ℂ)*((a:ℂ)+b+1-(0:ℝ)-(z:ℂ)))) =
        (log (1-exp (v*(((a+b:ℕ):ℝ)-z+1))):ℂ) := by
    have hp : 0 < ((a+b:ℕ):ℝ)-z+1 := by
      rw [Nat.cast_add];linarith only [hz,Nat.cast_nonneg (α:=ℝ) b]
    rw [Complex.ofReal_log (sub_pos.mpr (exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos hv hp))).le]
    push_cast;ring_nf
  rw [axisLogComplex,axisNumeratorAt,axisNumeratorAt,← sum_sub_distrib,
    axisLogReal,Complex.ofReal_sum]
  apply sum_congr rfl
  intro i _
  rw [Complex.ofReal_sub,ha n i s hs]
  congr 1
  simpa only [Nat.zero_add,Complex.ofReal_zero] using! ha 0 i 0 (by norm_num)

theorem real_pressure (hv : ∀ i,ν i < 0) (hs : s < (q.a:ℝ)+1) (hξ : ξ ≤ 0) :
    mixedPressure q t s ξ (base ν) =
      Complex.ofReal (mixedAxisPressure q (ν 0) t s +
        mixedColorPressure q t (fun i => exp (ν i)) ξ) := by
  have hsb := hs.trans_le (add_le_add (Nat.cast_le.mpr q.a_le_b) le_rfl)
  rw [mixedPressure_eq,complexMixedAxisPressure,complexMixedColorPressure]
  simp only [base,axisReal (hv 0) hs,axisReal (hv 0) hsb,
    colorPressure_ofReal _ hv hξ,mixedAxisPressure,mixedColorPressure]
  push_cast
  rfl

def carrier (s ξ : ℂ) (p : Fin (r+2) → ℂ) (v : Phases r) :=
  Complex.exp (mixedCenter q t s ξ p (x.phi false v)) * chord (x.inversionPhase false v)

def change (s ξ : ℂ) (p : Fin (r+2) → ℂ) (v : Phases r) (k : ℕ) :=
  inserted q t s ξ (move p (x.phi false v)) k - complexInsertion q.a q.b p s ξ

def correctionTerm (s ξ : ℂ) (p : Fin (r+2) → ℂ) (v : Phases r) (k : ℕ) (ω : ℝ) :=
  carrier x q t s ξ p v * (change x q t s ξ p v k/(ω:ℂ))

def total (v : Phases r) (k : ℕ) :=
  Complex.exp (mixedPressure q t s ξ (move (base ν) (x.phi false v))-(s:ℂ)*ξ) *
    inserted q t s ξ (move (base ν) (x.phi false v)) k

def work := mixedAxisPressure q (ν 0) t s+
  mixedColorPressure q t (fun i => exp (ν i)) ξ-s*ξ

def oscillation (v : Phases r) := Complex.exp (-(Complex.I*((∑ i, (x.L i:ℝ)*x.phi false v i):ℝ)))

theorem sum_phase (v : Phases r) :
    ∑ i, x.w i*x.phi false v i =
      (∑ i, (x.L i:ℝ)*x.phi false v i) + x.inversionPhase false v := by
  simp [Sample.w,Sample.inversionPhase,add_mul,sum_add_distrib]

theorem stationary_carrier (hv : ∀ i,ν i < 0) (hs : s < (q.a:ℝ)+1) (hξ : ξ ≤ 0)
    (hw : ∀ i,mixedSpatialLoad q t s ξ ν i = x.w i) (v : Phases r) :
    Complex.exp (mixedPressure q t s ξ (move (base ν) (x.phi false v))-(s:ℂ)*ξ) *
      oscillation x v =
      (exp (work q t ν s ξ):ℂ)*carrier x q t s ξ (base ν) v := by
  rw [carrier,mixedCenter_stationary q t s ξ ν _ x.w hw,real_pressure q t ν s ξ hv hs hξ,
    sum_phase,oscillation,chord,Complex.ofReal_exp,← Complex.exp_add,← Complex.exp_add,
    ← Complex.exp_add]
  unfold work
  congr 1
  push_cast; ring

theorem normalized_total (hv : ∀ i,ν i < 0) (hs : s < (q.a:ℝ)+1) (hξ : ξ ≤ 0)
    (hw : ∀ i,mixedSpatialLoad q t s ξ ν i = x.w i)
    {ω : ℝ} (hω : ω = insertion q.a q.b ν s ξ) (hp : 0 < ω) (v : Phases r) (k : ℕ) :
    total x q t ν s ξ v k * oscillation x v /
      Complex.ofReal (exp (work q t ν s ξ)*ω) =
      carrier x q t s ξ (base ν) v + correctionTerm x q t s ξ (base ν) v k ω := by
  have he : complexInsertion q.a q.b (base ν) s ξ = (ω:ℂ) := by
    rw [hω];exact complexInsertion_ofReal q.a_le_b hv hξ hs
  rw [total,mul_right_comm,stationary_carrier x q t ν s ξ hv hs hξ hw,Complex.ofReal_mul,
    correctionTerm,change,he]
  have ha := Complex.ofReal_ne_zero.mpr (exp_pos (work q t ν s ξ)).ne'
  have hb := Complex.ofReal_ne_zero.mpr hp.ne'
  field_simp
  ring

theorem real_approximation {κ e E : ℝ}
    (h : PathPoint q x κ e t ν s) (hk : 0 ≤ κ) (ht : t ∈ Set.Icc (0:ℝ) 1)
    {J k : ℕ} {ω : ℝ} (hω : ω = actualInsertion q ν s t) (hp : 0 < ω) (v : Phases r)
    (he : ‖negativeDerivativeKernel q J t (mixedPoint ν (x.phi false v)) -
        total x q t ν s (tilt q ν s t) v k‖ ≤ E*exp (work q t ν s (tilt q ν s t))) :
    ‖actualAmplitudeAt x ν q J t (EmptyEndpoints.action q x.w ν s t) ω v -
      carrier x q t s (tilt q ν s t) (base ν) v -
      correctionTerm x q t s (tilt q ν s t) (base ν) v k ω‖ ≤ E/ω := by
  let ξ := tilt q ν s t
  have hl : EmptyEndpoints.action q x.w ν s t + ∑ i, x.w i*ν i = work q t ν s ξ := sub_add_cancel _ _
  have hs : s < (q.a:ℝ)+1 := by nlinarith only [h.count.2,mul_nonneg hk q.a_pos.le]
  have hu : ξ ≤ 0 := interpolatedCountTilt_nonpos (h.neg 0) ht hs
    (hs.trans_le (add_le_add (Nat.cast_le.mpr q.a_le_b) le_rfl))
  rw [sub_sub,← normalized_total x q t ν s ξ h.neg hs hu h.loads hω hp,
    actualAmplitudeAt,hl]
  change ‖_ * oscillation x v / _ - _ * oscillation x v / _‖ ≤ _
  rw [← sub_div,← sub_mul,norm_div,norm_mul,Complex.norm_real,norm_eq_abs,
    abs_of_pos (mul_pos (exp_pos _) hp)]
  have hn : ‖oscillation x v‖ = 1 := by simp [oscillation,Complex.norm_exp]
  rw [hn,mul_one]
  refine (div_le_div_of_nonneg_right he (mul_pos (exp_pos _) hp).le).trans_eq ?_
  have := exp_pos (work q t ν s ξ)
  unfold ξ at *
  field_simp

end
end Foulkes.FixedScale.Transition.EmptyExpansion
