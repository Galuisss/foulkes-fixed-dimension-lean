import Foulkes.FixedScale.CountCurve
import Foulkes.FixedScale.SaddleTransfer

open Filter Topology Set
namespace Foulkes.FixedScale
noncomputable section
variable {r : ℕ}

/-- With an active count constraint either compare both endpoints at
one saddle, or compare the count cost and the new shell one step at a time. -/
structure CountSaddles (r : ℕ) where
  point : ℕ → ℕ → DiscretePoint r
  weight : Fin (r+3) → ℝ

namespace CountSaddles
variable (s : CountSaddles r)

def value (n d : ℕ) :=
  (s.point n d).objective n d s.weight

theorem at_target {a n b : ℕ} (hmin : s.value a b ≤ (s.point n a).objective a b s.weight) :
    let p := s.point n a
    ((n:ℝ)-a)*(-Real.log p.t) - (discretePressure p.y b p.t - discretePressure p.y a p.t)
      ≤ s.value n a - s.value a b := by
  dsimp only
  apply le_trans _ (sub_le_sub_left hmin (s.value n a))
  unfold value DiscretePoint.objective
  exact le_of_eq (by ring)

theorem one_step {a j : ℕ}
    (ht : s.value j a ≤ (s.point (j+1) a).objective j a s.weight)
    (hf : s.value a (j+1) ≤ (s.point a j).objective a (j+1) s.weight) :
    let p := s.point a j;
    -Real.log (s.point (j+1) a).t -
      (discretePressure p.y (j+1) p.t - discretePressure p.y j p.t) ≤
    (s.value (j+1) a - s.value a (j+1)) - (s.value j a - s.value a j) := by
  dsimp only
  apply le_trans _ (sub_le_sub (sub_le_sub_left hf _) (sub_le_sub_right ht _))
  unfold value DiscretePoint.objective
  push_cast
  exact le_of_eq (by ring)

/-- The gap on the shell side is measured in pressure, independently
of the actual coefficient prefactors. -/
inductive ShellControl (a b n : ℕ) (δ : ℝ) : Prop
  | whole (hmin : s.value a b ≤ (s.point n a).objective a b s.weight)
      (hshell : let p := s.point n a
                discretePressure p.y b p.t - discretePressure p.y a p.t + δ ≤
                ((n:ℝ)-a)*(-Real.log p.t))
  | adjacent (hn : n=b) (hab : a ≤ b) (η : ℝ) (he : δ ≤ ((b:ℝ)-a)*η)
      (steps : ∀ j, a ≤ j → j < b →
        s.value j a ≤ (s.point (j+1) a).objective j a s.weight ∧
        s.value a (j+1) ≤ (s.point a j).objective a (j+1) s.weight ∧
        let p := s.point a j
        discretePressure p.y (j+1) p.t - discretePressure p.y j p.t + η ≤
          -Real.log (s.point (j+1) a).t)

theorem gain {a b n : ℕ} {δ : ℝ} (h : s.ShellControl a b n δ) :
    δ ≤ s.value n a - s.value a b := by
  cases h with
  | whole hm hs =>
    dsimp only at hs
    exact (le_sub_iff_add_le'.mpr hs).trans (s.at_target hm)
  | adjacent hn hab η he steps =>
    subst n
    let D (j : ℕ) := s.value j a - s.value a j
    have hi (j : ℕ) (hj : a ≤ j) (hj' : j ≤ b) : ((j:ℝ)-a)*η ≤ D j := by
      induction j,hj using Nat.le_induction with
      | base => simp [D]
      | succ j hj ih =>
        obtain ⟨ht,hf,hs⟩ := steps j hj hj'
        have hstep : η ≤ D (j+1) - D j :=
          (le_sub_iff_add_le'.mpr hs).trans (s.one_step ht hf)
        push_cast
        linarith only [hstep, ih (by omega)]
    exact he.trans (hi _ hab le_rfl)

end CountSaddles

/-- The count comparison may stop short of b. The source and the shortened
target are evaluated at their respective exponents with a common scale. -/
structure ActiveCount (x : Configuration r) where
  n : ℕ
  lo : x.a ≤ n
  hi : n ≤ x.b
  s : CountSaddles r
  δ : ℝ
  gain : s.ShellControl x.a x.b n δ
  common : ℝ
  hp : 0 < common
  error : ℝ
  small : 2*error < δ
  source : x.sourceMultiplicity ≤ common * Real.exp (s.value x.a x.b + error)
  target : common * Real.exp (s.value n x.a - error) ≤ x.M n x.a

theorem ActiveCount.strict {x : Configuration r} (h : ActiveCount x) (hx : x.Legal) :
    x.sourceMultiplicity < x.targetMultiplicity := by
  have he := h.s.gain h.gain
  refine lt_of_le_of_lt h.source (lt_of_lt_of_le ?_ (h.target.trans ?_))
  · apply mul_lt_mul_of_pos_left _ h.hp
    exact Real.exp_lt_exp.mpr (by linarith only [h.small,he])
  · exact (x.M_mono hx h.lo h.hi).trans_eq x.M_target

/-- Derivative and tail estimates for the actual count interpolation. -/
structure EmptyCount (x : Configuration r) where
  J : ℕ
  cut : J ≤ x.a
  exponent : ℝ → ℝ
  zeroColor : ℝ → ℝ
  positiveColors : ℝ → ℝ
  prefactor : ℝ → ℝ
  δ : ℝ
  positive : 0 < δ
  small : δ ≤ 1
  insertion : ∀ t ∈ Icc (0:ℝ) 1, positiveColors t + δ ≤ zeroColor t
  pref : ∀ t ∈ Icc (0:ℝ) 1, δ ≤ prefactor t
  stationary : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt exponent (-(zeroColor t - positiveColors t)) t
  derivative : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt (CountCurve.curve x J)
    (-(prefactor t * Real.exp (exponent t) * (zeroColor t - positiveColors t))) t
  left : |CountCurve.remainder x x.b x.a J| ≤ δ^2/8 * Real.exp (exponent 0)
  right : |CountCurve.remainder x x.a x.b J| ≤ δ^2/8 * Real.exp (exponent 1)

theorem EmptyCount.strict {x : Configuration r} (h : EmptyCount x) :
    x.sourceMultiplicity < x.targetMultiplicity := by
  apply InterpolatedCount.strict
  exact ⟨CountCurve.curve x h.J, h.exponent,h.zeroColor,h.positiveColors,h.prefactor,
    h.δ,h.positive,h.small,h.insertion,h.pref,h.stationary,h.derivative,
    by rw [CountCurve.curve_left x h.cut]; exact h.left,
    by rw [CountCurve.curve_right x h.cut]; exact h.right⟩

def TransitionInput (r : ℕ) : Prop :=
  ∀ s : CaseSequence r, Tendsto (fun n => (s n).a) atTop atTop →
    (∀ n, (s n).Normal) → Tendsto (fun n => (s n).m / ((s n).a:ℝ)^2) atTop (𝓝 0) →
    UpperBound (fun n => (s n).scale) (fun n => (s n).k) →
    UpperBound (fun n => (s n).scale) (fun n => (s n).a) →
    UpperBound (fun n => (s n).hScale) (fun n => Real.log (s n).a) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᶠ n in atTop,
      Nonempty (ActiveCount (s (φ n))) ∨ Nonempty (EmptyCount (s (φ n)))

theorem transition_strict (bounds : TransitionInput r) {s : CaseSequence r}
    (ha : Tendsto (fun n => (s n).a) atTop atTop) (hn : ∀ n, (s n).Normal)
    (hm : Tendsto (fun n => (s n).m / ((s n).a:ℝ)^2) atTop (𝓝 0))
    (hk : UpperBound (fun n => (s n).scale) (fun n => (s n).k))
    (hR : UpperBound (fun n => (s n).scale) (fun n => (s n).a))
    (hH : UpperBound (fun n => (s n).hScale) (fun n => Real.log (s n).a)) :
    ∀ᶠ n in atTop, (s n).sourceMultiplicity < (s n).targetMultiplicity := by
  apply eventually_of_subseq
  intro φ hφ
  have ht := hφ.tendsto_atTop
  obtain ⟨ψ,hψ,h⟩ := bounds (s ∘ φ) (ha.comp ht) (fun _ => hn _) (hm.comp ht)
    (hk.comp ht) (hR.comp ht) (hH.comp ht)
  refine ⟨ψ,hψ,?_⟩
  filter_upwards [h, (ht.comp hψ.tendsto_atTop).eventually
    (Configuration.legal_eventually hm)] with n hmodes hx
  rcases hmodes with hact | hemp
  · exact hact.some.strict hx
  · exact hemp.some.strict

end
end Foulkes.FixedScale
