import Foulkes.Transition.Assembly.Stop

namespace Foulkes.FixedScale.Transition.Assembly
open Finset Filter Topology Real Spatial ActiveReal ActiveGapReal
noncomputable section
variable {r : ℕ} {q : CaseSequence r} {n : ℕ → ℕ} {s : ℕ → Sample r} {M : ℝ}

variable {B : ℝ}

theorem bounded_tests (h : RangeData q) (ha : Active q)
    (hb : ∀ᶠ t in atTop, colorScale (q t) ≤ B) :
    UpperTests q (fun t => (q t).b) := by
  apply ha.tests h
  intro ε he
  filter_upwards [hb,head_increase h ((r+1:ℝ)*B^2) ε he] with t ht hh
  have hc := h.normal t
  have hm := k_le_scale_mul_colorScale hc
  have hl : (q t).scale = (q t).aScale*colorScale (q t) :=
    (mul_div_cancel₀ _ (h.a_scale_pos t).ne').symm
  have hu : (q t).k ≤ (q t).aScale*B^2 := by
    refine hm.trans ?_
    rw [hl,mul_assoc,← sq]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (zero_le_one.trans (one_le_colorScale hc)) ht 2) (h.a_scale_pos t).le
  linarith only [(q t).b_le hc,hh,mul_le_mul_of_nonneg_left hu (by positivity : (0:ℝ) ≤ r+1)]

/-- The count saddle is available at each intermediate degree needed
for the adjacent comparison. -/
structure Path (q : CaseSequence r) (M : ℝ) : Prop where
  span : ∀ᶠ t in atTop, ∀ j d, (q t).a ≤ j → j ≤ (q t).b → (q t).a ≤ d →
    ∃ x : Sample r, Centered (q t) j d x ∧ -M ≤ x.u ∧ x.u < 0
  pole : ∀ ε > (0:ℝ), ∀ᶠ t in atTop, ∀ j d x, Centered (q t) j d x →
    j ≤ (q t).b → (q t).a ≤ d → ((q t).a:ℝ)^(-ε) ≤ 1-exp x.u

theorem bounded_path (h : RangeData q) (ha : Active q)
    (hb : ∀ᶠ t in atTop, colorScale (q t) ≤ B) :
    ∃ M s, Path q M ∧ Target q (fun t => (q t).b) s M := by
  have hu := bounded_tests h ha hb
  obtain ⟨M,hM,hc,hp⟩ := exists_eventually_centered q _ h.large h.normal h.small h.scale hu
  let P (t : ℕ) (x : Sample r) := Centered (q t) (q t).b (q t).a x ∧ -M ≤ x.u ∧ x.u < 0
  have ht : ∀ᶠ t in atTop, ∃ x, P t x :=
    hc.mono fun t he => he _ _ (q t).a_le_b le_rfl le_rfl
  obtain ⟨_,x,_⟩ := ht.exists
  let : Nonempty (Sample r) := ⟨x⟩
  let s (t) := Classical.epsilon (P t)
  have hs : ∀ᶠ t in atTop, P t (s t) := ht.mono fun _ he => Classical.epsilon_spec he
  refine ⟨M,s,⟨hc,fun ε he => (hp ε he).mono fun _ hu _ _ x => hu x⟩,hM,
    hs.mono fun _ he => he.1, hs.mono fun _ he => he.2,?_,
    Eventually.of_forall fun t => ⟨(q t).a_le_b,le_rfl⟩⟩
  exact fun ε he => ((hp ε he).and hs).mono fun _ hh => hh.1 _ hh.2.1 le_rfl le_rfl

theorem strict_full (h : RangeData q) (y : Target q (fun t => (q t).b) s M)
    (hg : ∃ c > (0:ℝ), ∀ᶠ t in atTop, ∃ z : Sample r, (Near (q t) → z = s t) ∧
      c*(((q t).b-(q t).a:ℕ):ℝ)*((q t).a:ℝ)^(-(1/64:ℝ)) ≤
      finiteAction (q t) (q t).b (q t).a (s t).u (s t).z.v -
        finiteAction (q t) (q t).a (q t).b z.u z.z.v) : Strict q := by
  obtain ⟨c,hc,hg⟩ := hg
  refine strict_of_gain h y ⟨c,hc,?_⟩ (Eventually.of_forall fun t hn => ?_)
  · filter_upwards [hg] with t ht
    obtain ⟨z,hz,ht⟩ := ht
    rw [Nat.cast_sub (q t).a_le_b,← neg_div] at ht
    exact ⟨z,fun he => ⟨rfl,hz he⟩,ht⟩
  unfold Near at hn
  rw [Nat.cast_sub (q t).a_le_b] at hn
  exact le_of_not_ge hn

end
end Foulkes.FixedScale.Transition.Assembly
