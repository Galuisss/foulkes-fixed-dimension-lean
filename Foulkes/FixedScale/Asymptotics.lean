import Foulkes.FixedScale.Scales
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Topology.Algebra.Order.Field

open Filter Topology

namespace Foulkes.FixedScale

abbrev CaseSequence (r : ℕ) := ℕ → Configuration r

/-- The one-sided big-O bound used for nonnegative scales. -/
def UpperBound (f g : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, f n ≤ C * g n

theorem upperBound_iff_isBigO {f g : ℕ → ℝ}
    (hf : ∀ n, 0 ≤ f n) (hg : ∀ n, 0 ≤ g n) :
    UpperBound f g ↔ f =O[atTop] g := by
  rw [Asymptotics.isBigO_iff]
  constructor
  · rintro ⟨C, -, h⟩
    exact ⟨C, h.mono fun n hn ↦ by simpa [Real.norm_of_nonneg (hf n), Real.norm_of_nonneg (hg n)]⟩
  · rintro ⟨C, h⟩
    refine ⟨max 1 C, zero_lt_one.trans_le (le_max_left _ _), h.mono fun n hn ↦ ?_⟩
    rw [Real.norm_of_nonneg (hf n), Real.norm_of_nonneg (hg n)] at hn
    exact hn.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hg n))

theorem UpperBound.comp {f g : ℕ → ℝ} (h : UpperBound f g)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) : UpperBound (f ∘ φ) (g ∘ φ) := by
  obtain ⟨C, hC, h⟩ := h
  exact ⟨C, hC, hφ.eventually h⟩

/-- An eventually bounded sequence, or a subsequence that tends to infinity. -/
theorem bounded_or_subseq_tendsto_atTop (f : ℕ → ℝ) :
    (∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, f n ≤ C) ∨
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (f ∘ φ) atTop atTop := by
  classical
  by_cases h : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, f n ≤ C
  · exact Or.inl h
  right
  have hf : ∀ m : ℕ, ∃ᶠ n in atTop, (m : ℝ) < f n := by
    intro m
    by_contra! hm
    have hc : 0 < (m : ℝ) + 1 := by positivity
    exact h ⟨m + 1, hc, hm.mono fun n hn ↦ by linarith⟩
  obtain ⟨φ, hφ, hfφ⟩ := extraction_forall_of_frequently hf
  refine ⟨φ, hφ, tendsto_atTop_mono (fun n ↦ (hfφ n).le) ?_⟩
  exact tendsto_natCast_atTop_atTop

/-- A nonnegative sequence tends to zero, or has a subsequence bounded below. -/
theorem tendsto_zero_or_subseq_boundedBelow (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) :
    Tendsto f atTop (𝓝 0) ∨
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ c : ℝ, 0 < c ∧ ∀ n, c ≤ f (φ n) := by
  classical
  by_cases h : ∃ c : ℝ, 0 < c ∧ ∃ᶠ n in atTop, c ≤ f n
  · obtain ⟨c, hc, hcf⟩ := h
    obtain ⟨φ, hmono, hφ⟩ := extraction_of_frequently_atTop hcf
    exact Or.inr ⟨φ, hmono, c, hc, hφ⟩
  refine Or.inl (tendsto_order.2 ⟨fun c hc ↦ Eventually.of_forall fun n ↦ hc.trans_le (hf n), ?_⟩)
  intro c hc
  by_contra! he
  exact h ⟨c, hc, he⟩

namespace Configuration

variable {r : ℕ}

theorem normal_m_pos (x : Configuration r) (hn : x.Normal) : 0 < x.m :=
  x.a_pos.trans hn.1

theorem m_le_of_box_le (x : Configuration r) {C : ℝ} (h : x.box ≤ C * x.a) :
    x.m ≤ C * (x.a : ℝ)^2 := by
  have hm := (div_le_iff₀ x.a_pos).mp (x.m_div_a_le_box.trans h)
  nlinarith only [hm]

theorem k_le_of_box_le (x : Configuration r) {C c : ℝ} (hc : 0 < c)
    (h : x.box ≤ C * x.a) (hm : c * (x.a : ℝ)^2 ≤ x.m) :
    x.k ≤ (C / c) * x.a := by
  have ha : 0 < (x.a : ℝ) ^ 2 := pow_pos x.a_pos _
  have hk : 0 ≤ x.k := by positivity
  have hp : x.m * x.k ≤ (C * x.a) * (x.a : ℝ)^2 := by
    apply (div_le_iff₀ ha).mp
    rw [pow_two, ← div_mul_div_comm]
    exact x.m_mul_k_div_le_box.trans h
  have hmk := (mul_le_mul_of_nonneg_right hm hk).trans hp
  have hk' : c * x.k ≤ C * x.a := by
    apply le_of_mul_le_mul_right _ ha
    calc
      c * x.k * (x.a : ℝ)^2 = c * (x.a : ℝ)^2 * x.k := by ring
      _ ≤ _ := hmk
  calc
    x.k = (c * x.k) / c := by field_simp
    _ ≤ (C * x.a) / c := div_le_div_of_nonneg_right hk' hc.le
    _ = _ := by ring

theorem sqrt_m_div_a (x : Configuration r) :
    Real.sqrt (x.m / (x.a : ℝ)^2) = Real.sqrt x.m / x.a := by
  rw [Real.sqrt_div (by positivity), Real.sqrt_sq x.a_pos.le]

theorem aScale_div_a_le (x : Configuration r) :
    x.aScale / x.a ≤ Real.sqrt (x.m / (x.a : ℝ)^2) := by
  rw [x.sqrt_m_div_a, aScale]
  apply div_le_div_of_nonneg_right _ x.a_pos.le
  apply (div_le_iff₀ x.scale_pos).2
  have h := mul_le_mul_of_nonneg_left x.sqrt_m_le_scale (Real.sqrt_nonneg x.m)
  rwa [← pow_two, Real.sq_sqrt (by positivity)] at h

theorem sqrt_m_le_of_hScale_le (x : Configuration r) (hm : 0 < x.m)
    {C : ℝ} (hC : 0 < C) (hr : x.scale = Real.sqrt x.m)
    (h : x.hScale ≤ C * Real.log x.a) :
    (1 / C ^ 2) * ((x.a : ℝ) / Real.log x.a)^2 ≤ x.m := by
  have hs : 0 < Real.sqrt x.m := Real.sqrt_pos.2 hm
  have hH : x.hScale = x.a / Real.sqrt x.m := by
    rw [x.hScale_eq, hr]
    field_simp
    nlinarith only [congrArg (fun t : ℝ ↦ (x.a : ℝ) * t) (Real.sq_sqrt hm.le)]
  rw [hH] at h
  have hlog := x.log_a_pos
  have hmul : 0 < C * Real.log x.a := mul_pos hC hlog
  have hroot : (x.a : ℝ) / (C * Real.log x.a) ≤ Real.sqrt x.m := by
    apply (div_le_iff₀ hmul).2
    simpa [mul_comm] using (div_le_iff₀ hs).1 h
  have hp := pow_le_pow_left₀ (div_nonneg x.a_pos.le hmul.le) hroot 2
  rw [Real.sq_sqrt hm.le] at hp
  convert hp using 1
  ring

end Configuration

theorem scale_upperBound {r : ℕ} (s : CaseSequence r)
    (h : UpperBound (fun n ↦ (s n).box) (fun n ↦ (s n).a)) :
    UpperBound (fun n ↦ (s n).scale) (fun n ↦ (s n).a) := by
  obtain ⟨C, -, hC⟩ := h
  refine ⟨max 1 C, zero_lt_one.trans_le (le_max_left _ _), hC.mono fun n hn ↦ ?_⟩
  rcases (s n).scale_le_a_or_box with h | h
  · exact h.trans (le_mul_of_one_le_left (s n).a_pos.le (le_max_left _ _))
  · exact h.trans (hn.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (s n).a_pos.le))

theorem hScale_tendsto_atTop {r : ℕ} (s : CaseSequence r) (hn : ∀ n, (s n).Normal)
    (hm : Tendsto (fun n ↦ (s n).m / ((s n).a : ℝ)^2) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (s n).hScale) atTop atTop := by
  have hA : Tendsto (fun n ↦ (s n).aScale / (s n).a) atTop (𝓝 0) := by
    exact squeeze_zero (g := fun n ↦ Real.sqrt ((s n).m / ((s n).a : ℝ)^2))
      (fun n ↦ div_nonneg
      (div_nonneg (by positivity) (s n).scale_pos.le) (s n).a_pos.le)
      (fun n ↦ (s n).aScale_div_a_le)
      (by
        have ht : Tendsto (fun n ↦ Real.sqrt ((s n).m / ((s n).a : ℝ)^2)) atTop
            (𝓝 (Real.sqrt 0)) := (Real.continuous_sqrt.tendsto 0).comp hm
        rw [Real.sqrt_zero] at ht
        exact ht)
  have hpos : ∀ n, 0 < (s n).aScale / (s n).a := fun n ↦
    div_pos (div_pos ((s n).normal_m_pos (hn n)) (s n).scale_pos) (s n).a_pos
  have hA' : Tendsto (fun n ↦ (s n).aScale / (s n).a) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hA (Eventually.of_forall hpos)
  simpa [Configuration.hScale, Pi.inv_def] using hA'.inv_tendsto_nhdsGT_zero

theorem tail_div_sqrt_tendsto_zero_of_k_div_scale {r : ℕ} (s : CaseSequence r)
    (hn : ∀ n, (s n).Normal)
    (hk : Tendsto (fun n ↦ (s n).k / (s n).scale) atTop (𝓝 0)) :
    (∀ᶠ n in atTop, (s n).scale = Real.sqrt (s n).m) ∧
      Tendsto (fun n ↦ ((s n).tail : ℝ) / Real.sqrt (s n).m) atTop (𝓝 0) := by
  have heq : ∀ᶠ n in atTop, (s n).scale = Real.sqrt (s n).m :=
    ((tendsto_order.1 hk).2 1 zero_lt_one).mono fun n hkn ↦
      (s n).scale_eq_sqrt_of_k_le (by
        have ha : (2 : ℝ) ≤ (s n).a := by exact_mod_cast (s n).a_ge_two
        linarith [(hn n).1])
        ((div_le_iff₀ (s n).scale_pos).1 hkn.le |>.trans_eq (one_mul _))
  refine ⟨heq, squeeze_zero' (g := fun n ↦ ((r : ℝ) + 1) * ((s n).k / (s n).scale))
    (Eventually.of_forall fun n ↦ by positivity) ?_ ?_⟩
  · filter_upwards [heq] with n h
    rw [← h, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (s n).tail_le (s n).scale_pos.le
  · simpa using hk.const_mul ((r : ℝ) + 1)

theorem tail_div_sqrt_tendsto_zero_of_large_m {r : ℕ} (s : CaseSequence r)
    {c : ℝ} (hc : 0 < c) (hm : ∀ n, c * ((s n).a : ℝ)^2 ≤ (s n).m)
    (hk : Tendsto (fun n ↦ (s n).k / (s n).a) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ((s n).tail : ℝ) / Real.sqrt (s n).m) atTop (𝓝 0) := by
  have hs : 0 < Real.sqrt c := Real.sqrt_pos.2 hc
  refine squeeze_zero (g := fun n ↦ (((r : ℝ) + 1) / Real.sqrt c) * ((s n).k / (s n).a))
    (fun n ↦ by positivity) (fun n ↦ ?_) ?_
  · have hr := Real.sqrt_le_sqrt (hm n)
    rw [Real.sqrt_mul hc.le, Real.sqrt_sq (s n).a_pos.le] at hr
    calc
      ((s n).tail : ℝ) / Real.sqrt (s n).m ≤
          ((r : ℝ) + 1) * (s n).k / Real.sqrt (s n).m :=
        div_le_div_of_nonneg_right (s n).tail_le (Real.sqrt_nonneg _)
      _ ≤ ((r : ℝ) + 1) * (s n).k / (Real.sqrt c * (s n).a) :=
        div_le_div_of_nonneg_left (by positivity) (mul_pos hs (s n).a_pos) hr
      _ = (((r : ℝ) + 1) / Real.sqrt c) * ((s n).k / (s n).a) := by ring
  · simpa using hk.const_mul (((r : ℝ) + 1) / Real.sqrt c)

end Foulkes.FixedScale
