import Foulkes.FixedScale.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Monotone

open Filter Topology

namespace Foulkes.FixedScale

/-- Compare the two saddle exponents by evaluating the difference at each minimum. -/
theorem saddle_log_gain
    {source target : Bool → ℝ} {ts tt W g C₁ C₂ : ℝ}
    (hsource : source false ≤ source true) (htarget : target true ≤ target false)
    (hg : 0 ≤ g)
    (hs : |Real.log ts + Real.log W| ≤ C₁)
    (ht : |Real.log tt + Real.log W| ≤ C₁)
    (hes : |target false - source false + g * Real.log ts| ≤ C₂ * g)
    (het : |target true - source true + g * Real.log tt| ≤ C₂ * g) :
    |target true - source false - g * Real.log W| ≤ (C₁ + C₂) * g := by
  obtain ⟨hsl, hsu⟩ := abs_le.mp hs
  obtain ⟨htl, htu⟩ := abs_le.mp ht
  obtain ⟨_, hesu⟩ := abs_le.mp hes
  obtain ⟨hetl, _⟩ := abs_le.mp het
  apply abs_le.mpr
  constructor
  · nlinarith only [hsource, hetl, mul_le_mul_of_nonneg_left htu hg]
  · nlinarith only [htarget, hesu, mul_le_mul_of_nonneg_left hsl hg]

/-- A bounded saddle prefactor contributes a bounded error per degree increment. -/
theorem normalized_log_gain
    {F Q vF vQ W g C C₀ : ℝ} (hg : 1 ≤ g) (hC₀ : 0 ≤ C₀)
    (hs : |vQ - vF - g * Real.log W| ≤ C * g)
    (hp : |Real.log Q - Real.log F - (vQ - vF)| ≤ C₀) :
    |(Real.log Q - Real.log F) / g - Real.log W| ≤ C + C₀ := by
  have hg' : 0 < g := lt_of_lt_of_le zero_lt_one hg
  have hs' : |Real.log Q - Real.log F - g * Real.log W| ≤ C * g + C₀ := by
    calc
      _ = |(vQ - vF - g * Real.log W) + (Real.log Q - Real.log F - (vQ - vF))| := by
        congr 1
        ring
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add hs hp)
  have he : (Real.log Q - Real.log F) / g - Real.log W =
      (Real.log Q - Real.log F - g * Real.log W) / g := by field_simp
  rw [he, abs_div, abs_of_pos hg', div_le_iff₀ hg']
  nlinarith only [hs', mul_le_mul_of_nonneg_left hg hC₀]

/-- A uniform bound follows from a bounded further subsequence of every subsequence. -/
theorem eventually_bounded_of_subseq {f : ℕ → ℝ}
    (h : ∀ φ : ℕ → ℕ, StrictMono φ →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ C : ℝ, 0 < C ∧
        ∀ᶠ n in atTop, f (φ (ψ n)) ≤ C) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, f n ≤ C := by
  rcases bounded_or_subseq_tendsto_atTop f with hbound | ⟨φ, hφ, hdiv⟩
  · exact hbound
  obtain ⟨ψ, hψ, C, -, hb⟩ := h φ hφ
  have hge := (tendsto_atTop.1 (hdiv.comp hψ.tendsto_atTop)) (C + 1)
  obtain ⟨n, hhigh, hlow⟩ := (hge.and hb).exists
  change C + 1 ≤ f (φ (ψ n)) at hhigh
  linarith

/-- A conclusion that holds eventually on a further subsequence of every
subsequence holds eventually on the full sequence. -/
theorem eventually_of_subseq {P : ℕ → Prop}
    (h : ∀ φ : ℕ → ℕ, StrictMono φ →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ᶠ n in atTop, P (φ (ψ n))) :
    ∀ᶠ n in atTop, P n := by
  by_contra he
  obtain ⟨φ, hφ, hn⟩ := extraction_of_frequently_atTop (not_eventually.1 he)
  obtain ⟨ψ, -, hψ⟩ := h φ hφ
  obtain ⟨n, hn'⟩ := hψ.exists
  exact hn (ψ n) hn'

/-- A bounded error is negligible relative to unbounded gaps. On bounded
gaps, the error tends to zero. -/
theorem eventually_error_le_step {g e : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hg : ∀ᶠ n in atTop, 1 ≤ g n)
    (he : ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in atTop, e n ≤ K)
    (hsmall : ∀ φ : ℕ → ℕ, StrictMono φ →
      (∃ B : ℝ, 0 < B ∧ ∀ᶠ n in atTop, g (φ n) ≤ B) →
        Tendsto (e ∘ φ) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, e n ≤ c * g n := by
  apply eventually_of_subseq
  intro φ hφ
  rcases bounded_or_subseq_tendsto_atTop (g ∘ φ) with hb | ⟨ψ, hψ, hdiv⟩
  · have ht := (tendsto_order.1 (hsmall φ hφ hb)).2 c hc
    refine ⟨id, strictMono_id, ?_⟩
    filter_upwards [ht, hφ.tendsto_atTop.eventually hg] with n hn hg'
    change e (φ n) < c at hn
    exact hn.le.trans (le_mul_of_one_le_right hc.le hg')
  · obtain ⟨K, -, hK⟩ := he
    refine ⟨ψ, hψ, ?_⟩
    filter_upwards [(tendsto_atTop.1 hdiv) (K / c),
      (hφ.comp hψ).tendsto_atTop.eventually hK] with n hg' hn
    exact hn.trans ((div_le_iff₀ hc).1 hg' |>.trans_eq (mul_comm _ _))

theorem eventually_exponential_gain {F Q g e : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hg : ∀ᶠ n in atTop, 1 ≤ g n)
    (he : ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in atTop, e n ≤ K)
    (hsmall : ∀ φ : ℕ → ℕ, StrictMono φ →
      (∃ B : ℝ, 0 < B ∧ ∀ᶠ n in atTop, g (φ n) ≤ B) →
        Tendsto (e ∘ φ) atTop (𝓝 0))
    (hpos : ∀ᶠ n in atTop, 0 < F n ∧ 0 < Q n)
    (hlog : ∀ᶠ n in atTop, c * g n - e n ≤ Real.log (Q n) - Real.log (F n)) :
    ∀ᶠ n in atTop, 0 < F n ∧ Real.exp ((c / 2) * g n) ≤ Q n / F n := by
  filter_upwards [eventually_error_le_step (half_pos hc) hg he hsmall, hpos, hlog] with n he' hp hq
  refine ⟨hp.1, ?_⟩
  have h := Real.exp_le_exp.mpr (show c / 2 * g n ≤ Real.log (Q n) - Real.log (F n) by linarith)
  rwa [← Real.log_div hp.2.ne' hp.1.ne', Real.exp_log (div_pos hp.2 hp.1)] at h

/-- The truncated target dominates when its log-box term beats the
source log-box term by a positive linear margin. -/
theorem eventually_far_comparison {F Q W W' a n : ℕ → ℝ} {K δ B B' : ℝ} {d : ℕ}
    (hK : 0 < K) (hδ : 0 < δ) (hdiv : Tendsto W' atTop atTop)
    (hdata : ∀ᶠ j in atTop, 0 ≤ a j ∧ 0 ≤ F j ∧ 0 < Q j ∧
      0 < W j ∧ W j ≤ K * W' j ^ d ∧ ((d : ℝ) + δ) * a j ≤ n j)
    (hF : ∀ᶠ j in atTop, 0 < F j →
      Real.log (F j) ≤ a j * Real.log (W j) + B * a j)
    (hQ : ∀ᶠ j in atTop, n j * Real.log (W' j) - B' * a j ≤ Real.log (Q j)) :
    ∀ᶠ j in atTop, F j ≤ Q j := by
  have hlog : Tendsto (fun j ↦ Real.log (W' j)) atTop atTop :=
    Real.tendsto_log_atTop.comp hdiv
  filter_upwards [hdata, hF, hQ, (tendsto_atTop.1 hdiv) 1,
    (tendsto_atTop.1 hlog) (max 0 ((Real.log K + B + B') / δ))] with j hd hf hq hw hlogj
  obtain ⟨ha, hF₀, hQ₀, hW₀, hW, hn⟩ := hd
  rcases hF₀.eq_or_lt with hF₀ | hF₀
  · rw [← hF₀]
    exact hQ₀.le
  apply (Real.log_le_log_iff hF₀ hQ₀).1
  have hp : 0 < W' j := zero_lt_one.trans_le hw
  have hWj := Real.log_le_log hW₀ hW
  rw [Real.log_mul hK.ne' (pow_ne_zero _ hp.ne'), Real.log_pow] at hWj
  have hj₀ : 0 ≤ Real.log (W' j) := (le_max_left _ _).trans hlogj
  have hj : Real.log K + B + B' ≤ δ * Real.log (W' j) := by
    simpa [mul_comm] using (div_le_iff₀ hδ).1 ((le_max_right _ _).trans hlogj)
  calc
    _ ≤ a j * Real.log (W j) + B * a j := hf hF₀
    _ ≤ a j * (Real.log K + d * Real.log (W' j)) + B * a j :=
      add_le_add_left (mul_le_mul_of_nonneg_left hWj ha) _
    _ ≤ ((d : ℝ) + δ) * a j * Real.log (W' j) - B' * a j := by
      nlinarith only [mul_le_mul_of_nonneg_right hj ha]
    _ ≤ _ := (sub_le_sub_right (mul_le_mul_of_nonneg_right hn hj₀) _).trans hq

end Foulkes.FixedScale
