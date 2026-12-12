import Foulkes.FixedScale.Asymptotics

open Filter Topology

namespace Foulkes.FixedScale

/-- The asymptotic regions used in the fixed-dimension comparison. -/
inductive Region {r : ℕ} (s : CaseSequence r) : Prop where
  | largeBox (h : Tendsto (fun n ↦ (s n).box / (s n).a) atTop atTop)
  | gain (hb : UpperBound (fun n ↦ (s n).b) (fun n ↦ (s n).a))
      (h : ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in atTop,
        ε * ((s n).a : ℝ) * (s n).b ≤ (s n).m ∧ ε * (s n).a ≤ (s n).k)
  | binary (hm : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
        c * (((s n).a : ℝ) / Real.log (s n).a)^2 ≤ (s n).m)
      (ht : Tendsto (fun n ↦ ((s n).tail : ℝ) / Real.sqrt (s n).m) atTop (𝓝 0))
  | shift (hm : Tendsto (fun n ↦ (s n).m / ((s n).a : ℝ)^2) atTop (𝓝 0))
      (hR : UpperBound (fun n ↦ (s n).scale) (fun n ↦ (s n).a))
      (hH : Tendsto (fun n ↦ (s n).hScale / Real.log (s n).a) atTop atTop)
  | transition (hm : Tendsto (fun n ↦ (s n).m / ((s n).a : ℝ)^2) atTop (𝓝 0))
      (hk : UpperBound (fun n ↦ (s n).scale) (fun n ↦ (s n).k))
      (hR : UpperBound (fun n ↦ (s n).scale) (fun n ↦ (s n).a))
      (hH : UpperBound (fun n ↦ (s n).hScale) (fun n ↦ Real.log (s n).a))

private theorem classify_large_second_row {r : ℕ} (s : CaseSequence r)
    (ha : Tendsto (fun n ↦ (s n).a) atTop atTop) (hn : ∀ n, (s n).Normal)
    (hP : UpperBound (fun n ↦ (s n).box) (fun n ↦ (s n).a))
    {c : ℝ} (hc : 0 < c) (hm : ∀ n, c * ((s n).a : ℝ)^2 ≤ (s n).m) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Region (s ∘ φ) := by
  have hk : UpperBound (fun n ↦ (s n).k) (fun n ↦ (s n).a) := by
    obtain ⟨C, hC, hp⟩ := hP
    exact ⟨C / c, div_pos hC hc, hp.mono fun n hn ↦ (s n).k_le_of_box_le hc hn (hm n)⟩
  have hb : UpperBound (fun n ↦ (s n).b) (fun n ↦ (s n).a) := by
    obtain ⟨C, hC, hCn⟩ := hk
    refine ⟨1 + (r + 1) * C, by positivity, hCn.mono fun n hkn ↦ ?_⟩
    calc
      ((s n).b : ℝ) ≤ (s n).a + (r + 1) * (s n).k := (s n).b_le (hn n)
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hkn (show (0 : ℝ) ≤ r + 1 by positivity)]
  rcases tendsto_zero_or_subseq_boundedBelow
      (fun n ↦ (s n).k / (s n).a) (fun n ↦ by positivity) with ht | ⟨φ, hφ, d, hd, hdφ⟩
  · refine ⟨id, strictMono_id, Region.binary ⟨c, hc, ?_⟩
      (tail_div_sqrt_tendsto_zero_of_large_m s hc hm ht)⟩
    have halog : Tendsto (fun n ↦ Real.log (s n).a) atTop atTop :=
      Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp ha)
    filter_upwards [(tendsto_atTop.1 halog) 1] with n hlog
    have hquot : ((s n).a : ℝ) / Real.log (s n).a ≤ (s n).a :=
      div_le_self (s n).a_pos.le hlog
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hquot 2) hc.le).trans (hm n)
  · obtain ⟨C, hC, hCn⟩ := hb.comp hφ.tendsto_atTop
    refine ⟨φ, hφ, Region.gain ⟨C, hC, hCn⟩ ⟨min (c / C) d,
      lt_min (div_pos hc hC) hd, hCn.mono fun n hbn ↦ ?_⟩⟩
    change ((s (φ n)).b : ℝ) ≤ C * (s (φ n)).a at hbn
    let x := s (φ n)
    have hk₀ := (le_div_iff₀ x.a_pos).1 (hdφ n)
    have ha₀ := x.a_pos.le
    have hb₀ : (0 : ℝ) ≤ x.b := by positivity
    constructor
    · change min (c / C) d * (x.a : ℝ) * x.b ≤ x.m
      calc
        _ ≤ (c / C) * (x.a : ℝ) * x.b :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (min_le_left _ _) ha₀) hb₀
        _ ≤ (c / C) * (x.a : ℝ) * (C * (x.a : ℝ)) :=
          mul_le_mul_of_nonneg_left hbn (by positivity)
        _ = c * (x.a : ℝ)^2 := by field_simp
        _ ≤ _ := hm (φ n)
    · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) ha₀).trans hk₀

private theorem classify_small_second_row {r : ℕ} (s : CaseSequence r)
    (hn : ∀ n, (s n).Normal)
    (hR : UpperBound (fun n ↦ (s n).scale) (fun n ↦ (s n).a))
    (hm : Tendsto (fun n ↦ (s n).m / ((s n).a : ℝ)^2) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Region (s ∘ φ) := by
  rcases bounded_or_subseq_tendsto_atTop (fun n ↦ (s n).hScale / Real.log (s n).a)
    with ⟨C, hC, hH⟩ | ⟨φ, hφ, hH⟩
  · have hH : UpperBound (fun n ↦ (s n).hScale) (fun n ↦ Real.log (s n).a) :=
      ⟨C, hC, hH.mono fun n h ↦ (div_le_iff₀ (s n).log_a_pos).1 h⟩
    rcases tendsto_zero_or_subseq_boundedBelow (fun n ↦ (s n).k / (s n).scale)
        (fun n ↦ by exact div_nonneg (by positivity) (s n).scale_pos.le) with hk | ⟨φ, hφ, c, hc, hk⟩
    · obtain ⟨heq, ht⟩ := tail_div_sqrt_tendsto_zero_of_k_div_scale s hn hk
      obtain ⟨D, hD, hDn⟩ := hH
      refine ⟨id, strictMono_id, Region.binary ⟨1 / D^2, by positivity, ?_⟩ ht⟩
      filter_upwards [heq, hDn] with n hRn hHn
      exact (s n).sqrt_m_le_of_hScale_le ((s n).normal_m_pos (hn n)) hD hRn hHn
    · have hφ' := hφ.tendsto_atTop
      refine ⟨φ, hφ, Region.transition (hm.comp hφ') ?_ (hR.comp hφ') (hH.comp hφ')⟩
      refine ⟨1 / c, by positivity, Eventually.of_forall fun n ↦ ?_⟩
      change (s (φ n)).scale ≤ (1 / c) * (s (φ n)).k
      rw [one_div_mul_eq_div]
      exact (le_div_iff₀ hc).2 (by
        simpa [mul_comm] using (le_div_iff₀ (s (φ n)).scale_pos).1 (hk n))
  · exact ⟨φ, hφ, Region.shift (hm.comp hφ.tendsto_atTop)
      (hR.comp hφ.tendsto_atTop) hH⟩

theorem exists_subseq_region {r : ℕ} (s : CaseSequence r)
    (ha : Tendsto (fun n ↦ (s n).a) atTop atTop) (hn : ∀ n, (s n).Normal) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Region (s ∘ φ) := by
  rcases bounded_or_subseq_tendsto_atTop (fun n ↦ (s n).box / (s n).a)
    with ⟨C, hC, hP⟩ | ⟨φ, hφ, hP⟩
  · have hP : UpperBound (fun n ↦ (s n).box) (fun n ↦ (s n).a) :=
      ⟨C, hC, hP.mono fun n h ↦ (div_le_iff₀ (s n).a_pos).1 h⟩
    rcases tendsto_zero_or_subseq_boundedBelow (fun n ↦ (s n).m / ((s n).a : ℝ)^2)
        (fun n ↦ by positivity) with hm | ⟨φ, hφ, c, hc, hm⟩
    · exact classify_small_second_row s hn (scale_upperBound s hP) hm
    · have hφ' := hφ.tendsto_atTop
      have hm' : ∀ n, c * ((s (φ n)).a : ℝ)^2 ≤ (s (φ n)).m :=
        fun n ↦ (le_div_iff₀ (pow_pos (s (φ n)).a_pos 2)).1 (hm n)
      obtain ⟨ψ, hψ, hRegion⟩ := classify_large_second_row (s ∘ φ)
        (ha.comp hφ') (fun n ↦ hn (φ n)) (hP.comp hφ') hc hm'
      exact ⟨φ ∘ ψ, hφ.comp hψ, hRegion⟩
  · exact ⟨φ, hφ, Region.largeBox hP⟩

/-- A comparison from each asymptotic region yields a uniform threshold. -/
theorem exists_uniform_threshold {r : ℕ} {F Q : Configuration r → ℝ}
    (hnormal : ∀ x, r + 3 ≤ x.a → ¬x.Normal → F x ≤ Q x)
    (hregion : ∀ (s : CaseSequence r), Tendsto (fun n ↦ (s n).a) atTop atTop →
      (∀ n, (s n).Normal) → Region s → ∀ᶠ n in atTop, F (s n) ≤ Q (s n)) :
    ∃ a₀ : ℕ, ∀ x, a₀ ≤ x.a → F x ≤ Q x := by
  classical
  by_contra! h
  choose s ha hs using fun n ↦ h (max (r + 3) n)
  have hainf : Tendsto (fun n ↦ (s n).a) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ (le_max_right _ _).trans (ha n)) tendsto_id
  have hn : ∀ n, (s n).Normal := fun n ↦ by
    by_contra h
    exact (hs n).not_ge (hnormal _ ((le_max_left _ _).trans (ha n)) h)
  obtain ⟨φ, hφ, hr⟩ := exists_subseq_region s hainf hn
  have he := hregion (s ∘ φ) (hainf.comp hφ.tendsto_atTop) (fun n ↦ hn (φ n)) hr
  obtain ⟨n, h⟩ := he.exists
  exact (hs (φ n)).not_ge h

end Foulkes.FixedScale
