import Foulkes.FixedScale.Gain

open Filter Topology

namespace Foulkes.FixedScale

/-- The sequence formulation yields a bound uniform once both size parameters
are sufficiently large. -/
theorem uniform_bound_of_sequence_bounds {X : Type*} (a W e : X → ℝ)
    (h : ∀ s : ℕ → X, Tendsto (a ∘ s) atTop atTop → Tendsto (W ∘ s) atTop atTop →
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, e (s n) ≤ C) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ x : X, (N : ℝ) ≤ a x → (N : ℝ) ≤ W x → e x ≤ C := by
  classical
  by_contra! hn
  have hex : ∀ n : ℕ, ∃ x : X, (n : ℝ) ≤ a x ∧ (n : ℝ) ≤ W x ∧ (n : ℝ) + 1 < e x :=
    fun n ↦ hn ((n : ℝ) + 1) (by positivity) n
  choose s ha hW he using hex
  have ha' : Tendsto (a ∘ s) atTop atTop :=
    tendsto_atTop_mono ha tendsto_natCast_atTop_atTop
  have hW' : Tendsto (W ∘ s) atTop atTop :=
    tendsto_atTop_mono hW tendsto_natCast_atTop_atTop
  obtain ⟨C, -, hC⟩ := h s ha' hW'
  have hlim := (tendsto_atTop.1 (tendsto_natCast_atTop_atTop (R := ℝ))) C
  obtain ⟨n, hnc, hen⟩ := (hlim.and hC).exists
  linarith [he n]

theorem uniform_eventual_of_sequences {X : Type*} (a W : X → ℝ) (P : X → Prop)
    (h : ∀ s : ℕ → X, Tendsto (a ∘ s) atTop atTop → Tendsto (W ∘ s) atTop atTop →
      ∀ᶠ n in atTop, P (s n)) :
    ∃ N : ℕ, ∀ x : X, (N : ℝ) ≤ a x → (N : ℝ) ≤ W x → P x := by
  classical
  by_contra! hn
  choose s ha hW he using hn
  have ha' : Tendsto (a ∘ s) atTop atTop :=
    tendsto_atTop_mono ha tendsto_natCast_atTop_atTop
  have hW' : Tendsto (W ∘ s) atTop atTop :=
    tendsto_atTop_mono hW tendsto_natCast_atTop_atTop
  obtain ⟨n, hnp⟩ := (h s ha' hW').exists
  exact he n hnp

theorem box_div_tendsto_atTop_of_third_row {r : ℕ} {s : CaseSequence r} {ε : ℝ}
    (hε : 0 < ε)
    (hm : ∀ᶠ n in atTop, ε * ((s n).a : ℝ) * (s n).b ≤ (s n).m)
    (hk : Tendsto (fun n ↦ (s n).k / (s n).a) atTop atTop) :
    Tendsto (fun n ↦ (s n).box / (s n).a) atTop atTop := by
  apply tendsto_atTop_mono' _ _ (hk.const_mul_atTop hε)
  filter_upwards [hm] with n hmn
  let x := s n
  have hab : (x.a : ℝ) ≤ x.b := by exact_mod_cast x.a_le_b
  have ht := mul_le_mul_of_nonneg_left hab (mul_nonneg hε.le x.a_pos.le)
  have hm' : ε * (x.a : ℝ)^2 ≤ x.m := by nlinarith only [ht, hmn]
  change ε * (x.k / x.a) ≤ x.box / x.a
  calc
    _ ≤ (x.m / (x.a : ℝ)^2) * (x.k / x.a) :=
      mul_le_mul_of_nonneg_right ((le_div_iff₀ (pow_pos x.a_pos 2)).2 hm') (by positivity)
    _ = ((x.m / x.a) * (x.k / x.a)) / x.a := by ring
    _ ≤ _ := div_le_div_of_nonneg_right x.m_mul_k_div_le_box x.a_pos.le

theorem degree_ratio_tendsto_one_of_bounded_gap {a b : ℕ → ℝ}
    (ha : Tendsto a atTop atTop) (hab : ∀ᶠ n in atTop, a n ≤ b n)
    (hgap : ∃ C : ℝ, ∀ᶠ n in atTop, b n - a n ≤ C) :
    Tendsto (fun n ↦ b n / a n) atTop (𝓝 1) := by
  obtain ⟨C, hC⟩ := hgap
  have hap : ∀ᶠ n in atTop, 0 < a n :=
    ((tendsto_atTop.1 ha) 1).mono fun _ hn ↦ zero_lt_one.trans_le hn
  have hzero : Tendsto (fun n ↦ (b n - a n) / a n) atTop (𝓝 0) := by
    refine squeeze_zero' (g := fun n ↦ C / a n)
      ((hab.and hap).mono fun n hn ↦ div_nonneg (sub_nonneg.mpr hn.1) hn.2.le)
      ((hC.and hap).mono fun n hn ↦ div_le_div_of_nonneg_right hn.1 hn.2.le) ?_
    simpa [div_eq_mul_inv, Pi.inv_def] using ha.inv_tendsto_atTop.const_mul C
  have hc : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hone := hc.add hzero
  apply (show Tendsto (fun n ↦ 1 + (b n - a n) / a n) atTop (𝓝 1) by simpa using hone).congr'
  filter_upwards [hap] with n hd
  field_simp
  ring

/-- The diverging logarithmic gain gives every fixed exponential gain. -/
theorem eventually_exponential_gain_of_large_box {F Q g W : ℕ → ℝ} {C : ℝ}
    (hW : Tendsto W atTop atTop)
    (hpos : ∀ᶠ n in atTop, 0 < F n ∧ 0 < Q n ∧ 0 < g n)
    (hlog : ∀ᶠ n in atTop, |(Real.log (Q n) - Real.log (F n)) / g n - Real.log (W n)| ≤ C)
    (c : ℝ) :
    ∀ᶠ n in atTop, 0 < F n ∧ Real.exp (c * g n) ≤ Q n / F n := by
  have hWlog : Tendsto (fun n ↦ Real.log (W n)) atTop atTop := Real.tendsto_log_atTop.comp hW
  filter_upwards [hpos, hlog, (tendsto_atTop.1 hWlog) (C + c)] with n hp he hWn
  have h := (abs_le.1 he).1
  have h' : c ≤ (Real.log (Q n) - Real.log (F n)) / g n := by linarith
  have hq := Real.exp_le_exp.mpr ((le_div_iff₀ hp.2.2).1 h')
  rw [← Real.log_div hp.2.1.ne' hp.1.ne', Real.exp_log (div_pos hp.2.1 hp.1)] at hq
  exact ⟨hp.1, hq⟩

end Foulkes.FixedScale
