import Foulkes.FixedScale.Comparison
import Foulkes.FixedScale.UniformGain

open Filter Topology

namespace Foulkes.FixedScale

private theorem tendsto_real_nat {f : ℕ → ℕ}
    (h : Tendsto (fun n ↦ (f n : ℝ)) atTop atTop) : Tendsto f atTop atTop :=
  tendsto_atTop.2 fun k ↦ ((tendsto_atTop.1 h) (k : ℝ)).mono fun n hn ↦ by exact_mod_cast hn


/-- If every size-diverging sequence has a subsequence with an exponential
gain, the exponent and threshold can be chosen uniformly. -/
theorem uniform_exponential_gain_of_subsequences {X : Type*} (a g F Q : X → ℝ)
    (hgap : ∀ x, 0 ≤ g x)
    (h : ∀ s : ℕ → X, Tendsto (a ∘ s) atTop atTop →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ c : ℝ, 0 < c ∧
        ∀ᶠ n in atTop, 0 < F (s (φ n)) ∧ Real.exp (c * g (s (φ n))) ≤ Q (s (φ n)) / F (s (φ n))) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ x : X, (N : ℝ) ≤ a x →
      0 < F x ∧ Real.exp (c * g x) ≤ Q x / F x := by
  classical
  by_contra hno
  let c (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hc (n : ℕ) : 0 < c n := by dsimp [c]; positivity
  have hex (n : ℕ) : ∃ x : X, (n : ℝ) ≤ a x ∧
      ¬(0 < F x ∧ Real.exp (c n * g x) ≤ Q x / F x) := by
    by_contra! he
    exact hno ⟨c n, hc n, n, he⟩
  choose s ha hbad using hex
  have ha' : Tendsto (a ∘ s) atTop atTop := tendsto_atTop_mono ha tendsto_natCast_atTop_atTop
  obtain ⟨φ, hφ, d, hd, hgain⟩ := h s ha'
  have hnat : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have hc₀ : Tendsto c atTop (𝓝 0) := by
    simpa only [c, one_div, Pi.inv_def] using hnat.inv_tendsto_atTop
  have he : ∀ᶠ n in atTop, c (φ n) < d := hφ.tendsto_atTop.eventually ((tendsto_order.1 hc₀).2 d hd)
  obtain ⟨n, hn, hFn, hQn⟩ := (he.and hgain).exists
  apply hbad (φ n)
  refine ⟨hFn, (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hn.le (hgap _))).trans hQn⟩

variable {r : ℕ}

noncomputable def logGainError (F Q : Configuration r → ℝ) (x : Configuration r) : ℝ :=
  |(Real.log (Q x) - Real.log (F x)) / ((x.b : ℝ) - x.a) - Real.log (x.box / x.a)|

/-- Discrete saddle estimates for the divergent box regime. The last bound
compares the multiplicity prefactors after removing the saddle exponents. -/
structure LargeBoxSaddleBounds (F Q : Configuration r → ℝ) (s : CaseSequence r) where
  source : ℕ → Bool → ℝ
  target : ℕ → Bool → ℝ
  ts : ℕ → ℝ
  tt : ℕ → ℝ
  saddleBound : ℝ
  pressureBound : ℝ
  prefactorBound : ℝ
  prefactor_nonneg : 0 ≤ prefactorBound
  bounds : ∀ᶠ n in atTop,
    0 < F (s n) ∧ 0 < Q (s n) ∧
    source n false ≤ source n true ∧ target n true ≤ target n false ∧
    |Real.log (ts n) + Real.log ((s n).box / (s n).a)| ≤ saddleBound ∧
    |Real.log (tt n) + Real.log ((s n).box / (s n).a)| ≤ saddleBound ∧
    |target n false - source n false + (((s n).b : ℝ) - (s n).a) * Real.log (ts n)| ≤
      pressureBound * (((s n).b : ℝ) - (s n).a) ∧
    |target n true - source n true + (((s n).b : ℝ) - (s n).a) * Real.log (tt n)| ≤
      pressureBound * (((s n).b : ℝ) - (s n).a) ∧
    |Real.log (Q (s n)) - Real.log (F (s n)) - (target n true - source n false)| ≤
      prefactorBound

private theorem one_le_degree_gap (x : Configuration r) (h : x.a < x.b) :
    1 ≤ (x.b : ℝ) - x.a := by
  rw [le_sub_iff_add_le]
  exact_mod_cast (show 1 + x.a ≤ x.b by omega)

theorem LargeBoxSaddleBounds.eventually_bounded_error {F Q : Configuration r → ℝ}
    {s : CaseSequence r} (h : LargeBoxSaddleBounds F Q s)
    (hstrict : ∀ᶠ n in atTop, (s n).a < (s n).b) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in atTop,
      0 < F (s n) ∧ 0 < Q (s n) ∧ logGainError F Q (s n) ≤ K := by
  refine ⟨max 1 (h.saddleBound + h.pressureBound + h.prefactorBound), by positivity, ?_⟩
  filter_upwards [h.bounds, hstrict] with n hn hlt
  obtain ⟨hF, hQ, hs, ht, hts, htt, hes, het, hp⟩ := hn
  have hg := one_le_degree_gap (s n) hlt
  exact ⟨hF, hQ, (normalized_log_gain hg h.prefactor_nonneg
    (saddle_log_gain hs ht (zero_le_one.trans hg) hts htt hes het) hp).trans (le_max_right _ _)⟩

/-- The required estimates may be proved after selecting a subsequence with
convergent normalized saddle data. -/
def LargeBoxSaddleInput (F Q : Configuration r → ℝ) : Prop :=
  ∀ C : ℝ, 1 < C → ∀ s : CaseSequence r, Tendsto (fun n ↦ (s n).a) atTop atTop →
    (∀ᶠ n in atTop, (s n).a < (s n).b) →
    (∀ᶠ n in atTop, ((s n).b : ℝ) ≤ C * (s n).a) →
    Tendsto (fun n ↦ (s n).box / (s n).a) atTop atTop →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Nonempty (LargeBoxSaddleBounds F Q (s ∘ φ))

theorem eventually_largeBox_normalized_gain {F Q : Configuration r → ℝ}
    (h : LargeBoxSaddleInput F Q) {C : ℝ} (hC : 1 < C)
    {s : CaseSequence r} (ha : Tendsto (fun n ↦ (s n).a) atTop atTop)
    (hstrict : ∀ᶠ n in atTop, (s n).a < (s n).b)
    (hb : ∀ᶠ n in atTop, ((s n).b : ℝ) ≤ C * (s n).a)
    (hbox : Tendsto (fun n ↦ (s n).box / (s n).a) atTop atTop) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in atTop,
      0 < F (s n) ∧ 0 < Q (s n) ∧ logGainError F Q (s n) ≤ K := by
  have hsub (φ : ℕ → ℕ) (hφ : StrictMono φ) :
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in atTop,
        0 < F (s (φ (ψ n))) ∧ 0 < Q (s (φ (ψ n))) ∧ logGainError F Q (s (φ (ψ n))) ≤ K := by
    have hφ' := hφ.tendsto_atTop
    obtain ⟨ψ, hψ, ⟨hs⟩⟩ := h C hC (s ∘ φ) (ha.comp hφ')
      (hφ'.eventually hstrict) (hφ'.eventually hb) (hbox.comp hφ')
    exact ⟨ψ, hψ, hs.eventually_bounded_error ((hφ.comp hψ).tendsto_atTop.eventually hstrict)⟩
  have hpos : ∀ᶠ n in atTop, 0 < F (s n) ∧ 0 < Q (s n) := eventually_of_subseq fun φ hφ ↦ by
    obtain ⟨ψ, hψ, K, hK, he⟩ := hsub φ hφ
    exact ⟨ψ, hψ, he.mono fun _ hn ↦ ⟨hn.1, hn.2.1⟩⟩
  obtain ⟨K, hK, he⟩ := eventually_bounded_of_subseq (f := fun n ↦ logGainError F Q (s n))
    (fun φ hφ ↦ by
      obtain ⟨ψ, hψ, K, hK, he⟩ := hsub φ hφ
      exact ⟨ψ, hψ, K, hK, he.mono fun _ hn ↦ hn.2.2⟩)
  exact ⟨K, hK, (hpos.and he).mono fun _ hn ↦ ⟨hn.1.1, hn.1.2, hn.2⟩⟩

/-- The uniform constant in the logarithmic gain can depend on dimension
and the bound on the degree ratio. -/
theorem uniform_largeBox_normalized_gain {F Q : Configuration r → ℝ}
    (h : LargeBoxSaddleInput F Q) {C : ℝ} (hC : 1 < C) :
    ∃ K : ℝ, 0 < K ∧ ∃ N : ℕ, ∀ x : Configuration r, N ≤ x.a →
      (N : ℝ) ≤ x.box / x.a → x.a < x.b → (x.b : ℝ) ≤ C * x.a →
      0 < F x ∧ 0 < Q x ∧ logGainError F Q x ≤ K := by
  let X := {x : Configuration r // x.a < x.b ∧ (x.b : ℝ) ≤ C * x.a}
  let a (x : X) : ℝ := x.val.a
  let W (x : X) : ℝ := x.val.box / x.val.a
  have hseq (s : ℕ → X) (ha : Tendsto (a ∘ s) atTop atTop) (hW : Tendsto (W ∘ s) atTop atTop) :
      ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in atTop,
        0 < F (s n).val ∧ 0 < Q (s n).val ∧ logGainError F Q (s n).val ≤ K :=
    eventually_largeBox_normalized_gain h hC (s := fun n ↦ (s n).val) (tendsto_real_nat ha)
      (Eventually.of_forall fun n ↦ (s n).property.1)
      (Eventually.of_forall fun n ↦ (s n).property.2) hW
  obtain ⟨K, hK, N, hN⟩ := uniform_bound_of_sequence_bounds a W (fun x ↦ logGainError F Q x.val)
    (fun s ha hW ↦ by
      obtain ⟨K, hK, hs⟩ := hseq s ha hW
      exact ⟨K, hK, hs.mono fun _ hn ↦ hn.2.2⟩)
  obtain ⟨M, hM⟩ := uniform_eventual_of_sequences a W (fun x ↦ 0 < F x.val ∧ 0 < Q x.val)
    (fun s ha hW ↦ by
      obtain ⟨_, _, hs⟩ := hseq s ha hW
      exact hs.mono fun _ hn ↦ ⟨hn.1, hn.2.1⟩)
  refine ⟨K, hK, max N M, fun x hxa hxW hxb hbx ↦ ?_⟩
  let z : X := ⟨x,hxb,hbx⟩
  have hN₁ : (N : ℝ) ≤ a z := by
    change (N : ℝ) ≤ x.a
    exact_mod_cast (le_max_left N M).trans hxa
  have hM₁ : (M : ℝ) ≤ a z := by
    change (M : ℝ) ≤ x.a
    exact_mod_cast (le_max_right N M).trans hxa
  have hN₂ : (N : ℝ) ≤ W z := (by exact_mod_cast le_max_left N M : (N : ℝ) ≤ max N M).trans hxW
  have hM₂ : (M : ℝ) ≤ W z := (by exact_mod_cast le_max_right N M : (M : ℝ) ≤ max N M).trans hxW
  exact ⟨(hM z hM₁ hM₂).1, (hM z hM₁ hM₂).2, hN z hN₁ hN₂⟩

/-- The saddle pressure provides a positive leading coefficient. Remaining
corrections are bounded, with a vanishing contribution near equal degrees. -/
structure BoundedThirdSaddleBounds (F Q : Configuration r → ℝ) (s : CaseSequence r) where
  source : ℕ → ℝ
  target : ℕ → ℝ
  error : ℕ → ℝ
  slope : ℝ
  slope_pos : 0 < slope
  pressure_gain : ∀ᶠ n in atTop,
    slope * (((s n).b : ℝ) - (s n).a) ≤ ((s n).a : ℝ) * (target n - source n)
  multiplicities : ∀ᶠ n in atTop,
    0 < F (s n) ∧ 0 < Q (s n) ∧ ((s n).a : ℝ) * (target n - source n) - error n ≤
      Real.log (Q (s n)) - Real.log (F (s n))
  error_bounded : ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in atTop, error n ≤ K
  error_near_diagonal : ∀ φ : ℕ → ℕ, StrictMono φ →
    Tendsto (fun n ↦ ((s (φ n)).b : ℝ) / (s (φ n)).a) atTop (𝓝 1) →
      Tendsto (error ∘ φ) atTop (𝓝 0)

theorem BoundedThirdSaddleBounds.eventually_exponential_gain {F Q : Configuration r → ℝ}
    {s : CaseSequence r} (h : BoundedThirdSaddleBounds F Q s)
    (ha : Tendsto (fun n ↦ (s n).a) atTop atTop)
    (hstrict : ∀ᶠ n in atTop, (s n).a < (s n).b) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
      0 < F (s n) ∧ Real.exp (c * (((s n).b : ℝ) - (s n).a)) ≤ Q (s n) / F (s n) := by
  have hsmall (φ : ℕ → ℕ) (hφ : StrictMono φ)
      (hg : ∃ B : ℝ, 0 < B ∧ ∀ᶠ n in atTop, ((s (φ n)).b : ℝ) - (s (φ n)).a ≤ B) :
      Tendsto (h.error ∘ φ) atTop (𝓝 0) := by
    apply h.error_near_diagonal φ hφ
    apply degree_ratio_tendsto_one_of_bounded_gap
    · exact (tendsto_natCast_atTop_atTop (R := ℝ)).comp (ha.comp hφ.tendsto_atTop)
    · exact Eventually.of_forall fun n ↦ by exact_mod_cast (s (φ n)).a_le_b
    · obtain ⟨B, -, hB⟩ := hg
      exact ⟨B, hB⟩
  have hg := hstrict.mono fun n hn ↦ one_le_degree_gap (s n) hn
  have hpos : ∀ᶠ n in atTop, 0 < F (s n) ∧ 0 < Q (s n) :=
    h.multiplicities.mono fun _ hn ↦ ⟨hn.1, hn.2.1⟩
  have hlower := (h.pressure_gain.and h.multiplicities).mono fun _ hn ↦
    (sub_le_sub_right hn.1 _).trans hn.2.2.2
  exact ⟨h.slope / 2, half_pos h.slope_pos,
    Foulkes.FixedScale.eventually_exponential_gain h.slope_pos hg h.error_bounded hsmall hpos hlower⟩

def BoundedThirdSaddleInput (F Q : Configuration r → ℝ) : Prop :=
  ∀ (C ε : ℝ), 1 < C → 0 < ε → ∀ s : CaseSequence r,
    Tendsto (fun n ↦ (s n).a) atTop atTop →
    (∀ᶠ n in atTop, (s n).a < (s n).b) →
    (∀ᶠ n in atTop, ((s n).b : ℝ) ≤ C * (s n).a) →
    (∀ᶠ n in atTop, ε * ((s n).a : ℝ) * (s n).b ≤ (s n).m ∧ ε * (s n).a ≤ (s n).k) →
    UpperBound (fun n ↦ (s n).k) (fun n ↦ (s n).a) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Nonempty (BoundedThirdSaddleBounds F Q (s ∘ φ))

theorem uniform_comparable_exponential_gain {F Q : Configuration r → ℝ}
    (hlarge : LargeBoxSaddleInput F Q) (hbounded : BoundedThirdSaddleInput F Q)
    {C ε : ℝ} (hC : 1 < C) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ x : Configuration r, N ≤ x.a →
      x.a < x.b → (x.b : ℝ) ≤ C * x.a →
      ε * (x.a : ℝ) * x.b ≤ x.m → ε * x.a ≤ x.k →
      0 < F x ∧ Real.exp (c * ((x.b : ℝ) - x.a)) ≤ Q x / F x := by
  let X := {x : Configuration r // x.a < x.b ∧ (x.b : ℝ) ≤ C * x.a ∧
    ε * (x.a : ℝ) * x.b ≤ x.m ∧ ε * x.a ≤ x.k}
  let a (x : X) : ℝ := x.val.a
  let g (x : X) : ℝ := (x.val.b : ℝ) - x.val.a
  have hgap (x : X) : 0 ≤ g x := (zero_le_one.trans (one_le_degree_gap x.val x.property.1))
  have hseq (s : ℕ → X) (ha : Tendsto (a ∘ s) atTop atTop) :
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ c : ℝ, 0 < c ∧
        ∀ᶠ n in atTop, 0 < F (s (φ n)).val ∧
          Real.exp (c * g (s (φ n))) ≤ Q (s (φ n)).val / F (s (φ n)).val := by
    let t : CaseSequence r := fun n ↦ (s n).val
    have ha' : Tendsto (fun n ↦ (t n).a) atTop atTop := tendsto_real_nat ha
    have hb : ∀ n, ((t n).b : ℝ) ≤ C * (t n).a := fun n ↦ (s n).property.2.1
    have hstrict : ∀ n, (t n).a < (t n).b := fun n ↦ (s n).property.1
    have hrows : ∀ n, ε * ((t n).a : ℝ) * (t n).b ≤ (t n).m ∧ ε * (t n).a ≤ (t n).k :=
      fun n ↦ (s n).property.2.2
    rcases bounded_or_subseq_tendsto_atTop (fun n ↦ (t n).k / (t n).a)
      with ⟨B, hB, hbnd⟩ | ⟨φ, hφ, hdiv⟩
    · have hbnd' : UpperBound (fun n ↦ (t n).k) (fun n ↦ (t n).a) :=
        ⟨B, hB, hbnd.mono fun n hn ↦ (div_le_iff₀ (t n).a_pos).1 hn⟩
      obtain ⟨φ, hφ, ⟨hs⟩⟩ := hbounded C ε hC hε t ha' (Eventually.of_forall hstrict)
        (Eventually.of_forall hb) (Eventually.of_forall hrows) hbnd'
      obtain ⟨c, hc, he⟩ := hs.eventually_exponential_gain (ha'.comp hφ.tendsto_atTop)
        (Eventually.of_forall fun n ↦ hstrict (φ n))
      exact ⟨φ, hφ, c, hc, he⟩
    · have hP := box_div_tendsto_atTop_of_third_row (s := t ∘ φ) hε
        (Eventually.of_forall fun n ↦ (hrows (φ n)).1) hdiv
      obtain ⟨K, hK, hnorm⟩ := eventually_largeBox_normalized_gain hlarge hC
        (ha'.comp hφ.tendsto_atTop) (Eventually.of_forall fun n ↦ hstrict (φ n))
        (Eventually.of_forall fun n ↦ hb (φ n)) hP
      refine ⟨φ, hφ, 1, zero_lt_one, eventually_exponential_gain_of_large_box (C := K) hP ?_ ?_ 1⟩
      · exact hnorm.mono fun n hn ↦ ⟨hn.1, hn.2.1, zero_lt_one.trans_le
          (one_le_degree_gap (t (φ n)) (hstrict (φ n)))⟩
      · exact hnorm.mono fun _ hn ↦ hn.2.2

  obtain ⟨c, hc, N, hN⟩ := uniform_exponential_gain_of_subsequences a g
    (fun x ↦ F x.val) (fun x ↦ Q x.val) hgap hseq
  refine ⟨c, hc, N, fun x ha hab hb hm hk ↦ ?_⟩
  let z : X := ⟨x, hab, hb, hm, hk⟩
  have haz : (N : ℝ) ≤ a z := by
    change (N : ℝ) ≤ x.a
    exact_mod_cast ha
  exact hN z haz

theorem comparison_of_gain_region {F Q : Configuration r → ℝ}
    (hlarge : LargeBoxSaddleInput F Q) (hbounded : BoundedThirdSaddleInput F Q)
    {s : CaseSequence r} (ha : Tendsto (fun n ↦ (s n).a) atTop atTop)
    (hn : ∀ n, (s n).Normal)
    (hb : UpperBound (fun n ↦ (s n).b) (fun n ↦ (s n).a))
    (hrows : ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in atTop,
      ε * ((s n).a : ℝ) * (s n).b ≤ (s n).m ∧ ε * (s n).a ≤ (s n).k) :
    ∀ᶠ n in atTop, F (s n) ≤ Q (s n) := by
  obtain ⟨C, _, hC⟩ := hb
  obtain ⟨ε, hε, hεn⟩ := hrows
  obtain ⟨c, hc, N, hN⟩ := uniform_comparable_exponential_gain hlarge hbounded
    (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (le_max_left 2 C)) hε
  filter_upwards [(tendsto_atTop.1 ha) N, hC, hεn] with n han hbn hrn
  have hb' := hbn.trans (mul_le_mul_of_nonneg_right (le_max_right 2 C) (s n).a_pos.le)
  obtain ⟨hF, hg⟩ := hN (s n) han (hn n).2.2.1 hb' hrn.1 hrn.2
  have hexp : 1 ≤ Real.exp (c * (((s n).b : ℝ) - (s n).a)) := Real.one_le_exp
    (mul_nonneg hc.le (zero_le_one.trans (one_le_degree_gap (s n) (hn n).2.2.1)))
  simpa only [one_mul] using (le_div_iff₀ hF).1 (hexp.trans hg)

theorem comparison_of_largeBox_and_bounded_degrees {F Q : Configuration r → ℝ}
    (hlarge : LargeBoxSaddleInput F Q)
    {s : CaseSequence r} (ha : Tendsto (fun n ↦ (s n).a) atTop atTop)
    (hn : ∀ n, (s n).Normal)
    (hb : UpperBound (fun n ↦ (s n).b) (fun n ↦ (s n).a))
    (hbox : Tendsto (fun n ↦ (s n).box / (s n).a) atTop atTop) :
    ∀ᶠ n in atTop, F (s n) ≤ Q (s n) := by
  obtain ⟨C, _, hC⟩ := hb
  have hC' : ∀ᶠ n in atTop, ((s n).b : ℝ) ≤ max 2 C * (s n).a :=
    hC.mono fun n hn ↦ hn.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (s n).a_pos.le)
  obtain ⟨K, -, hnorm⟩ := eventually_largeBox_normalized_gain hlarge
    (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (le_max_left 2 C))
    ha (Eventually.of_forall fun n ↦ (hn n).2.2.1) hC' hbox
  have hp : ∀ᶠ n in atTop, 0 < F (s n) ∧ 0 < Q (s n) ∧ 0 < ((s n).b : ℝ) - (s n).a :=
    hnorm.mono fun n h₀ ↦ ⟨h₀.1, h₀.2.1, zero_lt_one.trans_le
    (one_le_degree_gap (s n) (hn n).2.2.1)⟩
  filter_upwards [eventually_exponential_gain_of_large_box hbox hp
    (hnorm.mono fun _ hn ↦ hn.2.2) 0] with n he
  have hg : 1 ≤ Q (s n) / F (s n) := by simpa using he.2
  simpa only [one_mul] using (le_div_iff₀ he.1).1 hg


/-- Only a subsequence with degree ratio tending to infinity needs the
rectangle reduction in the large-box region. -/
theorem comparison_of_largeBox_region {F Q : Configuration r → ℝ}
    (hlarge : LargeBoxSaddleInput F Q)
    (hfar : ∀ s : CaseSequence r, Tendsto (fun n ↦ (s n).a) atTop atTop →
      (∀ n, (s n).Normal) →
      Tendsto (fun n ↦ (s n).box / (s n).a) atTop atTop →
      Tendsto (fun n ↦ ((s n).b : ℝ) / (s n).a) atTop atTop →
      ∀ᶠ n in atTop, F (s n) ≤ Q (s n))
    {s : CaseSequence r} (ha : Tendsto (fun n ↦ (s n).a) atTop atTop)
    (hn : ∀ n, (s n).Normal)
    (hbox : Tendsto (fun n ↦ (s n).box / (s n).a) atTop atTop) :
    ∀ᶠ n in atTop, F (s n) ≤ Q (s n) := by
  apply eventually_of_subseq
  intro φ hφ
  have hφ' := hφ.tendsto_atTop
  rcases bounded_or_subseq_tendsto_atTop (fun n ↦ ((s (φ n)).b : ℝ) / (s (φ n)).a)
    with ⟨C, hC, hb⟩ | ⟨ψ, hψ, hdiv⟩
  · have hbound : UpperBound (fun n ↦ (s (φ n)).b) (fun n ↦ (s (φ n)).a) :=
      ⟨C, hC, hb.mono fun n hn ↦ (div_le_iff₀ (s (φ n)).a_pos).1 hn⟩
    exact ⟨id, strictMono_id, comparison_of_largeBox_and_bounded_degrees hlarge
      (s := s ∘ φ) (ha.comp hφ') (fun n ↦ hn (φ n)) hbound (hbox.comp hφ')⟩
  · have hs := (hφ.comp hψ).tendsto_atTop
    exact ⟨ψ, hψ, hfar (s ∘ φ ∘ ψ) (ha.comp hs) (fun n ↦ hn (φ (ψ n)))
      (hbox.comp hs) hdiv⟩

end Foulkes.FixedScale
