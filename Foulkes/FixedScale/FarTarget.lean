import Foulkes.FixedScale.FarSequences

open Filter Topology

namespace Foulkes.FixedScale

/-- Lower saddle bounds for the retained target coefficient. The positive
prefactor is allowed to decay polynomially in the inner degree. -/
structure FarTargetSaddleBounds {r : ℕ} (Q : Configuration r → ℝ) (s : CaseSequence r) where
  spatialLog : ℕ → Fin (r + 3) → ℝ
  shiftedWeight : ℕ → Fin (r + 3) → ℝ
  countLog : ℕ → ℝ
  pressure : ℕ → ℝ
  prefactor : ℕ → ℝ
  spatialBound : ℝ
  weightBound : ℝ
  countBound : ℝ
  prefactorBound : ℝ
  spatialBound_nonneg : 0 ≤ spatialBound
  countBound_nonneg : 0 ≤ countBound
  prefactorBound_nonneg : 0 ≤ prefactorBound
  bounds : ∀ᶠ n in atTop,
    countLog n + Real.log ((s n).box / (s n).a) ≤ countBound ∧
    0 ≤ pressure n ∧ 0 < prefactor n ∧
    -prefactorBound * Real.log (s n).a ≤ Real.log (prefactor n) ∧
    (∀ i, 0 ≤ shiftedWeight n i ∧ spatialLog n i ≤ spatialBound / (s n).a) ∧
    (∑ i, shiftedWeight n i) ≤ weightBound * ((s n).a : ℝ)^2 ∧
    prefactor n * Real.exp (pressure n - (s n).b * countLog n -
      ∑ i, shiftedWeight n i * spatialLog n i) ≤ Q (s n)

theorem FarTargetSaddleBounds.eventually_log_lower {r : ℕ} {Q : Configuration r → ℝ}
    {s : CaseSequence r} (h : FarTargetSaddleBounds Q s)
    (hb : UpperBound (fun n ↦ (s n).b) (fun n ↦ (s n).a)) :
    ∃ K : ℝ, ∀ᶠ n in atTop, 0 < Q (s n) ∧
      (s n).b * Real.log ((s n).box / (s n).a) - K * (s n).a ≤ Real.log (Q (s n)) := by
  obtain ⟨C, -, hC⟩ := hb
  refine ⟨C * h.countBound + h.spatialBound * h.weightBound + h.prefactorBound, ?_⟩
  filter_upwards [h.bounds, hC] with n hn hCn
  obtain ⟨ht, hpressure, hp, hlogp, hx, hweights, hQ⟩ := hn
  let z := s n
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ mul_le_mul_of_nonneg_left (hx i).2 (hx i).1)
  have hspace : (∑ i, h.shiftedWeight n i * h.spatialLog n i) ≤
      (h.spatialBound * h.weightBound) * (z.a : ℝ) := by
    calc
      _ ≤ (∑ i, h.shiftedWeight n i) * (h.spatialBound / z.a) := by simpa only [Finset.sum_mul] using hs
      _ ≤ h.weightBound * (z.a : ℝ)^2 * (h.spatialBound / z.a) :=
        mul_le_mul_of_nonneg_right hweights (div_nonneg h.spatialBound_nonneg z.a_pos.le)
      _ = _ := by field_simp [z.a_pos.ne']
  have hcount : (z.b : ℝ) * (h.countLog n + Real.log (z.box / z.a)) ≤
      C * h.countBound * (z.a : ℝ) := by
    calc
      _ ≤ (z.b : ℝ) * h.countBound := mul_le_mul_of_nonneg_left ht (by positivity)
      _ ≤ (C * z.a) * h.countBound := mul_le_mul_of_nonneg_right hCn h.countBound_nonneg
      _ = _ := by ring
  have hpref : -h.prefactorBound * (z.a : ℝ) ≤ Real.log (h.prefactor n) := by
    have hlog : Real.log z.a ≤ z.a := (Real.log_le_sub_one_of_pos z.a_pos).trans (by linarith)
    exact (mul_le_mul_of_nonpos_left hlog (neg_nonpos.mpr h.prefactorBound_nonneg)).trans hlogp
  have hQ₀ : 0 < Q z := (mul_pos hp (Real.exp_pos _)).trans_le hQ
  refine ⟨hQ₀, ?_⟩
  have hlogQ := Real.log_le_log (mul_pos hp (Real.exp_pos _)) hQ
  rw [Real.log_mul hp.ne' (Real.exp_ne_zero _), Real.log_exp] at hlogQ
  change (z.b : ℝ) * Real.log (z.box / z.a) -
      (C * h.countBound + h.spatialBound * h.weightBound + h.prefactorBound) * z.a ≤ _
  nlinarith only [hspace, hcount, hpref, hpressure, hlogQ]

def FarTargetSaddleInput {r : ℕ} (Q : Configuration r → ℝ) : Prop :=
  ∀ s : CaseSequence r, Tendsto (fun n ↦ (s n).a) atTop atTop →
    Tendsto (fun n ↦ (s n).box / (s n).a) atTop atTop →
    UpperBound (fun n ↦ (s n).b) (fun n ↦ (s n).a) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Nonempty (FarTargetSaddleBounds Q (s ∘ φ))

theorem farTargetLogInput_of_saddles {r : ℕ} {Q : Configuration r → ℝ}
    (h : FarTargetSaddleInput Q) : FarTargetLogInput Q := by
  intro s ha hW hb
  let error (n : ℕ) : ℝ :=
    (((s n).b : ℝ) * Real.log ((s n).box / (s n).a) - Real.log (Q (s n))) / (s n).a
  have hsub (φ : ℕ → ℕ) (hφ : StrictMono φ) :
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in atTop,
        0 < Q (s (φ (ψ n))) ∧ error (φ (ψ n)) ≤ K := by
    have hφ' := hφ.tendsto_atTop
    obtain ⟨ψ, hψ, ⟨hψb⟩⟩ := h (s ∘ φ) (ha.comp hφ') (hW.comp hφ') (hb.comp hφ')
    obtain ⟨K, hK⟩ := hψb.eventually_log_lower ((hb.comp hφ').comp hψ.tendsto_atTop)
    refine ⟨ψ, hψ, max 1 K, by positivity, hK.mono fun n hn ↦ ⟨hn.1, ?_⟩⟩
    have hK' : error (φ (ψ n)) ≤ K := by
      dsimp [error]
      have hh := hn.2
      simp only [Function.comp_apply] at hh
      exact (div_le_iff₀ (s (φ (ψ n))).a_pos).2 (by linarith only [hh])
    exact hK'.trans (le_max_right _ _)
  have hp : ∀ᶠ n in atTop, 0 < Q (s n) := eventually_of_subseq fun φ hφ ↦ by
    obtain ⟨ψ, hψ, K, hK, he⟩ := hsub φ hφ
    exact ⟨ψ, hψ, he.mono fun _ hn ↦ hn.1⟩
  obtain ⟨K, -, hK⟩ := eventually_bounded_of_subseq (f := error) fun φ hφ ↦ by
    obtain ⟨ψ, hψ, K, hK, he⟩ := hsub φ hφ
    exact ⟨ψ, hψ, K, hK, he.mono fun _ hn ↦ hn.2⟩
  refine ⟨K, ?_⟩
  filter_upwards [hp, hK] with n hn he
  refine ⟨hn, ?_⟩
  have hh := (div_le_iff₀ (s n).a_pos).1 he
  linarith only [hh]

end Foulkes.FixedScale
