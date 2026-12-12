import Foulkes.FixedScale.BinaryErrors
import Foulkes.FixedScale.Comparison
import Foulkes.FixedScale.Gain

open Filter Topology

namespace Foulkes.FixedScale

/-- The coefficient expansion after Fourier inversion, with the long
errors grouped by their principal parent and the short errors bounded by
the degree-one principal term. -/
structure BinaryInversionBounds {r : ℕ} (F Q : Configuration r → ℝ) (s : CaseSequence r) where
  Principal : Type
  Long : Type
  Short : Type
  main : ℕ → Finset Principal
  long : ℕ → Principal → Finset Long
  short : ℕ → Finset Short
  P : ℕ → Principal → ℝ
  L : ℕ → Principal → Long → ℝ
  S : ℕ → Short → ℝ
  base : ℕ → Principal
  longScale : ℝ
  shortScale : ℝ
  shortBase : ℝ
  prefactor : ℝ
  loss : ℕ → ℕ
  longScale_nonneg : 0 ≤ longScale
  shortScale_nonneg : 0 ≤ shortScale
  shortBase_nonneg : 0 ≤ shortBase
  prefactor_nonneg : 0 ≤ prefactor
  short_loss : ∀ᶠ n in atTop, (s n).tail ≤ 10 * loss n ∧ 1 ≤ loss n
  positive_principal : ∀ᶠ n in atTop,
    base n ∈ main n ∧ 0 < P n (base n) ∧ ∀ i ∈ main n, 0 ≤ P n i
  long_bound : ∀ᶠ n in atTop, ∀ i ∈ main n,
    (∑ j ∈ long n i, |L n i j|) ≤
      longScale * (∑' j : ℕ, ((j : ℝ) + 2)^2 *
        (prefactor * (((s n).tail : ℝ) / Real.sqrt (s n).m))^(j + 1)) * P n i
  short_bound : ∀ᶠ n in atTop,
    (∑ j ∈ short n, |S n j|) ≤
      shortScale * ((s n).tail : ℝ)^2 * shortBase^((s n).tail) *
        (((s n).tail : ℝ) / Real.sqrt (s n).m)^(loss n) * P n (base n)
  expansion : ∀ᶠ n in atTop, Q (s n) - F (s n) =
    (∑ i ∈ main n, P n i) + (∑ i ∈ main n, ∑ j ∈ long n i, L n i j) +
      ∑ j ∈ short n, S n j

theorem BinaryInversionBounds.eventually_strict {r : ℕ} {F Q : Configuration r → ℝ}
    {s : CaseSequence r} (h : BinaryInversionBounds F Q s)
    (htail : Tendsto (fun n ↦ ((s n).tail : ℝ) / Real.sqrt (s n).m) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, F (s n) < Q (s n) := by
  let x (n : ℕ) : ℝ := ((s n).tail : ℝ) / Real.sqrt (s n).m
  let eL (n : ℕ) : ℝ := h.longScale * ∑' j : ℕ, ((j : ℝ) + 2)^2 * (h.prefactor * x n)^(j + 1)
  let eS (n : ℕ) : ℝ := h.shortScale * (((s n).tail : ℝ)^2 *
    h.shortBase^((s n).tail) * (x n)^(h.loss n))
  have hx₀ (n : ℕ) : 0 ≤ x n := by dsimp [x]; positivity
  have hlong : Tendsto (fun n ↦ h.prefactor * x n) atTop (𝓝 0) := by
    simpa using htail.const_mul h.prefactor
  have heL : Tendsto eL atTop (𝓝 0) := by
    simpa [eL] using (binary_long_cost_tendsto_zero
      (Eventually.of_forall fun n ↦ mul_nonneg h.prefactor_nonneg (hx₀ n)) hlong).const_mul h.longScale
  have heS : Tendsto eS atTop (𝓝 0) := by
    simpa [eS] using (binary_short_cost_tendsto_zero h.shortBase_nonneg
      (Eventually.of_forall hx₀) htail h.short_loss).const_mul h.shortScale
  refine binary_grouped_difference_eventually_pos h.positive_principal h.long_bound
    ?_ heL heS h.expansion
  filter_upwards [h.short_bound] with n hn
  refine ⟨?_, ?_⟩
  · exact mul_nonneg h.shortScale_nonneg
      (mul_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg h.shortBase_nonneg _)) (pow_nonneg (hx₀ n) _))
  · convert hn using 1
    dsimp [eS, x]
    ring

def BinaryInversionInput {r : ℕ} (F Q : Configuration r → ℝ) : Prop :=
  ∀ s : CaseSequence r, Tendsto (fun n ↦ (s n).a) atTop atTop →
  (∀ n, (s n).Normal) →
  (∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, c * (((s n).a : ℝ) / Real.log (s n).a)^2 ≤ (s n).m) →
  Tendsto (fun n ↦ ((s n).tail : ℝ) / Real.sqrt (s n).m) atTop (𝓝 0) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Nonempty (BinaryInversionBounds F Q (s ∘ φ))

theorem comparison_of_binary_region {r : ℕ} {F Q : Configuration r → ℝ}
    (h : BinaryInversionInput F Q)
    {s : CaseSequence r} (ha : Tendsto (fun n ↦ (s n).a) atTop atTop) (hn : ∀ n, (s n).Normal)
    (hm : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, c * (((s n).a : ℝ) / Real.log (s n).a)^2 ≤ (s n).m)
    (htail : Tendsto (fun n ↦ ((s n).tail : ℝ) / Real.sqrt (s n).m) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, F (s n) ≤ Q (s n) := by
  apply eventually_of_subseq
  intro φ hφ
  have hφ' := hφ.tendsto_atTop
  obtain ⟨c,hc,hm⟩ := hm
  obtain ⟨ψ,hψ,⟨hb⟩⟩ := h (s ∘ φ) (ha.comp hφ') (fun n ↦ hn (φ n))
    ⟨c, hc, hφ'.eventually hm⟩ (htail.comp hφ')
  have he := hb.eventually_strict (htail.comp ((hφ.comp hψ).tendsto_atTop))
  exact ⟨ψ, hψ, he.mono fun _ hn ↦ hn.le⟩

end Foulkes.FixedScale
