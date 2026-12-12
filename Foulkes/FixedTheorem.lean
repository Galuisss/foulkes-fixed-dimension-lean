import Foulkes.MarkedBinary.Exact
import Foulkes.FixedScale.Poisson.Euler
import Foulkes.Transition.EmptyExpansion.Integral
import Foulkes.FixedScale.ShiftProof
import Foulkes.FixedComparison
import Foulkes.FixedScale.GainComparison
import Foulkes.CanonicalSchurOrder
import Foulkes.FixedScale.FarSource
import Foulkes.FixedScale.RectangleAdd
import Foulkes.FixedScale.BinaryAsymptoticComparison

namespace Foulkes.FixedScale
open Filter Topology Foulkes.FixedScale.Configuration
noncomputable section

variable {r : ℕ}

/-- Both conclusions of the quantitative theorem, uniformly in the partition
and the two degrees, including bounded tails and repeated rows. -/
theorem quantitative_gain
    {C ε : ℝ} (hC : 1 < C) (hε : 0 < ε) :
    (∃ K : ℝ, 0 < K ∧ ∃ N : ℕ, ∀ x : Configuration r, N ≤ x.a →
      (N:ℝ) ≤ x.volumeRatio → x.a < x.b → (x.b:ℝ) ≤ C * x.a →
      0 < x.sourceMultiplicity ∧ 0 < x.targetMultiplicity ∧
      |(Real.log x.targetMultiplicity - Real.log x.sourceMultiplicity) / x.gap -
        Real.log x.volumeRatio| ≤ K) ∧
    (∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ x : Configuration r, N ≤ x.a →
      x.a < x.b → (x.b:ℝ) ≤ C * x.a →
      ε * (x.a:ℝ) * x.b ≤ x.m → ε * x.a ≤ x.k →
      0 < x.sourceMultiplicity ∧ Real.exp (c * x.gap) ≤ x.targetMultiplicity / x.sourceMultiplicity) :=
  ⟨uniform_largeBox_normalized_gain (largeBox_of_discrete (LargeBox.discrete_input (euler_bounds r).large)) hC,
   uniform_comparable_exponential_gain (largeBox_of_discrete (LargeBox.discrete_input (euler_bounds r).large)) (Color.boundedThird (euler_bounds r).color) hC hε⟩

theorem source_ge_one (x : Configuration r) (hp : 0 < x.sourceMultiplicity) :
    1 ≤ x.sourceMultiplicity := by
  unfold sourceMultiplicity at hp ⊢
  exact_mod_cast (show 1 ≤ OAI.Problem346.FiniteCharacter.schurMultiplicity x.a x.b x.rows from
    Int.add_one_le_of_lt (by exact_mod_cast hp))

/-- Strict Schur comparison throughout the transition region. -/
theorem transition_comparison {q : CaseSequence r} (h : Transition.Assembly.RangeData q) :
    Transition.Assembly.Strict q :=
  Transition.Assembly.transition_of_empty
    (Transition.EmptyCurve.emptyComparison_of_integral (Transition.EmptyExpansion.integral_input r)) h

private theorem fixed_dimension_ge_three (r : ℕ) :
    ∃ a₀ : ℕ, ∀ a b : ℕ, a₀ ≤ a → a ≤ b → Order (r+3) a b ∧ Embeds (r+3) a b := by
  have large := largeBox_of_discrete (LargeBox.discrete_input (euler_bounds r).large)
  have bounded := Color.boundedThird (euler_bounds r).color
  apply fixed_dimension_of_regions (exact_bounds r)
  intro s ha hn region
  cases region with
  | largeBox h =>
    exact comparison_of_largeBox_region large
      (fun _ => comparison_of_unbounded_degree_ratio (by decide : 0 < 2)
        Configuration.square_comparison source_nonneg source_ge_one
        (sourceMultiplicity_farSourceLogInput r) large (far_shape_monotonicity r)) ha hn h
  | gain hb h => exact comparison_of_gain_region large bounded ha hn hb h
  | binary hm ht => exact (binary_actual_comparison_eventually_of_scale s ha hn hm ht).mono (fun _ h => h.le)
  | shift hm hR hH => exact shift_comparison_eventually ha hn hm hR hH
  | transition hm hk hR hH =>
    exact (transition_comparison (q:=s) ⟨ha,hn,hm,hk,hR,hH⟩).mono fun _ h => h.le

/-- In every fixed dimension the threshold is uniform in the inner degree
and in the shape. The conclusion includes the equivariant embedding. -/
theorem fixed_dimension (d : ℕ) :
    ∃ a₀ : ℕ, ∀ a b : ℕ, a₀ ≤ a → a ≤ b → Order d a b ∧ Embeds d a b := by
  by_cases hd : 3 ≤ d
  · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le' hd
    exact fixed_dimension_ge_three r
  refine ⟨1,fun a b ha hab => ?_⟩
  by_cases h : 1 ≤ d
  · exact comparison_dim_le_two h (by omega) a b
  have ho : Order d a b := by
    obtain rfl : d = 0 := by omega
    intro l
    have hz := l.property.2
    simp only [Finset.univ_eq_empty,Finset.sum_empty] at hz
    exact ((Nat.mul_pos ha (ha.trans hab)).ne hz).elim
  exact ⟨ho,ho.embeds⟩

/-- The square bound caps the inner degree of an exceptional pair. -/
theorem fixed_dimension_finite_exceptions (d : ℕ) :
    Set.Finite {p : ℕ × ℕ | 1 ≤ p.1 ∧ p.1 ≤ p.2 ∧ ¬Order d p.1 p.2} ∧
    Set.Finite {p : ℕ × ℕ | 1 ≤ p.1 ∧ p.1 ≤ p.2 ∧ ¬Embeds d p.1 p.2} := by
  obtain ⟨N,hN⟩ := fixed_dimension d
  refine ⟨?_,finite_exceptions ⟨N,fun a b ha hab => (hN a b ha hab).2⟩⟩
  apply ((Set.finite_Iic N).prod (Set.finite_Iic (N^2))).subset
  rintro ⟨a,b⟩ ⟨ha,hab,hno⟩
  have hn : a < N := lt_of_not_ge fun h => hno (hN a b h hab).1
  have hb : b < (a-1)^2 := lt_of_not_ge fun h => hno (square_order ha hab h d)
  have hs := Nat.pow_le_pow_left (by omega : a-1 ≤ N) 2
  exact ⟨hn.le,show b ≤ N^2 by omega⟩

end
end Foulkes.FixedScale
