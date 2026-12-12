import Foulkes.SchurPadding
import Foulkes.Highest.Outer
import Foulkes.FixedScale.Comparison
import Foulkes.FixedScale.UniformGain
import Foulkes.DiagonalKernel
import Foulkes.FoulkesHowe

namespace Foulkes.FixedScale
open Filter OAI.Problem346 OAI.Problem346.FiniteCharacter Foulkes.Finite
noncomputable section

def Order (r a b : ℕ) : Prop :=
  ∀ l : DominantContent r (a*b), schurMultiplicity a b l.val ≤ schurMultiplicity b a l.val

def Embeds (r a b : ℕ) : Prop :=
  ∃ L : SymPow a (SymPow b (Fin r → ℂ)) →ₗ[ℂ] SymPow b (SymPow a (Fin r → ℂ)),
    IsGLEquivariantEmbedding a b (Fin r → ℂ) L

theorem Order.embeds {r a b : ℕ} (h : Order r a b) : Embeds r a b :=
  glEmbedding_of_fixed_dimension_order a b r h

theorem comparison_dim_le_two {r : ℕ} (hr : 1 ≤ r) (hr' : r ≤ 2) (a b : ℕ) :
    Order r a b ∧ Embeds r a b := by
  have h : Order r a b := fun l => (schur_two_rows l.val hr (by intro i hi; omega)).le
  exact ⟨h,h.embeds⟩

namespace Configuration
variable {r : ℕ}

def sourceMultiplicity (x : Configuration r) : ℝ :=
  schurMultiplicity x.a x.b x.rows
def targetMultiplicity (x : Configuration r) : ℝ :=
  schurMultiplicity x.b x.a x.rows
def gap (x : Configuration r) : ℝ := (x.b:ℝ) - x.a
def volumeRatio (x : Configuration r) : ℝ := x.box / x.a

theorem source_nonneg (x : Configuration r) : 0 ≤ x.sourceMultiplicity :=
  Int.cast_nonneg (alternantCoefficient_nonneg_dominant _ _ _ _ x.sorted x.size)

theorem target_nonneg (x : Configuration r) : 0 ≤ x.targetMultiplicity :=
  Int.cast_nonneg (alternantCoefficient_nonneg_dominant _ _ _ _ x.sorted
    (x.size.trans (Nat.mul_comm _ _)))

theorem gap_ge_one (x : Configuration r) (h : x.a < x.b) : 1 ≤ x.gap := by
  rw [gap,le_sub_iff_add_le]
  exact_mod_cast (show 1+x.a ≤ x.b by omega)

theorem of_two_rows (x : Configuration r) (hk : x.k = 0) :
    x.sourceMultiplicity = x.targetMultiplicity := by
  have h₀ : x.rows (Fin.succ (Fin.succ (0 : Fin (r+1)))) = 0 := by exact_mod_cast hk
  unfold sourceMultiplicity targetMultiplicity
  rw [schur_two_rows x.rows (by omega) (by
    intro i hi
    exact Nat.eq_zero_of_le_zero ((x.sorted (show
      Fin.succ (Fin.succ (0 : Fin (r+1))) ≤ i from hi)).trans_eq h₀))]

/-- The diagonal, inner stability, and first-row multiplication settle m ≤ a. -/
theorem stable (x : Configuration r) (hr : r+3 ≤ x.a) (hm : x.m ≤ x.a) :
    x.sourceMultiplicity ≤ x.targetMultiplicity := by
  apply Int.cast_le.mpr
  apply Highest.compare_from_inner x.rows x.sorted x.size _ x.a_le_b hr
  · exact fun _ _ _ => le_rfl
  · intro i
    exact (x.sorted (Fin.succ_le_succ_iff.mpr (Fin.zero_le i))).trans
      (show x.rows (Fin.succ (0 : Fin (r+2))) ≤ x.a by exact_mod_cast hm)

/-- Exact comparisons involving letters outside a binary alphabet. -/
structure ExactBounds (r : ℕ) : Prop where
  marked : ∀ x : Configuration r, r+3 ≤ x.a → x.a < x.b → 0 < x.k → x.a < x.m →
    (x.k = 1 ∨ x.a+x.tail ≤ x.b) → x.sourceMultiplicity ≤ x.targetMultiplicity

theorem exact_comparison (bounds : ExactBounds r) (x : Configuration r)
    (hr : r+3 ≤ x.a) (h : ¬ x.Normal) : x.sourceMultiplicity ≤ x.targetMultiplicity := by
  rcases x.a_le_b.eq_or_lt with he|he
  · simp [sourceMultiplicity,targetMultiplicity,he]
  by_cases hk : x.k = 0
  · exact (x.of_two_rows hk).le
  have hpos : 0 < x.k := lt_of_le_of_ne (by positivity) (Ne.symm hk)
  rcases le_or_gt x.m (x.a:ℝ) with hm|hm
  · exact stable x hr hm
  apply bounds.marked x hr he hpos hm
  by_cases h₂ : 2 ≤ x.k
  · right
    have hn : ¬ x.b-x.a ≤ x.tail := fun hh => h ⟨hm,h₂,he,hh⟩
    omega
  · left
    let i := Fin.succ (Fin.succ (0 : Fin (r+1)))
    have hlow : 0 < x.rows i := by exact_mod_cast hpos
    have hhi : x.rows i < 2 := by exact_mod_cast (lt_of_not_ge h₂)
    exact_mod_cast (show x.rows i = 1 by omega)

end Configuration

/-- From the five sequential regions of the proof to a single arity
threshold, with the original Schur coefficients and actual GL actions. -/
theorem fixed_dimension_of_regions {r : ℕ} (bounds : Configuration.ExactBounds r)
    (regions : ∀ s : CaseSequence r, Tendsto (fun n => (s n).a) atTop atTop →
      (∀ n, (s n).Normal) → Region s →
      ∀ᶠ n in atTop, (s n).sourceMultiplicity ≤ (s n).targetMultiplicity) :
    ∃ a₀ : ℕ, ∀ a b : ℕ, a₀ ≤ a → a ≤ b → Order (r+3) a b ∧ Embeds (r+3) a b := by
  obtain ⟨N,h⟩ := exists_uniform_threshold (Configuration.exact_comparison bounds) regions
  refine ⟨max 2 N,fun a b ha hab => ?_⟩
  have horder : Order (r+3) a b := by
    intro l
    let x : Configuration r := ⟨a,b,l.val,by omega,hab,l.property.1,l.property.2⟩
    exact Int.cast_le (R:=ℝ) |>.mp (h x (by change N ≤ a; omega))
  exact ⟨horder,horder.embeds⟩

theorem finite_exceptions {r : ℕ}
    (threshold : ∃ N : ℕ, ∀ a b : ℕ, N ≤ a → a ≤ b → Embeds r a b) :
    Set.Finite {p : ℕ × ℕ | 1 ≤ p.1 ∧ p.1 ≤ p.2 ∧ ¬Embeds r p.1 p.2} := by
  obtain ⟨N,hN⟩ := threshold
  apply ((Set.finite_Iic N).prod (Set.finite_Iic (N^2))).subset
  rintro ⟨a,b⟩ ⟨ha,hab,hno⟩
  have h : a < N := lt_of_not_ge fun h => hno (hN a b h hab)
  refine ⟨h.le,?_⟩
  change b ≤ N^2
  by_contra! hb
  have hsq : (a-1)^2 ≤ b := by
    have hh := Nat.pow_le_pow_left (by omega : a-1 ≤ N) 2
    omega
  apply hno
  refine ⟨foulkesHowe _ a b, isGLEquivariantEmbedding_of_commutes _ ?_
    (foulkesHowe_spec _ a b).commutes⟩
  exact (foulkesHowe_injective_iff_surjective_dual _ _ _).mpr
    ((productDetection_iff_surjective _ a b).mp
      (square_product_detection ha (ha.trans hab) hsq))

end
end Foulkes.FixedScale
