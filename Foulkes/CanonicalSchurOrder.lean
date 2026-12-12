import Foulkes.PositionRecovery
import Foulkes.FixedComparison

namespace OAI.Problem346.FiniteCharacter
open Representation
noncomputable section

theorem block_injection_of_natural_injection (a b : ℕ)
    (L : SymPow a (SymPow b (Position.V (Fin a × Fin b))) →ₗ[ℂ]
      SymPow b (SymPow a (Position.V (Fin a × Fin b))))
    (hinj : Function.Injective L)
    (hnat : ∀ f : Position.V (Fin a × Fin b) →ₗ[ℂ] Position.V (Fin a × Fin b),
      (plethysmMap b a f).comp L = L.comp (plethysmMap a b f)) :
    ∃ p : IntertwiningMap (inducedTrivial (gridBlockGroup a b)).ρ (transposedBlockModule a b).ρ,
      Function.Injective p := by
  let U := Position.V (Fin a × Fin b)
  let E := plethysmInducedEvaluationEquiv a b U
  let F := transposedPlethysmEvaluationEquiv a b U
  let A := (inducedTrivial (gridBlockGroup a b)).ρ
  let B := (transposedBlockModule a b).ρ
  let M := F.symm.toLinearMap.comp (L.comp E.toLinearMap)
  apply Position.recover_embedding A B M (F.symm.injective.comp (hinj.comp E.injective))
  intro f x
  have hE : E (Position.act A f x) = plethysmMap a b f (E x) :=
    LinearMap.congr_fun (plethysmInducedEvaluationEquiv_natural a b U f) x
  have hF : F (Position.act B f (M x)) = plethysmMap b a f (F (M x)) :=
    LinearMap.congr_fun (transposedPlethysmEvaluationEquiv_natural a b U f) _
  have he (y : Position.Eval A) : F (M y) = L (E y) := F.apply_symm_apply _
  apply F.injective
  rw [hF,he,he,hE]
  exact (LinearMap.congr_fun (hnat f) _).symm

theorem schur_order_of_block_injection {a b : ℕ}
    (h : ∃ p : IntertwiningMap (inducedTrivial (gridBlockGroup a b)).ρ (transposedBlockModule a b).ρ,
      Function.Injective p) (r : ℕ) : Foulkes.FixedScale.Order r a b := by
  intro l
  obtain ⟨T,hT⟩ := jacobiTrudiYoungCharacter_is_irreducible (Fin a × Fin b) r l.val
    l.property.1 (by simpa using l.property.2)
  have hc := (embedding_iff_characterPairing_le _ _).mp h T
  rw [characterPairing_comm,characterPairing_comm T.rep.character,← hT,
    ← alternantCoefficient_eq_actual_characterPairing a b r l.val,
    ← alternantCoefficient_eq_transposed_actual_characterPairing a b r l.val,
    Complex.intCast_re,Complex.intCast_re] at hc
  exact Int.cast_le.mp hc

/-- A single rank-ab check suffices for coefficientwise Schur comparison
in every alphabet. -/
theorem schur_order_of_canonical_injection {a b : ℕ}
    (inj : Function.Injective (Foulkes.foulkesHowe (Position.V (Fin a × Fin b)) a b))
    (r : ℕ) : Foulkes.FixedScale.Order r a b := by
  apply schur_order_of_block_injection _ r
  apply block_injection_of_natural_injection a b _ inj
  exact fun f => (Foulkes.foulkesHowe_spec _ a b).natural (Foulkes.foulkesHowe_spec _ a b) f

end
end OAI.Problem346.FiniteCharacter

namespace Foulkes.FixedScale
open OAI.Problem346 OAI.Problem346.FiniteCharacter

theorem square_order {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hs : (a-1)^2 ≤ b)
    (r : ℕ) : Order r a b :=
  schur_order_of_canonical_injection
    ((foulkesHowe_injective_iff_surjective_dual _ a b).mpr
      ((productDetection_iff_surjective _ a b).mp
        (square_product_detection ha (ha.trans hab) hs))) r

theorem Configuration.square_comparison {r : ℕ} (x : Configuration r) (h : x.a^2 < x.b) :
    x.sourceMultiplicity ≤ x.targetMultiplicity := by
  have hs : (x.a-1)^2 ≤ x.b := by
    have hh := Nat.pow_le_pow_left (Nat.sub_le x.a 1) 2
    omega
  exact Int.cast_le.mpr (square_order (le_trans (by decide) x.a_ge_two) x.a_le_b hs _
    ⟨x.rows,x.sorted,x.size⟩)

end Foulkes.FixedScale
