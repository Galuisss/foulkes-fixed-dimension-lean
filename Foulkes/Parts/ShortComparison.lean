import Foulkes.Parts.PositiveSlices

namespace Foulkes.FixedScale.Parts

open scoped BigOperators Classical
open Finset MvPolynomial Foulkes.Finite

noncomputable section

variable {t r : ℕ}

private theorem shiftedTailPart_split (m : Fin t →₀ ℕ) :
    shiftedTailPart m = X 0 ^ (m.degree - 1) * rename Fin.succ (monomial m 1) := by
  rw [shiftedTailPart, rename_monomial]
  change monomial _ (1 : ℤ) = (monomial (Finsupp.single 0 1) 1) ^ (m.degree - 1) * monomial _ 1
  simp only [monomial_pow, monomial_mul_monomial, one_pow, Finsupp.smul_single, smul_eq_mul,
    mul_one]
  congr 2
  ext i
  cases i using Fin.cases with
  | zero =>
    rw [Finsupp.add_apply, Finsupp.mapDomain_of_notMem_range _ _ (by simp)]
    simp
  | succ i =>
    rw [Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective (Fin.succ_injective t)]
    simp

def shiftedTailAlphabet (t B : ℕ) (m : PartIndex t 2 B) : P (t + 1) := shiftedTailPart m.val

private theorem shiftedTailAlphabet_degree (t B : ℕ) (m : PartIndex t 2 B) :
    MinGrade (radialGrade t) 1 (shiftedTailAlphabet t B m) := by
  apply (MinGrade.monomial (radialGrade t) _ (1 : ℤ)).of_le
  have h := m.property.1
  change 1 ≤ m.val.degree - 1
  omega

theorem shiftedTail_completePrefix_agree (t N B : ℕ) :
    AgreeThrough (radialGrade t) N (completePrefix N (shiftedTailAlphabet t B))
      (shiftedTailProduct t N B) :=
  completePrefix_agree_geomProduct _ _ _ (shiftedTailAlphabet_degree t B)

theorem shiftedTail_series (t B : ℕ) :
    completeSeries (shiftedTailAlphabet t B) =
      ∏ i : Fin (B - 1), completeSeries (fun α : InnerWeights t (i.val + 2) =>
        X 0 ^ (i.val + 1) * rename Fin.succ (innerWeight t (i.val + 2) α)) := by
  unfold completeSeries
  let g (m : NonsingletonAlphabet t B) :=
    weightGeom (X 0 ^ (m.1.val + 1) * rename Fin.succ (innerWeight t (m.1.val + 2) m.2))
  rw [← Fintype.prod_sigma (f := g)]
  symm
  refine Fintype.prod_equiv (nonsingletonIndex (t := t) (B := B)) g _ (fun ⟨k, α⟩ => ?_)
  symm
  change weightGeom (shiftedTailPart (stripExponent α.val)) =
    weightGeom (X 0 ^ (k.val + 1) * rename Fin.succ (innerWeight t (k.val + 2) α))
  rw [shiftedTailPart_split, nonsingleton_degree (⟨k, α⟩ : NonsingletonAlphabet t B)]
  rfl

theorem shiftedTail_shell_positiveSlices (t d j k : ℕ) :
    PositiveSlices (MvPolynomial.finSuccEquiv ℤ t (completeWeight
      (fun α : InnerWeights t d => X 0 ^ k * rename Fin.succ (innerWeight t d α)) j)) := by
  have h := completeWeight_map (rename Fin.succ : P t →ₐ[ℤ] P (t + 1)).toRingHom (innerWeight t d) j
  change rename Fin.succ (plethysmWeight t d j) =
    completeWeight (fun α : InnerWeights t d => rename Fin.succ (innerWeight t d α)) j at h
  rw [completeWeight_scale, ← h, map_mul, ← pow_mul, map_pow, finSuccEquiv_X_zero]
  rw [finSuccEquiv_rename, mul_comm, Polynomial.C_mul_X_pow_eq_monomial]
  exact PositiveSlices.monomial _ (IsOrbitPolynomial.plethysm t d j).mem_orbitSums

theorem shiftedTail_weight_positiveSlices (t N B : ℕ) :
    PositiveSlices (MvPolynomial.finSuccEquiv ℤ t (completeWeight (shiftedTailAlphabet t B) N)) := by
  unfold completeWeight
  rw [shiftedTail_series, PowerSeries.coeff_prod]
  simp only [map_sum, map_prod]
  apply PositiveSlices.sum
  intro m _
  apply PositiveSlices.prod
  intro i _
  exact shiftedTail_shell_positiveSlices t (i.val + 2) (m i) (i.val + 1)

theorem coeff_finSucc_mul_tailAlternant (p : P (t + 1)) (u : Fin t →₀ ℕ) (D : ℕ) :
    (p * tailAlternant t).coeff (u.cons D) =
      (((MvPolynomial.finSuccEquiv ℤ t p).coeff D) * stripAlternant (weightStaircase t)).coeff u := by
  rw [← finSuccEquiv_coeff_coeff, map_mul, tailAlternant, finSuccEquiv_rename,
    Polynomial.coeff_mul_C]

/-- The short-tail target increment contains the common term. -/
theorem commonTerm_le_targetLayers_short (x : Configuration r) (j : ℕ) (hj : x.a ≤ j)
    (hm : j < x.second) (hshort : 3 * (x.second - (j + 1) + x.tail) < x.a) :
    commonTerm x j ≤ targetLayers x j := by
  rw [targetLayers_short_eq x j hj hm hshort, shiftTerm_regraded x j hm]
  let t := r + 1
  let n := j + 1
  let B := x.tailSize
  let D := B - n
  let ν : Fin t → ℕ := fun i => x.rows i.succ.succ
  let u := stripExponent (youngShifted ν)
  let s := shiftedReadExponent n (fun i => x.rows i.succ)
  let Q := radialRegrade t (E (t + 1) B)
  let W := ∑ k ∈ range n, completeWeight (shiftedTailAlphabet t B) (k + 1)
  have hs : s = u.cons D := by
    ext i
    cases i using Fin.cases <;> rfl
  have hq : AgreeThrough (radialGrade t) n Q Q := fun _ _ => rfl
  have hΔ : AgreeThrough (radialGrade t) n (tailAlternant t) (tailAlternant t) := fun _ _ => rfl
  obtain ⟨_, _, hd, _⟩ := smallTail_data x j hj hm hshort
  have he : radialGrade t s ≤ n := by
    change D ≤ n
    exact (Nat.le_add_right D x.tail).trans hd
  have hseries := ((hq.mul (shiftedTail_completePrefix_agree t n B)).mul hΔ) he
  rw [completePrefix, sum_range_succ', completeWeight_zero] at hseries
  change (Q * (W + 1) * tailAlternant t).coeff s =
    (Q * shiftedTailProduct t n B * tailAlternant t).coeff s at hseries
  rw [← hseries, mul_add, mul_one, add_mul, AddMonoidAlgebra.coeff_add]
  change ((Q * tailAlternant t).coeff s : ℝ) ≤
    (((Q * W * tailAlternant t).coeff s + (Q * tailAlternant t).coeff s : ℤ) : ℝ)
  rw [Int.cast_add]
  apply le_add_of_nonneg_left
  have hcoeff : 0 ≤ (Q * W * tailAlternant t).coeff s := by
    rw [hs, coeff_finSucc_mul_tailAlternant]
    have hw : PositiveSlices (MvPolynomial.finSuccEquiv ℤ t W) := by
      unfold W
      rw [map_sum]
      exact PositiveSlices.sum _ _ fun k _ => shiftedTail_weight_positiveSlices t (k + 1) B
    have hpos := (radialRegrade_E_positiveSlices t B).mul hw
    rw [← map_mul] at hpos
    exact schurPositive_of_mem_orbitSums (hpos D) ν
      (fun _ _ h => x.sorted (Fin.succ_le_succ_iff.mpr (Fin.succ_le_succ_iff.mpr h)))
  exact_mod_cast hcoeff

/-- The exact short-tail comparison of the two increments. -/
theorem sourceShells_le_targetLayers_short (x : Configuration r) (j : ℕ) (hj : x.a ≤ j)
    (hm : j < x.second) (hshort : 3 * (x.second - (j + 1) + x.tail) < x.a) :
    sourceShells x j ≤ targetLayers x j := by
  rw [sourceShells_short_eq x j hj hm hshort]
  exact commonTerm_le_targetLayers_short x j hj hm hshort

end
end Foulkes.FixedScale.Parts
