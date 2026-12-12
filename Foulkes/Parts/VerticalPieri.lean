import Foulkes.Parts.ElementaryPositive
import Foulkes.Parts.AlternatingExpansion

namespace Foulkes.FixedScale.Parts

open scoped BigOperators Classical
open Finset MvPolynomial Foulkes.Finite

noncomputable section

variable {t : ℕ}

/-- A vertical strip adds at most one box in each row. -/
structure Vertical (μ ρ : Fin t → ℕ) (k : ℕ) : Prop where
  sorted : Antitone ρ
  below : ∀ i, ρ i ≤ μ i
  step : ∀ i, μ i ≤ ρ i + 1
  size : (∑ i, ρ i) + k = ∑ i, μ i

private theorem indicatorShift_iff (μ ρ : Fin t → ℕ) (S : Finset (Fin t)) :
    (∀ i, youngShifted μ i = youngShifted ρ i + if i ∈ S then 1 else 0) ↔
      ∀ i, μ i = ρ i + if i ∈ S then 1 else 0 := by
  constructor <;> intro h i <;> have hi := h i <;> simp only [youngShifted] at hi ⊢ <;> omega

/-- Dual Pieri for the finite alternant convention. -/
theorem coeff_esymm_mul_shiftedAlternant (μ ρ : Fin t → ℕ) (k : ℕ)
    (hμ : Antitone μ) (hρ : Antitone ρ) :
    (esymm (Fin t) ℤ k * stripAlternant (youngShifted ρ)).coeff (stripExponent (youngShifted μ)) =
      if Vertical μ ρ k then 1 else 0 := by
  rw [coeff_esymm_mul_alternant_eq_indicatorSum k _ _ (youngShifted_strictAnti ρ hρ)
    (youngShifted_strictAnti μ hμ)]
  simp only [indicatorShift_iff]
  let S := univ.filter (fun i => μ i ≠ ρ i)
  have hcard (T : Finset (Fin t)) : (∑ i : Fin t, if i ∈ T then (1 : ℕ) else 0) = T.card := by
    rw [← sum_filter]
    simp
  have hshift (T : Finset (Fin t)) (h : ∀ i, μ i = ρ i + if i ∈ T then 1 else 0) :
      (∑ i, μ i) = (∑ i, ρ i) + T.card := by
    conv_lhs => rw [Finset.sum_congr rfl (fun i _ => h i)]
    rw [sum_add_distrib, hcard T]
  by_cases hv : Vertical μ ρ k
  · have hs : ∀ i, μ i = ρ i + if i ∈ S then 1 else 0 := by
      intro i
      have h₁ := hv.below i
      have h₂ := hv.step i
      by_cases he : μ i = ρ i
      · simp [S, he]
      · rw [ite_eq_left (mem_filter.2 ⟨mem_univ i,he⟩ : i ∈ S)]
        omega
    rw [ite_eq_left hv, sum_eq_single S]
    · exact ite_eq_left hs
    · intro T _ hT
      apply ite_eq_right
      intro h
      apply hT
      ext i
      have hi := h i
      by_cases he : i ∈ T <;> simp [S, he] at hi ⊢ <;> omega
    · intro hn
      have hsize := hv.size
      have ht := hshift S hs
      exact (hn (mem_powersetCard_univ.2 (by omega))).elim
  · rw [ite_eq_right hv]
    apply sum_eq_zero
    intro T hT
    apply ite_eq_right
    intro h
    apply hv
    refine ⟨hρ, fun i => ?_, fun i => ?_, ?_⟩
    · rw [h]; omega
    · rw [h]; split <;> omega
    · rw [hshift T h, mem_powersetCard_univ.1 hT]

/-- The dual Pieri rule acting on the finite Schur coefficients of a symmetric polynomial. -/
theorem coeff_esymm_mul_symmetric (p : P t) (hp : p.IsSymmetric)
    (μ : Fin t → ℕ) (hμ : Antitone μ) (k : ℕ) :
    let q := p * stripAlternant (weightStaircase t)
    (esymm (Fin t) ℤ k * q).coeff (stripExponent (youngShifted μ)) =
      ∑ e ∈ q.support.filter (fun e => StrictAnti (fun i => e i)),
        if Vertical μ (youngUnshifted (fun i => e i)) k then q.coeff e else 0 := by
  dsimp only
  let q := p * stripAlternant (weightStaircase t)
  let s := q.support.filter (fun e => StrictAnti (fun i => e i))
  let w := stripExponent (youngShifted μ)
  have hq : AlternatingCoefficients q := alternatingCoefficients_mul_alternant hp _
  change (esymm (Fin t) ℤ k * q).coeff w =
    ∑ e ∈ s, if Vertical μ (youngUnshifted (fun i => e i)) k then q.coeff e else 0
  conv_lhs => rw [hq.expansion]
  rw [mul_sum, coeff_sum]
  apply sum_congr rfl
  intro e he
  have h₁ := (mem_filter.1 he).2
  have h₂ := youngUnshifted_antitone _ h₁
  have h₃ := youngShifted_unshifted _ h₁
  rw [← mul_assoc, mul_comm (esymm _ _ _) (C _), mul_assoc, coeff_C_mul, ← h₃]
  rw [show w = stripExponent (youngShifted μ) from rfl, coeff_esymm_mul_shiftedAlternant μ _ k hμ h₂]
  simp only [h₃]
  split <;> simp

/-- An admissible vertical strip selects a nonnegative summand of dual Pieri. -/
theorem coeff_le_coeff_esymm_of_vertical (p : P t) (hp : p.IsSymmetric) (hpp : SchurPositive p)
    (μ ρ : Fin t → ℕ) (hμ : Antitone μ) (k : ℕ) (h : Vertical μ ρ k) :
    let q := p * stripAlternant (weightStaircase t)
    q.coeff (stripExponent (youngShifted ρ)) ≤
      (esymm (Fin t) ℤ k * q).coeff (stripExponent (youngShifted μ)) := by
  dsimp only
  rw [coeff_esymm_mul_symmetric p hp μ hμ k]
  let q := p * stripAlternant (weightStaircase t)
  let e := stripExponent (youngShifted ρ)
  let s := q.support.filter (fun e => StrictAnti (fun i => e i))
  let f (d : Fin t →₀ ℕ) := if Vertical μ (youngUnshifted (fun i => d i)) k then q.coeff d else 0
  change q.coeff e ≤ ∑ d ∈ s, f d
  have hf : ∀ d ∈ s, 0 ≤ f d := by
    intro d hd
    unfold f
    split
    · have hd' := (mem_filter.1 hd).2
      have hpos := hpp _ (youngUnshifted_antitone _ hd')
      rw [youngShifted_unshifted _ hd'] at hpos
      have H : stripExponent (fun i => d i) = d := by ext i; exact stripExponent_apply _ _
      exact H ▸ hpos
    · exact le_rfl
  by_cases he : e ∈ s
  · have hρ' : youngUnshifted (fun i => e i) = ρ := by
      funext i
      simp [e, youngUnshifted, youngShifted]
    have hfe : f e = q.coeff e := by
      change (if Vertical μ (youngUnshifted (fun i => e i)) k then q.coeff e else 0) = q.coeff e
      rw [hρ', ite_eq_left h]
    rw [← hfe]
    exact single_le_sum hf he
  · have hz : q.coeff e = 0 := by
      by_contra hh
      exact he (mem_filter.2 ⟨mem_support_iff.2 hh, by
        simpa only [e, stripExponent_apply] using youngShifted_strictAnti ρ h.sorted⟩)
    rw [hz]
    exact sum_nonneg hf

/-- All partitions obtained by removing a vertical strip of a specified size. -/
def verticalPredecessors (μ : Fin t → ℕ) (k : ℕ) : Finset (Fin t → ℕ) :=
  (Fintype.piFinset (fun i => range (μ i + 1))).filter (fun ρ => Vertical μ ρ k)

@[simp] theorem mem_verticalPredecessors (μ ρ : Fin t → ℕ) (k : ℕ) :
    ρ ∈ verticalPredecessors μ k ↔ Vertical μ ρ k := by
  constructor
  · exact fun h => (mem_filter.1 h).2
  · intro h
    exact mem_filter.2 ⟨Fintype.mem_piFinset.2 (fun i => mem_range.2 (Nat.lt_succ_of_le (h.below i))), h⟩

/-- Dual Pieri summed over all vertical predecessors, including zero coefficients. -/
theorem coeff_esymm_mul_symmetric_predecessors (p : P t) (hp : p.IsSymmetric)
    (μ : Fin t → ℕ) (hμ : Antitone μ) (k : ℕ) :
    let q := p * stripAlternant (weightStaircase t)
    (esymm (Fin t) ℤ k * q).coeff (stripExponent (youngShifted μ)) =
      ∑ ρ ∈ verticalPredecessors μ k, q.coeff (stripExponent (youngShifted ρ)) := by
  dsimp only
  rw [coeff_esymm_mul_symmetric p hp μ hμ k, ← sum_filter]
  let q := p * stripAlternant (weightStaircase t)
  let e (ρ : Fin t → ℕ) := stripExponent (youngShifted ρ)
  let ρ (d : Fin t →₀ ℕ) := youngUnshifted (fun i => d i)
  let S := (q.support.filter (fun d => StrictAnti (fun i => d i))).filter (fun d => Vertical μ (ρ d) k)
  let T := (verticalPredecessors μ k).filter (fun ν => e ν ∈ q.support)
  change (∑ d ∈ S, q.coeff d) = _
  have he (d : Fin t →₀ ℕ) (hd : StrictAnti (fun i => d i)) : e (ρ d) = d := by
    dsimp only [e, ρ]
    rw [youngShifted_unshifted _ hd]
    ext i
    exact stripExponent_apply _ _
  have hρ (ν : Fin t → ℕ) : ρ (e ν) = ν := by
    funext i
    simp [ρ, e, youngUnshifted, youngShifted]
  calc
    _ = ∑ ν ∈ T, q.coeff (e ν) := by
      refine sum_nbij' ρ e ?_ ?_ ?_ ?_ ?_
      · intro d hd
        obtain ⟨hd₁,hd₂⟩ := mem_filter.1 (mem_filter.1 hd).1
        exact mem_filter.2 ⟨(mem_verticalPredecessors _ _ _).2 (mem_filter.1 hd).2,
          (he d hd₂).symm ▸ hd₁⟩
      · intro ν hν
        obtain ⟨hν₁,hν₂⟩ := mem_filter.1 hν
        have hv := (mem_verticalPredecessors _ _ _).1 hν₁
        refine mem_filter.2 ⟨mem_filter.2 ⟨hν₂,?_⟩,?_⟩
        · simpa only [e, stripExponent_apply] using youngShifted_strictAnti ν hv.sorted
        · rwa [hρ]
      · intro d hd
        exact he d (mem_filter.1 (mem_filter.1 hd).1).2
      · intro ν _
        exact hρ ν
      · intro d hd
        rw [he d (mem_filter.1 (mem_filter.1 hd).1).2]
    _ = _ := by
      apply sum_subset (filter_subset _ _)
      intro ν hν hnot
      by_contra hnon
      exact hnot (mem_filter.2 ⟨hν,mem_support_iff.2 hnon⟩)

/-- Two elementary factors give two successive vertical-strip choices. -/
theorem coeff_esymm_esymm_mul_symmetric_predecessors (p : P t) (hp : p.IsSymmetric)
    (μ : Fin t → ℕ) (hμ : Antitone μ) (i j : ℕ) :
    ((esymm (Fin t) ℤ i * esymm (Fin t) ℤ j * p) * stripAlternant (weightStaircase t)).coeff
      (stripExponent (youngShifted μ)) =
      ∑ τ ∈ verticalPredecessors μ i, ∑ ρ ∈ verticalPredecessors τ j,
        (p * stripAlternant (weightStaircase t)).coeff (stripExponent (youngShifted ρ)) := by
  let E₁ := esymm (Fin t) ℤ i
  let E₂ := esymm (Fin t) ℤ j
  let Δ := stripAlternant (weightStaircase t)
  change ((E₁ * E₂ * p) * Δ).coeff _ = _
  rw [show (E₁ * E₂ * p) * Δ = E₁ * ((E₂ * p) * Δ) by ring,
    coeff_esymm_mul_symmetric_predecessors (E₂ * p) ((esymm_isSymmetric _ _ _).mul hp) μ hμ i]
  apply sum_congr rfl
  intro τ hτ
  rw [mul_assoc, coeff_esymm_mul_symmetric_predecessors p hp τ
    ((mem_verticalPredecessors _ _ _).1 hτ).sorted j]

end
end Foulkes.FixedScale.Parts
