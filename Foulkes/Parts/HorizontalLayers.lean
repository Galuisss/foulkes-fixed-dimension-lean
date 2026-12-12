import Foulkes.Parts.AlternatingExpansion
import Foulkes.Parts.PositiveSlices

namespace Foulkes.FixedScale.Parts

open scoped BigOperators Classical
open Finset MvPolynomial Foulkes.Finite

noncomputable section

variable {t r : ℕ}

theorem coeff_hAdams_mul_symmetric (p : P (t + 1)) (hp : p.IsSymmetric)
    (μ : Fin (t + 1) → ℕ) (hμ : Antitone μ) (k : ℕ) :
    let q := p * stripAlternant (weightStaircase (t + 1))
    (hAdams (t + 1) 1 k * q).coeff (stripExponent (youngShifted μ)) =
      ∑ e ∈ q.support.filter (fun e => StrictAnti (fun i => e i)),
        if Horizontal μ (youngUnshifted (fun i => e i)) k then q.coeff e else 0 := by
  dsimp only
  let q := p * stripAlternant (weightStaircase (t + 1))
  let s := q.support.filter (fun e => StrictAnti (fun i => e i))
  let w := stripExponent (youngShifted μ)
  have hq : AlternatingCoefficients q := alternatingCoefficients_mul_alternant hp _
  change (hAdams (t + 1) 1 k * q).coeff w =
    ∑ e ∈ s, if Horizontal μ (youngUnshifted (fun i => e i)) k then q.coeff e else 0
  conv_lhs => rw [hq.expansion]
  rw [mul_sum, coeff_sum]
  apply sum_congr rfl
  intro e he
  have h₁ := (mem_filter.1 he).2
  have h₂ := youngUnshifted_antitone _ h₁
  have h₃ := youngShifted_unshifted _ h₁
  rw [← mul_assoc, mul_comm (hAdams _ _ _) (C _), mul_assoc, coeff_C_mul, ← h₃]
  rw [show w = stripExponent (youngShifted μ) from rfl, coeff_hAdams_mul_shiftedAlternant μ _ k hμ h₂]
  simp only [h₃]
  split <;> simp

/-- All partitions obtained by removing a horizontal strip of the indicated size. -/
def horizontalPredecessors (μ : Fin (t + 1) → ℕ) (k : ℕ) : Finset (Fin (t + 1) → ℕ) :=
  (Fintype.piFinset (fun i => range (μ i + 1))).filter (fun ρ => Horizontal μ ρ k)

@[simp] theorem mem_horizontalPredecessors (μ ρ : Fin (t + 1) → ℕ) (k : ℕ) :
    ρ ∈ horizontalPredecessors μ k ↔ Horizontal μ ρ k :=
  ⟨fun h => (mem_filter.1 h).2,
    fun h => mem_filter.2 ⟨Fintype.mem_piFinset.2 (fun i => mem_range.2 (Nat.lt_succ_of_le (h.below i))),h⟩⟩

theorem coeff_hAdams_mul_symmetric_predecessors (p : P (t + 1)) (hp : p.IsSymmetric)
    (μ : Fin (t + 1) → ℕ) (hμ : Antitone μ) (k : ℕ) :
    let q := p * stripAlternant (weightStaircase (t + 1))
    (hAdams (t + 1) 1 k * q).coeff (stripExponent (youngShifted μ)) =
      ∑ ρ ∈ horizontalPredecessors μ k, q.coeff (stripExponent (youngShifted ρ)) := by
  dsimp only
  rw [coeff_hAdams_mul_symmetric p hp μ hμ k,← sum_filter]
  let Q := p * stripAlternant (weightStaircase (t + 1))
  let e (ρ : Fin (t + 1) → ℕ) := stripExponent (youngShifted ρ)
  let ρ (d : Fin (t + 1) →₀ ℕ) := youngUnshifted (fun i => d i)
  let S := (Q.support.filter (fun d => StrictAnti (fun i => d i))).filter (fun d => Horizontal μ (ρ d) k)
  let T := (horizontalPredecessors μ k).filter (fun ν => e ν ∈ Q.support)
  change (∑ d ∈ S, Q.coeff d) = _
  have he (d : Fin (t + 1) →₀ ℕ) (hd : StrictAnti (fun i => d i)) : e (ρ d) = d := by
    dsimp only [e,ρ]
    rw [youngShifted_unshifted _ hd]
    exact Finsupp.ext (stripExponent_apply _)
  have hρ (ν : Fin (t + 1) → ℕ) : ρ (e ν) = ν := by
    funext i
    simp [ρ,e,youngUnshifted,youngShifted]
  calc
    _ = ∑ ν ∈ T, Q.coeff (e ν) := by
      refine sum_nbij' ρ e ?_ ?_ ?_ ?_ ?_
      · intro d hd
        obtain ⟨hd₁,hd₂⟩ := mem_filter.1 (mem_filter.1 hd).1
        exact mem_filter.2 ⟨(mem_horizontalPredecessors _ _ _).2 (mem_filter.1 hd).2,
          (he d hd₂).symm ▸ hd₁⟩
      · intro ν hν
        obtain ⟨hν₁,hν₂⟩ := mem_filter.1 hν
        have hh := (mem_horizontalPredecessors _ _ _).1 hν₁
        refine mem_filter.2 ⟨mem_filter.2 ⟨hν₂,?_⟩,?_⟩
        · simpa only [e,stripExponent_apply] using youngShifted_strictAnti ν hh.sorted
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

theorem plethysmWeight_one_inner (t k : ℕ) : plethysmWeight t 1 k = hAdams t 1 k := by
  let f (i : Fin t) : InnerWeights t 1 := ⟨fun j => if j = i then 1 else 0, by simp⟩
  have hf (i : Fin t) : stripExponent (f i).val = Finsupp.single i 1 := by
    ext j
    simp [f, Finsupp.single_apply, eq_comm]
  let e : Fin t ≃ InnerWeights t 1 := Equiv.ofBijective f (by
    constructor
    · intro i j h
      have he := congrArg (fun α : InnerWeights t 1 => stripExponent α.val) h
      rw [hf, hf] at he
      by_contra hne
      have hzero := congrArg (fun m : Fin t →₀ ℕ => m i) he
      simp [hne] at hzero
    · intro α
      let m := stripExponent α.val
      have hm : m.degree = 1 := by
        simpa only [m, Finsupp.degree_eq_sum, stripExponent_apply] using (mem_piAntidiag.1 α.property).1
      have hc : m.toMultiset.card = 1 := (Finsupp.card_toMultiset m).trans hm
      obtain ⟨i, hi⟩ := Multiset.card_eq_one.mp hc
      refine ⟨i, Subtype.ext (stripExponent_inj.1 ((hf i).trans ?_))⟩
      exact ((Finsupp.toMultiset_eq_iff.mp hi).trans (Multiset.toFinsupp_singleton i)).symm)
  unfold plethysmWeight
  rw [← completeWeight_equiv e, hAdams_eq_completeWeight]
  congr 1
  funext i
  rw [innerWeight, pow_one]
  change monomial (stripExponent (f i).val) 1 = monomial (Finsupp.single i 1) 1
  rw [hf]

theorem nonSingletons_coeff_isSymmetric (t a v : ℕ) :
    (PowerSeries.coeff v (nonSingletons t a)).IsSymmetric := by
  intro σ
  simp only [nonSingletons, coeff_shellProduct t v (fun i => i + 2), map_sum, map_prod,
    fun i k => plethysmWeight_isSymmetric t (i + 2) k σ]

theorem spatialEuler_isSymmetric (t : ℕ) :
    (∏ i : Fin t, (1 - X i : P t)).IsSymmetric := by
  intro σ
  simp only [map_prod, map_sub, map_one, rename_X]
  exact Equiv.prod_comp σ (fun i => (1 - X i : P t))

def layerAlternant (x : Configuration r) (v : ℕ) : P (r + 2) :=
  (∏ i : Fin (r + 2), (1 - X i)) *
    PowerSeries.coeff v (nonSingletons (r + 2) x.a) * stripAlternant (weightStaircase (r + 2))

def layerExponents (x : Configuration r) (v : ℕ) : Finset (Fin (r + 2) →₀ ℕ) :=
  (layerAlternant x v).support.filter (fun e => StrictAnti (fun i => e i))

/-- Exact horizontal-strip expansion of the target increment, keeping every signed layer. -/
theorem targetLayers_eq_horizontal_sum (x : Configuration r) (j : ℕ) :
    targetLayers x j = ∑ v ∈ range (j + 2), ∑ e ∈ layerExponents x v,
      if Horizontal (fun i => x.rows i.succ) (youngUnshifted (fun i => e i)) (j + 1 - v)
      then layer x v (youngUnshifted (fun i => e i)) else 0 := by
  unfold targetLayers read
  simp only [mul_sum, sum_mul, coeff_sum, Int.cast_sum]
  apply sum_congr rfl
  intro v _
  let μ : Fin (r + 2) → ℕ := fun i => x.rows i.succ
  let k := j + 1 - v
  let p : P (r + 2) := (∏ i : Fin (r + 2), (1 - X i)) *
    PowerSeries.coeff v (nonSingletons (r + 2) x.a)
  let Δ := stripAlternant (weightStaircase (r + 2))
  have hp : IsSymmetric p := (spatialEuler_isSymmetric _).mul (nonSingletons_coeff_isSymmetric _ _ _)
  have hμ : Antitone μ := fun _ _ h => x.sorted (Fin.succ_le_succ_iff.mpr h)
  rw [plethysmWeight_one_inner, ← mul_assoc]
  change ((p * hAdams (r + 2) 1 k * Δ).coeff (stripExponent (youngShifted μ)) : ℝ) = _
  rw [mul_comm p, mul_assoc, coeff_hAdams_mul_symmetric p hp μ hμ k, Int.cast_sum]
  apply sum_congr rfl
  intro e he
  by_cases h : Horizontal μ (youngUnshifted (fun i => e i)) k
  · rw [ite_eq_left h, ite_eq_left h]
    unfold layer
    apply congrArg (fun n : ℤ => (n : ℝ))
    have hstrict := (mem_filter.1 (show e ∈ layerExponents x v from he)).2
    have he' : stripExponent (youngShifted (youngUnshifted (fun i => e i))) = e := by
      rw [youngShifted_unshifted _ hstrict]
      ext i
      simp
    exact congrArg ((p * Δ).coeff) he'.symm
  · rw [ite_eq_right h, Int.cast_zero]
    symm
    exact ite_eq_right h

end
end Foulkes.FixedScale.Parts
