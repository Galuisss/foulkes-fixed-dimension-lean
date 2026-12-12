import Foulkes.Finite.Weights

namespace Foulkes.TailStability

noncomputable section
open scoped BigOperators Classical
open Finset MvPolynomial Foulkes.Finite

variable {r d j : ℕ}

/-- A complete homogeneous monomial of outer degree `j` with specified tail weight. -/
abbrev TailAllocation (r d j : ℕ) (q : Fin r → ℕ) :=
  {m : ↥(Finset.piAntidiag (univ : Finset (InnerWeights (r + 1) d)) j) //
    ∀ i : Fin r, (∑ α, m.val α * α.val i.succ) = q i}

abbrev TailAlphabet (q : Fin r → ℕ) := ∀ i, Fin (q i + 1)

/-- A vector partition of a tail weight, with the zero part deleted. -/
abbrev TailParts (q : Fin r → ℕ) :=
  {m : TailAlphabet q → ℕ // m 0 = 0 ∧ ∀ i : Fin r, (∑ α, m α * (α i : ℕ)) = q i}

/-- A fixed total size and all tail coordinates determine the first coordinate. -/
theorem eq_of_tail_eq_of_sum_eq {v w : Fin (r + 1) → ℕ}
    (h : ∀ i : Fin r, v i.succ = w i.succ) (hs : ∑ i, v i = ∑ i, w i) : v = w := by
  funext i
  cases i using Fin.cases with
  | zero =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, sum_congr rfl (fun i _ => h i)] at hs
    exact Nat.add_right_cancel hs
  | succ i => exact h i

theorem innerTail_injective :
    Function.Injective (fun α : InnerWeights (r + 1) d => fun i : Fin r => α.val i.succ) := by
  intro α β h
  apply Subtype.ext
  exact eq_of_tail_eq_of_sum_eq (congrFun h)
    ((Finset.mem_piAntidiag.1 α.property).1.trans
      (Finset.mem_piAntidiag.1 β.property).1.symm)

/-- Include a tail monomial in homogeneous degree `d` by filling the first slot. -/
def tailEmbedding (q : Fin r → ℕ) (hd : ∑ i, q i ≤ d) :
    TailAlphabet q ↪ InnerWeights (r + 1) d where
  toFun α := ⟨Fin.cons (d - ∑ i, (α i : ℕ)) (fun i => (α i : ℕ)), by
    apply Finset.mem_piAntidiag.2
    refine ⟨?_, by simp⟩
    rw [Fin.sum_univ_succ, Fin.cons_zero]
    simp only [Fin.cons_succ]
    exact Nat.sub_add_cancel ((sum_le_sum (fun i _ => Nat.le_of_lt_succ (α i).is_lt)).trans hd)⟩
  inj' α β h := by
    funext i
    exact Fin.ext (congrArg (fun γ : InnerWeights (r + 1) d => γ.val i.succ) h)

@[simp] theorem tailEmbedding_succ {q : Fin r → ℕ} (hd : ∑ i, q i ≤ d)
    (α : TailAlphabet q) (i : Fin r) :
    (tailEmbedding q hd α).val i.succ = α i := rfl

theorem tailAllocation_total {q : Fin r → ℕ} (m : TailAllocation r d j q) :
    ∑ α, m.val.val α = j :=
  (Finset.mem_piAntidiag.1 m.val.property).1

theorem tailAllocation_zero_off_range {q : Fin r → ℕ} (hd : ∑ i, q i ≤ d)
    (m : TailAllocation r d j q) {β : InnerWeights (r + 1) d}
    (hb : β ∉ Set.range (tailEmbedding q hd)) :
    m.val.val β = 0 := by
  by_contra! hn
  have hle (i : Fin r) : β.val i.succ ≤ q i := by
    calc
      _ ≤ m.val.val β * β.val i.succ := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hn)
      _ ≤ ∑ α, m.val.val α * α.val i.succ :=
        single_le_sum (f := fun α => m.val.val α * α.val i.succ) (fun _ _ => Nat.zero_le _) (mem_univ β)
      _ = _ := m.property i
  apply hb
  refine ⟨fun i => ⟨β.val i.succ, Nat.lt_succ_of_le (hle i)⟩, innerTail_injective ?_⟩
  rfl

theorem sum_embedding_of_zero_off_range {A B : Type*} [Fintype A] [Fintype B]
    {R : Type*} [AddCommMonoid R] (e : A ↪ B) (F : B → R)
    (hF : ∀ b, b ∉ Set.range e → F b = 0) :
    ∑ a, F (e a) = ∑ b, F b := by
  classical
  rw [← Finset.sum_map]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro b _ hb
  apply hF
  rintro ⟨a, rfl⟩
  exact hb (mem_map.2 ⟨a, mem_univ _, rfl⟩)

theorem sum_embedding_allocation {q : Fin r → ℕ} (hd : ∑ i, q i ≤ d)
    (m : TailAllocation r d j q) :
    ∑ α : TailAlphabet q, m.val.val (tailEmbedding q hd α) = j := by
  rw [sum_embedding_of_zero_off_range (tailEmbedding q hd) m.val.val
    (fun _ => tailAllocation_zero_off_range hd m)]
  exact tailAllocation_total m

theorem sum_embedding_allocation_weight {q : Fin r → ℕ} (hd : ∑ i, q i ≤ d)
    (m : TailAllocation r d j q) (i : Fin r) :
    ∑ α : TailAlphabet q, m.val.val (tailEmbedding q hd α) * (α i : ℕ) = q i := by
  simp_rw [← tailEmbedding_succ hd]
  rw [sum_embedding_of_zero_off_range (tailEmbedding q hd)
    (fun β => m.val.val β * β.val i.succ)
    (fun β hβ => by rw [tailAllocation_zero_off_range hd m hβ, zero_mul])]
  exact m.property i

def allocationToParts {q : Fin r → ℕ} (hd : ∑ i, q i ≤ d)
    (m : TailAllocation r d j q) : TailParts q := by
  let f (α : TailAlphabet q) := if α = 0 then 0 else m.val.val (tailEmbedding q hd α)
  refine ⟨f, by simp [f], ?_⟩
  intro i
  have hf (α : TailAlphabet q) :
      f α * (α i : ℕ) = m.val.val (tailEmbedding q hd α) * (α i : ℕ) := by
    by_cases hz : α = 0
    · subst α; simp [f]
    · simp [f, hz]
  simp_rw [hf]
  exact sum_embedding_allocation_weight hd m i

theorem tailParts_count_le {q : Fin r → ℕ} (f : TailParts q) :
    ∑ α, f.val α ≤ ∑ i, q i := by
  have hf (α : TailAlphabet q) : f.val α ≤ ∑ i : Fin r, f.val α * (α i : ℕ) := by
    by_cases hα : α = 0
    · subst α; rw [f.property.1]; exact Nat.zero_le _
    · obtain ⟨i, hi⟩ : ∃ i, (α i : ℕ) ≠ 0 := by
        by_contra! hn
        exact hα (funext fun i => Fin.ext (hn i))
      have h : f.val α ≤ f.val α * (α i : ℕ) := by
        simpa [Nat.mul_one] using Nat.mul_le_mul_left (f.val α) (Nat.pos_of_ne_zero hi)
      exact h.trans (single_le_sum (f := fun i => f.val α * (α i : ℕ))
        (fun _ _ => Nat.zero_le _) (mem_univ i))
  calc
    _ ≤ ∑ α, ∑ i, f.val α * (α i : ℕ) := sum_le_sum (fun α _ => hf α)
    _ = _ := by rw [sum_comm]; exact sum_congr rfl (fun i _ => f.property.2 i)


private def paddedParts {q : Fin r → ℕ} (j : ℕ) (f : TailParts q) (α : TailAlphabet q) :
    ℕ :=
  f.val α + if α = 0 then j - ∑ β, f.val β else 0

def partsToAllocation {q : Fin r → ℕ} (hd : ∑ i, q i ≤ d)
    (hj : ∑ i, q i ≤ j) (f : TailParts q) : TailAllocation r d j q := by
  let E := tailEmbedding q hd
  let m := Function.extend E (paddedParts j f) 0
  have hmain (α : TailAlphabet q) : m (E α) = paddedParts j f α :=
    E.injective.extend_apply _ _ _
  have hoff (β : InnerWeights (r + 1) d) (hβ : β ∉ Set.range E) : m β = 0 :=
    Function.extend_apply' _ _ _ hβ
  have hsum : ∑ α, paddedParts j f α = j := by
    rw [show (∑ α, paddedParts j f α) = (∑ α, f.val α) + (j - ∑ α, f.val α) by
      simp [paddedParts, sum_add_distrib]]
    exact Nat.add_sub_of_le ((tailParts_count_le f).trans hj)
  refine ⟨⟨m, Finset.mem_piAntidiag.2 ⟨?_, by simp⟩⟩, ?_⟩
  · rw [← sum_embedding_of_zero_off_range E m hoff]
    simp_rw [hmain]
    exact hsum
  · intro i
    change (∑ β, m β * β.val i.succ) = q i
    rw [← sum_embedding_of_zero_off_range E (fun β => m β * β.val i.succ)
      (fun β hβ => by rw [hoff β hβ, zero_mul])]
    have hweight (α : TailAlphabet q) :
        m (E α) * (E α).val i.succ = f.val α * (α i : ℕ) := by
      rw [hmain]
      by_cases hz : α = 0
      · subst α; simp [E, paddedParts]
      · simp [E, paddedParts, hz]
    simp_rw [hweight]
    exact f.property.2 i

@[simp] private theorem partsToAllocation_onRange {q : Fin r → ℕ} (hd : ∑ i, q i ≤ d)
    (hj : ∑ i, q i ≤ j) (f : TailParts q) (α : TailAlphabet q) :
    (partsToAllocation hd hj f).val.val (tailEmbedding q hd α) = paddedParts j f α :=
  (tailEmbedding q hd).injective.extend_apply _ _ _

private theorem partsToAllocation_leftInverse {q : Fin r → ℕ} (hd : ∑ i, q i ≤ d)
    (hj : ∑ i, q i ≤ j) (m : TailAllocation r d j q) :
    partsToAllocation hd hj (allocationToParts hd m) = m := by
  apply Subtype.ext
  apply Subtype.ext
  funext β
  by_cases hr : β ∈ Set.range (tailEmbedding q hd)
  · obtain ⟨α, rfl⟩ := hr
    rw [partsToAllocation_onRange]
    by_cases hz : α = 0
    · subst α
      let f := allocationToParts hd m
      have hcount : (∑ α, f.val α) + m.val.val (tailEmbedding q hd 0) = j := by
        have hsplit (α : TailAlphabet q) :
            m.val.val (tailEmbedding q hd α) = f.val α +
              (if α = 0 then m.val.val (tailEmbedding q hd 0) else 0) := by
          by_cases hz : α = 0
          · subst α; simp [f, allocationToParts]
          · simp [f, allocationToParts, hz]
        calc
          _ = ∑ α, (f.val α + if α = 0 then m.val.val (tailEmbedding q hd 0) else 0) := by
            simp [sum_add_distrib]
          _ = ∑ α, m.val.val (tailEmbedding q hd α) := sum_congr rfl (fun α _ => (hsplit α).symm)
          _ = j := sum_embedding_allocation hd m
      change paddedParts j f 0 = _
      rw [paddedParts, f.property.1, zero_add, ite_eq_left rfl]
      omega
    · simp [paddedParts, allocationToParts, hz]
  · rw [tailAllocation_zero_off_range hd m hr]
    exact Function.extend_apply' _ _ _ hr

private theorem partsToAllocation_rightInverse {q : Fin r → ℕ} (hd : ∑ i, q i ≤ d)
    (hj : ∑ i, q i ≤ j) (f : TailParts q) :
    allocationToParts hd (partsToAllocation hd hj f) = f := by
  apply Subtype.ext
  funext α
  change (if α = 0 then 0 else (partsToAllocation hd hj f).val.val (tailEmbedding q hd α)) = _
  by_cases hz : α = 0
  · subst α; simp [f.property.1]
  · simp [hz, paddedParts]

/-- Small tail coefficients do not depend on either plethysm degree: the nonzero
tail parts are common, and the zero part supplies exactly the missing outer degree. -/
def tailAllocationEquivParts {q : Fin r → ℕ} (hd : ∑ i, q i ≤ d)
    (hj : ∑ i, q i ≤ j) : TailAllocation r d j q ≃ TailParts q where
  toFun := allocationToParts hd
  invFun := partsToAllocation hd hj
  left_inv := partsToAllocation_leftInverse hd hj
  right_inv := partsToAllocation_rightInverse hd hj


private theorem allocation_weight_sum (m : InnerWeights (r + 1) d → ℕ)
    (hm : ∑ α, m α = j) :
    (∑ i : Fin (r + 1), ∑ α, m α * α.val i) = d * j := by
  rw [sum_comm]
  simp_rw [← mul_sum]
  simp only [fun α : InnerWeights (r + 1) d => (Finset.mem_piAntidiag.1 α.property).1]
  rw [← sum_mul, hm, Nat.mul_comm]

/-- A homogeneous weight coefficient counts the allocations of its tail. The
first coordinate is already fixed by the total degree. -/
theorem plethysmWeight_coeff_tailAllocation (w : Fin (r + 1) → ℕ)
    (hsize : ∑ i, w i = d * j) :
    (plethysmWeight (r + 1) d j).coeff (stripExponent w) =
      (Fintype.card (TailAllocation r d j (fun i => w i.succ)) : ℤ) := by
  classical
  rw [plethysmWeight, completeWeight_eq_sum_piAntidiag]
  simp only [innerWeight, monomial_pow, one_pow, ← monomial_sum_one, coeff_sum, coeff_monomial]
  rw [← Finset.sum_coe_sort]
  let A := ↥(Finset.piAntidiag (univ : Finset (InnerWeights (r + 1) d)) j)
  have heq (m : A) :
      (∑ α, m.val α • stripExponent α.val) = stripExponent w ↔
        (∀ i : Fin r, (∑ α, m.val α * α.val i.succ) = w i.succ) := by
    have hw : (∑ α, m.val α • stripExponent α.val) =
        stripExponent (fun i => ∑ α, m.val α * α.val i) := by
      ext i
      simp [Finsupp.finsetSum_apply]
    rw [hw, stripExponent_inj]
    exact ⟨fun h i => congrFun h i.succ, fun h => eq_of_tail_eq_of_sum_eq h
      ((allocation_weight_sum m.val (Finset.mem_piAntidiag.1 m.property).1).trans hsize.symm)⟩
  simp only [heq]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact congrArg (fun n : ℕ => (n : ℤ))
    ((Fintype.card_of_subtype
      (p := fun m : A => ∀ i : Fin r, (∑ α, m.val α * α.val i.succ) = w i.succ)
      (univ.filter fun m : A => ∀ i : Fin r, (∑ α, m.val α * α.val i.succ) = w i.succ)
      (fun m => by simp only [mem_filter, mem_univ, true_and])).symm)

/-- Swapping the two symmetric powers preserves all weight coefficients whose
tail degree is bounded by both powers. -/
theorem plethysmWeight_smallTail_swap (w : Fin (r + 1) → ℕ)
    (hsize : ∑ i, w i = d * j)
    (hd : (∑ i : Fin r, w i.succ) ≤ d) (hj : (∑ i : Fin r, w i.succ) ≤ j) :
    (plethysmWeight (r + 1) d j).coeff (stripExponent w) =
      (plethysmWeight (r + 1) j d).coeff (stripExponent w) := by
  rw [plethysmWeight_coeff_tailAllocation w hsize,
    plethysmWeight_coeff_tailAllocation w (hsize.trans (Nat.mul_comm _ _))]
  exact congrArg (fun n : ℕ => (n : ℤ))
    (Fintype.card_congr ((tailAllocationEquivParts hd hj).trans
      (tailAllocationEquivParts hj hd).symm))

end
end Foulkes.TailStability
