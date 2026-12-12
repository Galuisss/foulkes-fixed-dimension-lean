import Foulkes.SlotShifts
import Foulkes.Upstream.ProductVanishing

namespace Foulkes

open OAI.Problem346 OAI.Problem346.PolynomialWeights OAI.Problem346.SecondTransfer
open scoped BigOperators
noncomputable section

variable {V I : Type*} [AddCommGroup V] [Module ℂ V] [Fintype I] {r b : ℕ}

/-- Each row i.succ has k i copies of the auxiliary vector followed by copies of vᵢ. -/
def formPolynomial (T : SymmetricMultilinearForm (r+1) b V) (e : I → V) (k : Fin r → ℕ) :=
  multilinearPolynomial (flattenedForm T) e (label k)

def movingSlots {r : ℕ} (xs : List (Fin r)) : List (Block r) := xs.map (fun i => some i.succ)

def rowCounts {r : ℕ} (xs : List (Fin r)) (n : ℕ) (i : Fin r) := if i ∈ xs then n else 0

private theorem one_shift (T : SymmetricMultilinearForm (r+1) b V) (e : I → V)
    (k : Fin r → ℕ) (hkb : ∀ i, k i ≤ b) (i : Fin r) (hi : k i < b) :
    blockShift (κ := I) ℂ (some i.succ) none (formPolynomial T e k) =
      (b - k i) • formPolynomial T e (Function.update k i (k i+1)) := by
  classical
  let j : Fin b := ⟨k i,hi⟩
  have h := flattened_derivative_eq_card_smul (r+1) b V I (Block r) T e (label k)
    (some i.succ) none i.succ j (by simp [j])
    (fun p hp => ((label_eq_source_iff k i p).mp hp).1)
    (blockShift ℂ (some i.succ) none) (blockShift_X ℂ (some i.succ) none)
  have hc : (Finset.univ.filter (fun p : Fin (r+1) × Fin b => label k p = some i.succ)).card =
      b - k i := by simpa only [Finset.card_filter] using source_occurrences k hkb i
  rw [hc, invariant_update_label_eq_progress
    (fun l => multilinearPolynomial (flattenedSymmetricForm T) e l) (polynomial_row_permute T e) k i hi j (by rfl)] at h
  exact h

private theorem shift_power (T : SymmetricMultilinearForm (r+1) b V) (e : I → V)
    (i : Fin r) (n : ℕ) (k : Fin r → ℕ) (hkb : ∀ j, k j ≤ b) (h : k i+n ≤ b) :
    ∃ c : ℕ, 0 < c ∧ ((blockShift (κ := I) ℂ (some i.succ) none).toLinearMap ^ n) (formPolynomial T e k) =
        c • formPolynomial T e (Function.update k i (k i+n)) := by
  induction n generalizing k with
  | zero => exact ⟨1, by decide, by simp⟩
  | succ n ih =>
    let k' := Function.update k i (k i+1)
    have hi : k i < b := by omega
    have hb' (j) : k' j ≤ b := by by_cases hj : j = i <;> simp_all [k']
    have h' : k' i+n ≤ b := by simp [k']; omega
    obtain ⟨c,hc,he⟩ := ih k' hb' h'
    refine ⟨(b-k i)*c, Nat.mul_pos (by omega) hc, ?_⟩
    rw [pow_succ, Module.End.mul_apply]
    change ((blockShift ℂ (some i.succ) none).toLinearMap ^ n)
      (blockShift ℂ (some i.succ) none (formPolynomial T e k)) = _
    rw [one_shift T e k hkb i hi, map_nsmul, he, smul_smul]
    simp [k', Nat.add_assoc, Nat.add_comm 1 n]

/-- A product of n shifts from each of the listed rows gives the indicated
label substitution times a positive integer. -/
theorem mixed_shift_polynomial (T : SymmetricMultilinearForm (r+1) b V) (e : I → V)
    (xs : List (Fin r)) (nd : xs.Nodup) (n : ℕ) (hn : n ≤ b) :
    ∃ c : ℕ, 0 < c ∧ (slotProduct (movingSlots xs) none ^ n) (formPolynomial T e (fun _ => 0)) =
      c • formPolynomial T e (rowCounts xs n) := by
  induction xs with
  | nil =>
    refine ⟨1, by decide, ?_⟩
    rw [show rowCounts ([] : List (Fin r)) n = fun _ => 0 by funext j; simp [rowCounts]]
    simp [movingSlots, slotProduct]
  | cons i xs ih =>
    obtain ⟨hi,hnd⟩ := List.nodup_cons.mp nd
    obtain ⟨z,hz,he⟩ := ih hnd
    have hb (j) : rowCounts xs n j ≤ b := by simp [rowCounts]; split <;> omega
    have hii : rowCounts xs n i = 0 := by simp [rowCounts,hi]
    obtain ⟨c,hc,hd⟩ := shift_power T e i n (rowCounts xs n) hb (by simpa [hii] using hn)
    refine ⟨z*c, Nat.mul_pos hz hc, ?_⟩
    change (slotProduct (some i.succ :: movingSlots xs) none ^ n) _ = _
    rw [slot_cons_pow _ _ (by simp) (by simp [movingSlots]), Module.End.mul_apply, he, map_nsmul, hd, smul_smul]
    congr 2
    funext j
    by_cases hj : j = i <;> simp [hj, rowCounts, hi, Function.update_of_ne]

theorem initial_degree (T : SymmetricMultilinearForm (r+1) b V) (e : I → V) (u : Block r) :
    IsBlockHomogeneous u (formPolynomial T e (fun _ => 0)) (if u = none then 0 else b) := by
  classical
  let : DecidableEq (Fin (r+1) × Fin b) := Classical.decEq _
  have hh := EncodingDegree.blockHomogeneous_expansion
    (fun v : Fin (r+1) × Fin b → I => flattenedForm T (fun p => e (v p)))
    (label (fun _ : Fin r => 0)) u
  suffices hc : (Finset.univ.filter (fun p : Fin (r+1) × Fin b => label (fun _ : Fin r => 0) p = u)).card =
      (if u = none then 0 else b) by
    rw [← hc]
    unfold IsBlockHomogeneous blockWeight formPolynomial multilinearPolynomial
    simpa only using hh
  cases u with
  | none => simp
  | some k =>
    simp only [reduceCtorEq, ite_false, label_zero, Option.some.injEq]
    rw [Finset.card_filter, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single k] <;> simp_all

end
end Foulkes
