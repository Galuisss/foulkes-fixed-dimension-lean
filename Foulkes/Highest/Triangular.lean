import Foulkes.FixedDimension
import Mathlib.Algebra.Order.Rearrangement

namespace OAI.Problem346.FiniteCharacter.Highest
open Representation
open scoped Classical
noncomputable section
variable {r : ℕ} {I : Type} [Fintype I]

def level (l : Fin r → ℕ) : ℕ := ∑ i, i.val * l i

theorem level_sort (l : Fin r → ℕ) :
    level (l ∘ Tuple.sort (α := ℕᵒᵈ) l) ≤ level l := by
  let τ := Tuple.sort (α := ℕᵒᵈ) l
  have h : Antitone (l ∘ τ) := Tuple.monotone_sort (α := ℕᵒᵈ) l
  have ha : Antivary (fun i : Fin r => i.val) (l ∘ τ) :=
    fun i j hij => le_of_not_gt (fun hji => hij.not_ge (h (le_of_lt hji)))
  simpa only [level,Function.comp_apply, Equiv.apply_symm_apply, τ] using
    ha.sum_mul_le_sum_mul_comp_perm (σ:=τ.symm)

theorem level_decreases (l : Fin r → ℕ) (σ : Equiv.Perm (Fin r)) (hs : σ ≠ 1)
    (hp : ∀ i, 0 ≤ jacobiTrudiContent l σ i) :
    level (fun i => (jacobiTrudiContent l σ i).toNat) < level l := by
  have he : ∃ i, σ i ≠ i := by
    by_contra! h
    exact hs (Equiv.ext h)
  obtain ⟨j,hj⟩ := he
  have ht : (∑ i, 2 * ((i.val:ℤ) * (σ i).val)) <
      ∑ i, ((i.val:ℤ)^2 + ((σ i).val:ℤ)^2) := by
    apply Finset.sum_lt_sum
    · intro i _
      nlinarith [sq_nonneg ((i.val:ℤ) - (σ i).val)]
    · have hn : (j.val:ℤ) ≠ (σ j).val := by exact_mod_cast (Fin.val_ne_of_ne hj.symm)
      exact ⟨j,Finset.mem_univ _,by nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hn)]⟩
  rw [← Finset.mul_sum,Finset.sum_add_distrib,
    Equiv.sum_comp σ (fun i => (i.val:ℤ)^2)] at ht
  apply Int.ofNat_lt.mp
  unfold level
  push_cast
  simp_rw [Int.toNat_of_nonneg (hp _),jacobiTrudiContent, mul_add,mul_sub, ← pow_two,
    Finset.sum_add_distrib,Finset.sum_sub_distrib]
  linarith

abbrev Y (I : Type) (l : Fin r → ℕ) := youngPermutationRep I (Fin r) l

theorem pairing_eq_of_lower_zero (χ : Equiv.Perm I → ℂ) (l : Fin r → ℕ)
    (h : ∀ m : Fin r → ℕ, ∑ i, m i = ∑ i, l i → level m < level l →
      characterPairing χ (Y I m).character = 0) :
    characterPairing χ (jacobiTrudiYoungCharacter I l) =
      characterPairing χ (Y I l).character := by
  unfold jacobiTrudiYoungCharacter
  rw [characterPairing_sum, Finset.sum_eq_single (1 : Equiv.Perm (Fin r))]
  · have eq : (fun i => (jacobiTrudiContent l 1 i).toNat) = l := by
      funext i; simp only [jacobiTrudiContent, Equiv.Perm.one_apply]; omega
    rw [eq]
    simp [jacobiTrudiContent, Y]
  · intro σ _ hs
    split_ifs with hp
    · rw [h _ (jacobiTrudiContent_sum_toNat l σ hp) (level_decreases l σ hs hp),mul_zero]
    · simp
  · simp

/-- A dominant Jacobi–Trudi character occurs once in its own permutation
module and vanishes on every permutation module of strictly lower level. -/
theorem triangular (I : Type) [Fintype I] (l : Fin r → ℕ) (hl : Antitone l)
    (hs : ∑ i, l i = Fintype.card I) :
    characterPairing (jacobiTrudiYoungCharacter I l) (Y I l).character = 1 ∧
    ∀ m : Fin r → ℕ, ∑ i, m i = Fintype.card I → level m < level l →
      characterPairing (jacobiTrudiYoungCharacter I l) (Y I m).character = 0 := by
  have lower (m : Fin r → ℕ) (hm : ∑ i, m i = Fintype.card I) (hlt : level m < level l) :
      characterPairing (jacobiTrudiYoungCharacter I l) (Y I m).character = 0 := by
    induction m using WellFounded.induction (measure (fun m : Fin r → ℕ => level m)).wf with
    | h m ih =>
      let τ := Tuple.sort (α:=ℕᵒᵈ) m
      have hsort : Antitone (m ∘ τ) := Tuple.monotone_sort (α:=ℕᵒᵈ) m
      have hsum : ∑ i, (m ∘ τ) i = Fintype.card I := (Equiv.sum_comp τ m).trans hm
      have hle : level (m ∘ τ) ≤ level m := level_sort m
      rw [← young_character_recolour m τ, ← pairing_eq_of_lower_zero,
        jacobiTrudiYoungCharacter_orthogonality I r l _ hl hsort hs hsum, ite_eq_right]
      · intro he; exact (ne_of_apply_ne level (hle.trans_lt hlt).ne' he).elim
      · intro n hn hn'
        exact ih n (hn'.trans_le hle) (hn.trans hsum) (hn'.trans (hle.trans_lt hlt))
  refine ⟨?_,lower⟩
  rw [← pairing_eq_of_lower_zero _ l (fun m hm => lower m (hm.trans hs))]
  exact jacobiTrudiYoungCharacter_norm_one I r l hl hs

end
end OAI.Problem346.FiniteCharacter.Highest
