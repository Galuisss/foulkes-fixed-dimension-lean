import Foulkes.Transition.CountColorBox
import Foulkes.Transition.MixedSpatialLoad
import Foulkes.FixedScale.Spatial.Energy
import Foulkes.FixedScale.Spatial.Symmetry

namespace Foulkes.FixedScale.Transition.EmptyOrder

open Finset Real Spatial
open scoped Classical

noncomputable section

variable {r d : ℕ}

theorem positiveSpatialLoad_eq_atom_load (d : ℕ) (w : Fin (r+2) → ℝ) (ξ : ℝ) (i : Fin (r+2)) :
    positiveSpatialLoad d w ξ i = load (Box.positiveAtoms r d) ξ w i := by
  unfold positiveSpatialLoad load
  symm
  rw [← sum_attach]
  apply Fintype.sum_equiv (positiveAlphabetEquivBox r d)
  intro α
  simp only [positiveSpatialLog_apply,logAt]
  rfl

theorem mem_positiveAtoms_iff {α : Atom (r+2) d} :
    α ∈ Box.positiveAtoms r d ↔ ∃ k : Fin (r+2), k ≠ 0 ∧ 0 < part α k := by
  constructor
  · intro h
    obtain ⟨i,hi⟩ := (mem_filter.mp h).2
    exact ⟨i.succ,Fin.succ_ne_zero _,hi⟩
  · rintro ⟨k,hk,hi⟩
    cases k using Fin.cases with
    | zero => exact (hk rfl).elim
    | succ k => exact mem_filter.mpr ⟨mem_univ _,⟨k,hi⟩⟩

theorem positiveAtoms_nonemptyParts : NonemptyParts (Box.positiveAtoms r d) := by
  intro α hα
  obtain ⟨k,_,hk⟩ := mem_positiveAtoms_iff.mp hα
  exact hk.trans_le (single_le_sum (f:=part α) (fun _ _ => Nat.zero_le _) (mem_univ _))

private theorem mem_relabel {σ : Equiv.Perm (Fin (r+2))} (hσ : σ 0 = 0)
    (α : Atom (r+2) d) :
    relabel d σ α ∈ Box.positiveAtoms r d ↔ α ∈ Box.positiveAtoms r d := by
  simp only [mem_positiveAtoms_iff,part_relabel,Function.comp_apply]
  constructor
  · rintro ⟨k,hk,hp⟩
    exact ⟨σ k,fun h => hk (σ.injective (h.trans hσ.symm)),hp⟩
  · rintro ⟨k,hk,hp⟩
    refine ⟨σ.symm k,fun h => hk ?_,by simpa only [Equiv.apply_symm_apply] using hp⟩
    have h' := congrArg σ h
    rwa [Equiv.apply_symm_apply,hσ] at h'

theorem positiveSpatialLoad_relabel (d : ℕ) (w : Fin (r+2) → ℝ) (ξ : ℝ)
    (σ : Equiv.Perm (Fin (r+2))) (hσ : σ 0 = 0) (i : Fin (r+2)) :
    positiveSpatialLoad d (w ∘ σ) ξ i = positiveSpatialLoad d w ξ (σ i) := by
  simp only [positiveSpatialLoad_eq_atom_load,load,Box.positiveAtoms,sum_filter]
  symm
  apply Fintype.sum_equiv (relabel d σ)
  intro α
  have hm : (∃ k : Fin (r+1), 0 < (relabel d σ α).val k.succ.succ) ↔
      (∃ k : Fin (r+1), 0 < α.val k.succ.succ) := by
    simpa only [Box.positiveAtoms,mem_filter,mem_univ,true_and] using mem_relabel hσ α
  simp only [log_relabel,part_relabel,hm,Function.comp_apply]

private theorem color_load_sign (d : ℕ) {w : Fin (r+2) → ℝ} (hw : ∀ i, w i < 0)
    {ξ : ℝ} (hξ : ξ ≤ 0) {i j : Fin (r+2)} (hi : i ≠ 0) (hj : j ≠ 0) (hij : i ≠ j) :
    0 ≤ (w i-w j)*(positiveSpatialLoad d w ξ i-positiveSpatialLoad d w ξ j) := by
  let σ := Equiv.swap i j
  let S := Box.positiveAtoms r d
  let P := fun k => positiveSpatialLoad d w ξ k
  have hσ : σ 0 = 0 := Equiv.swap_apply_of_ne_of_ne (Ne.symm hi) (Ne.symm hj)
  have h := energy_nonneg (S:=S) (v:=w) (z:=w ∘ σ) positiveAtoms_nonemptyParts hξ hw hξ
    (fun k => hw (σ k))
  rw [energy_eq,sub_self,zero_mul,zero_add] at h
  dsimp only [S] at h
  simp only [← positiveSpatialLoad_eq_atom_load,positiveSpatialLoad_relabel d w ξ σ hσ,
    Function.comp_apply] at h
  change 0 ≤ ∑ k, (w k-w (σ k))*(P k-P (σ k)) at h
  have he (k : Fin (r+2)) :
      (w k-w (σ k))*(P k-P (σ k)) =
        (if k=i then (w i-w j)*(P i-P j) else 0) +
        (if k=j then (w i-w j)*(P i-P j) else 0) := by
    by_cases hp : k=i
    · subst k
      simp [σ,hij]
    by_cases hq : k=j
    · subst k
      simp only [ite_true,ite_eq_right (Ne.symm hij),zero_add,σ,Equiv.swap_apply_right]
      ring
    simp [Equiv.swap_apply_of_ne_of_ne hp hq,σ,hp,hq]
  simp_rw [he,sum_add_distrib,sum_ite_eq',mem_univ,ite_true] at h
  linarith only [h]

private theorem swap_eq_of_eq {w : Fin (r+2) → ℝ} {i j : Fin (r+2)} (h : w i = w j) :
    w ∘ Equiv.swap i j = w := by
  funext k
  by_cases hi : k=i
  · subst k
    simp [h]
  by_cases hj : k=j
  · subst k
    simp [h]
  simp [Equiv.swap_apply_of_ne_of_ne hi hj]

/-- The zero-color pressure does not enter the ordering of two colored
coordinates. Both positive-color alphabets are invariant under their exchange. -/
theorem mixedSpatialLoad_color_strict {x : Configuration r} {w : Fin (r+2) → ℝ}
    (hw : ∀ i, w i < 0) {t s ξ : ℝ} (ht : t ∈ Set.Icc 0 1) (hξ : ξ ≤ 0)
    {i j : Fin (r+2)} (hi : i ≠ 0) (hj : j ≠ 0)
    (hload : mixedSpatialLoad x t s ξ w j < mixedSpatialLoad x t s ξ w i) :
    w j < w i := by
  have hij : i ≠ j := by
    intro h
    subst j
    exact (lt_irrefl _ hload)
  have hA := color_load_sign x.a hw hξ hi hj hij
  have hB := color_load_sign x.b hw hξ hi hj hij
  have h := add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) hA) (mul_nonneg ht.1 hB)
  have hD : 0 ≤ (w i-w j)*(mixedSpatialLoad x t s ξ w i-mixedSpatialLoad x t s ξ w j) := by
    simp only [mixedSpatialLoad,ite_eq_right hi,ite_eq_right hj,zero_add]
    linarith only [h]
  have hweak : w j ≤ w i := by
    by_contra! h'
    exact hD.not_gt (mul_neg_of_neg_of_pos (sub_neg.mpr h') (sub_pos.mpr hload))
  refine lt_of_le_of_ne hweak (fun he => ?_)
  have hσ : Equiv.swap i j 0 = 0 := Equiv.swap_apply_of_ne_of_ne (Ne.symm hi) (Ne.symm hj)
  have hA := positiveSpatialLoad_relabel x.a w ξ (Equiv.swap i j) hσ i
  have hB := positiveSpatialLoad_relabel x.b w ξ (Equiv.swap i j) hσ i
  rw [swap_eq_of_eq he.symm,Equiv.swap_apply_left] at hA hB
  simp only [mixedSpatialLoad,ite_eq_right hi,ite_eq_right hj,zero_add,hA,hB,lt_self_iff_false] at hload

end
end Foulkes.FixedScale.Transition.EmptyOrder
