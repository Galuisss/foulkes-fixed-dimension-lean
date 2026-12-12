import Foulkes.FixedScale.Uncapped.Step
import Foulkes.FixedScale.Spatial.Scale
import Foulkes.FixedScale.Spatial.Mean

open scoped BigOperators
open Finset Real Filter Topology Foulkes.Finite

namespace Foulkes.FixedScale.Uncapped

open Parts

noncomputable section

private theorem scale_le_of_bounded_components {k : ℕ} {p w : Fin k → ℝ} {P W C : ℝ}
    (hp : Spatial.Scale p P) (hw : Spatial.Scale w W) (hC : 1 ≤ C)
    (hn : ∀ i, 0 ≤ p i) (h : ∀ i, p i ≤ C*max 1 (w i)) :
    P ≤ C^k*W := by
  rcases le_total P W with hPW | hWP
  · exact hPW.trans (le_mul_of_one_le_left hw.pos.le (one_le_pow₀ hC))
  have hprod (i : Fin k) : max 1 (p i/P) ≤ C*max 1 (w i/W) := by
    have hq : max 1 (w i)/W ≤ max 1 (w i/W) := by
      apply (div_le_iff₀ hw.pos).2
      apply max_le
      · exact (hw.ge).trans (le_mul_of_one_le_left hw.pos.le (le_max_left _ _))
      · have he := (div_le_iff₀ hw.pos).1 (le_max_right 1 (w i/W))
        exact he
    have hge : 1 ≤ C*max 1 (w i/W) := hC.trans
      (le_mul_of_one_le_right (zero_le_one.trans hC) (le_max_left _ _))
    apply max_le hge
    calc
      _ ≤ p i/W := div_le_div_of_nonneg_left (hn i) hw.pos hWP
      _ ≤ C*max 1 (w i)/W := div_le_div_of_nonneg_right (h i) hw.pos.le
      _ = C*(max 1 (w i)/W) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hq (zero_le_one.trans hC)
  rw [hp.eq]
  refine (Finset.prod_le_prod₀ (fun i _ ↦ zero_le_one.trans (le_max_left _ _)) (fun i _ ↦ hprod i)).trans_eq ?_
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  change C^k*Spatial.sizeProduct w W = _
  rw [← hw.eq]

theorem extraLoads_pos {r : ℕ} (x : Configuration r) (j : ℕ) (η : Fin (r+1) → ℕ)
    (i : Fin (r+2)) : 1 ≤ extraLoads x j η i := by
  cases i using Fin.cases <;> unfold extraLoads <;> simp only [Fin.cons_zero,Fin.cons_succ] <;> exact_mod_cast Nat.succ_pos _

theorem extraLoads_head_le {r : ℕ} (x : Configuration r) (j : ℕ) (η : Fin (r+1) → ℕ) :
    extraLoads x j η 0 ≤ x.m+2 := by
  unfold extraLoads
  rw [Fin.cons_zero]
  exact_mod_cast (show x.second-(j+1)+2 ≤ x.second+2 by omega)

theorem extraLoads_tail_le {r : ℕ} (x : Configuration r) (j : ℕ) {η : Fin (r+1) → ℕ}
    (hη : Horizontal (fun i ↦ x.rows i.succ.succ) η 2) (i : Fin (r+1)) :
    extraLoads x j η i.succ ≤ x.k+(r+1 : ℕ) := by
  have h := hη.below i
  have hrow : x.rows i.succ.succ ≤ x.rows (0 : Fin (r+1)).succ.succ :=
    x.sorted (Fin.succ_le_succ_iff.mpr (Fin.succ_le_succ_iff.mpr (Fin.zero_le i)))
  unfold extraLoads
  rw [Fin.cons_succ]
  have hi : weightStaircase (r+1) i ≤ r := by unfold weightStaircase; omega
  exact_mod_cast (show η i+weightStaircase (r+1) i+1 ≤ x.rows (0 : Fin (r+1)).succ.succ+(r+1) by omega)

theorem extraLoads_strictAnti {r : ℕ} (x : Configuration r) (j : ℕ) {η : Fin (r+1) → ℕ}
    (hη : Horizontal (fun i ↦ x.rows i.succ.succ) η 2)
    (hhead : x.k+(r+1 : ℕ) < extraLoads x j η 0) :
    StrictAnti (extraLoads x j η) := by
  have hTail : StrictAnti (fun i : Fin (r+1) ↦ extraLoads x j η i.succ) := by
    intro i k hik
    have h₁ := hη.sorted hik.le
    have h₂ : weightStaircase (r+1) k < weightStaircase (r+1) i := by
      have hi := i.isLt
      have hk := k.isLt
      unfold weightStaircase
      change i.val < k.val at hik
      omega
    unfold extraLoads
    simp only [Fin.cons_succ]
    exact_mod_cast (show η k+weightStaircase (r+1) k+1 < η i+weightStaircase (r+1) i+1 by omega)
  intro i k hik
  cases i using Fin.cases with
  | zero =>
    have hk : k ≠ 0 := ne_of_gt hik
    obtain ⟨j',rfl⟩ := Fin.exists_succ_eq_of_ne_zero hk
    exact (extraLoads_tail_le x j hη j').trans_lt hhead
  | succ i =>
    have hk : k ≠ 0 := ne_of_gt ((Fin.zero_le _).trans_lt hik)
    obtain ⟨j',rfl⟩ := Fin.exists_succ_eq_of_ne_zero hk
    exact hTail (by simpa only [Fin.succ_lt_succ_iff] using hik)

/-- The spatial scale at the extra saddle and the original binary
scale are comparable when its first radial exponent has order (m). -/
theorem extraScale_comparable {r : ℕ} (x : Configuration r) (j : ℕ) {η : Fin (r+1) → ℕ}
    (hη : Horizontal (fun i ↦ x.rows i.succ.succ) η 2)
    {C R : ℝ} (hC : 2 ≤ C) (hm : x.m ≤ C*extraLoads x j η 0)
    (hR : Spatial.Scale (extraLoads x j η) R) :
    R ≤ ((r+4 : ℕ) : ℝ)^(r+2)*x.scale ∧ x.scale ≤ C^(r+2)*R := by
  have horig := Spatial.configuration_scale x
  constructor
  · refine scale_le_of_bounded_components hR horig (by exact_mod_cast (show 1 ≤ r+4 by omega))
      (fun i ↦ (extraLoads_pos x j η i).trans' zero_le_one) ?_
    intro i
    cases i using Fin.cases with
    | zero =>
      have hh := extraLoads_head_le x j η
      have ht : x.m ≤ max 1 x.m := le_max_right _ _
      have ho : (1 : ℝ) ≤ max 1 x.m := le_max_left _ _
      change extraLoads x j η 0 ≤ ((r+4 : ℕ) : ℝ)*max 1 x.m
      have hR : (3 : ℝ) ≤ ((r+4 : ℕ) : ℝ) := by exact_mod_cast (show 3 ≤ r+4 by omega)
      nlinarith only [hh,ht,ho,mul_le_mul_of_nonneg_right hR (zero_le_one.trans ho)]
    | succ i =>
      have hh := hη.below i
      have hδ : weightStaircase (r+1) i ≤ r := by unfold weightStaircase; omega
      let y : ℝ := x.rows i.succ.succ
      have hy : y ≤ max 1 y := le_max_right _ _
      have hy₀ : (1 : ℝ) ≤ max 1 y := le_max_left _ _
      have hp : extraLoads x j η i.succ ≤ y+(r+1 : ℕ) := by
        change ((η i+weightStaircase (r+1) i+1 : ℕ) : ℝ) ≤ (x.rows i.succ.succ : ℝ)+(r+1 : ℕ)
        exact_mod_cast (show η i+weightStaircase (r+1) i+1 ≤ x.rows i.succ.succ+(r+1) by omega)
      change extraLoads x j η i.succ ≤ ((r+4 : ℕ) : ℝ)*max 1 y
      push_cast at hp ⊢
      nlinarith only [hp,hy,hy₀,mul_nonneg (Nat.cast_nonneg r (α := ℝ)) (sub_nonneg.mpr hy₀)]
  · refine scale_le_of_bounded_components horig hR (by linarith only [hC]) (fun _ ↦ Nat.cast_nonneg _) ?_
    intro i
    cases i using Fin.cases with
    | zero =>
      change x.m ≤ C*max 1 (extraLoads x j η 0)
      exact hm.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith only [hC]))
    | succ i =>
      have htotal := hη.size
      let ν : Fin (r+1) → ℕ := fun j ↦ x.rows j.succ.succ
      let g (j : Fin (r+1)) := ν j-η j
      have hg (j) : η j+g j = ν j := Nat.add_sub_of_le (hη.below j)
      have hs : (∑ j, η j)+(∑ j, g j) = ∑ j, ν j := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun j _ ↦ hg j)
      have hsum : (∑ j, g j) = 2 := Nat.add_left_cancel (hs.trans htotal.symm)
      have hi := Finset.single_le_sum (f := g) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      rw [hsum] at hi
      have hrow : ν i ≤ 2*(η i+1) := by have := hg i; omega
      have hrow' : (ν i : ℝ) ≤ 2*extraLoads x j η i.succ := by
        change (ν i : ℝ) ≤ 2*((η i+weightStaircase (r+1) i+1 : ℕ) : ℝ)
        exact_mod_cast (show ν i ≤ 2*(η i+weightStaircase (r+1) i+1) by omega)
      exact hrow'.trans (mul_le_mul hC (le_max_right _ _) (zero_le_one.trans (extraLoads_pos x j η i.succ))
        (by linarith only [hC]))

end
end Foulkes.FixedScale.Uncapped
