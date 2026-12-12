import Foulkes.FixedScale.Color.Radius
import Foulkes.FixedScale.LargeBox.Switch

namespace Foulkes.FixedScale.Diagonal
open Finset Real Foulkes.Finite LargeBox
noncomputable section

variable {r a b d : ℕ}

def tableSum (r b d : ℕ) (F : (Fin r → ℕ) → ℕ → ℝ) : ℝ :=
  ∑ f ∈ Color.box r b, ∑ j ∈ range (d + 1 - Color.size f), F f j

def stripSum (r b a d : ℕ) (F : (Fin r → ℕ) → ℕ → ℝ) : ℝ :=
  ∑ f ∈ Color.box r b, ∑ j ∈ Ico (a + 1 - Color.size f) (d + 1 - Color.size f), F f j

def rowOf (f : Fin r → ℕ) (j : ℕ) : Fin (r+1) → ℕ :=
  Fin.cons j f

def logAtom (u : ℝ) (v : Fin (r+2) → ℝ) (f : Fin r → ℕ) (j : ℕ) : ℝ :=
  Color.parameter u v f - Color.tilt v * j

theorem logAtom_eq (u : ℝ) (v : Fin (r+2) → ℝ) (f : Fin r → ℕ) (j : ℕ) :
    logAtom u v f j = u + ∑ i : Fin (r+1), (rowOf f j i : ℝ) * v i.succ := by
  rw [Fin.sum_univ_succ]
  simp only [logAtom, Color.parameter, Color.tilt, rowOf, Fin.cons_zero, Fin.cons_succ]
  ring

theorem sum_atoms (hd : d ≤ b) (F : (Fin r → ℕ) → ℕ → ℝ) :
    ∑ α : InnerWeights (r+2) d, F (fun i => α.val i.succ.succ) (α.val (Fin.succ 0)) =
      tableSum r b d F := by
  unfold tableSum
  rw [sum_sigma']
  symm
  refine sum_bij (Color.atom (r:=r) (b:=b) (d:=d)) (fun _ _ => mem_univ _) ?_ ?_ ?_
  · intro y hy z hz he
    have ht := congrArg (fun α : InnerWeights (r+2) d => fun i : Fin r => α.val i.succ.succ) he
    have hj := congrArg (fun α : InnerWeights (r+2) d => α.val (Fin.succ 0)) he
    exact Sigma.ext ht (heq_of_eq hj)
  · intro α _
    let f := fun i : Fin r => α.val i.succ.succ
    let j := α.val (Fin.succ 0)
    have hs : α.val 0 + (j + Color.size f) = d := by
      have h := (mem_piAntidiag.mp α.property).1
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at h
      exact h
    have hy : (⟨f,j⟩ : Σ _ : Fin r → ℕ, ℕ) ∈ Color.table r b d := by
      refine mem_sigma.mpr ⟨Fintype.mem_piFinset.mpr ?_,mem_range.mpr ?_⟩
      · intro i
        have hi : f i ≤ Color.size f := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
        exact mem_range.mpr (show f i < b+1 by omega)
      · change j < d + 1 - Color.size f
        omega
    refine ⟨⟨f,j⟩,hy,Subtype.ext ?_⟩
    funext i
    cases i using Fin.cases with
    | zero => change d-(j+Color.size f) = α.val 0; omega
    | succ i => cases i using Fin.cases <;> rfl
  · intro _ _
    rfl

theorem rowOf_atom (α : InnerWeights (r+2) d) (i : Fin (r+1)) :
    rowOf (fun k : Fin r => α.val k.succ.succ) (α.val (Fin.succ 0)) i = α.val i.succ := by
  cases i using Fin.cases <;> rfl

theorem logAtom_atom (α : InnerWeights (r+2) d) (u : ℝ) (v : Fin (r+2) → ℝ)
    (hv : v 0 = 0) :
    logAtom u v (fun k : Fin r => α.val k.succ.succ) (α.val (Fin.succ 0)) =
      affineColorLog α u v := by
  rw [logAtom_eq, affineColorLog, Fin.sum_univ_succ (fun i : Fin (r+2) => (α.val i : ℝ) * v i),
    hv, mul_zero, zero_add]
  simp only [rowOf_atom]

theorem table_sub (F G : (Fin r → ℕ) → ℕ → ℝ) :
    tableSum r b d (fun f j => F f j - G f j) = tableSum r b d F - tableSum r b d G := by
  simp only [tableSum, sum_sub_distrib]

theorem table_mul (F : (Fin r → ℕ) → ℕ → ℝ) (c : ℝ) :
    tableSum r b d (fun f j => c * F f j) = c * tableSum r b d F := by
  simp only [tableSum, mul_sum]

theorem table_le (F G : (Fin r → ℕ) → ℕ → ℝ)
    (h : ∀ f, f ∈ Color.box r b → ∀ j, j ∈ range (d + 1 - Color.size f) → F f j ≤ G f j) :
    tableSum r b d F ≤ tableSum r b d G :=
  sum_le_sum fun f hf => sum_le_sum fun j hj => h f hf j hj

theorem table_split (ha : a ≤ d) (F : (Fin r → ℕ) → ℕ → ℝ) :
    tableSum r b d F = tableSum r b a F + stripSum r b a d F := by
  unfold tableSum stripSum
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro f _
  exact (sum_range_add_sum_Ico _ (by omega)).symm

theorem table_ray_le (F : (Fin r → ℕ) → ℕ → ℝ)
    (h : ∀ f j, 0 ≤ F f j) {g : Fin r → ℕ} (hg : g ∈ Color.box r b) :
    ∑ j ∈ range (d+1-Color.size g), F g j ≤ tableSum r b d F :=
  single_le_sum (f:=fun f => ∑ j ∈ range (d+1-Color.size f), F f j)
    (fun f _ => sum_nonneg fun j _ => h f j) hg

theorem geom_color {δ : ℝ} (hδ : 0 < δ) :
    ∑ f ∈ Color.box r b, exp (-(δ * Color.size f)) ≤ ((1-exp (-δ))⁻¹)^r := by
  have h := geometric_weight_sum_le (D:=b) (Color.box r b)
    (fun f hf i => Nat.le_of_lt_succ (mem_range.mp (Fintype.mem_piFinset.mp hf i)))
    (y:=fun _ => exp (-δ)) (fun _ => (exp_pos _).le)
    (fun _ => exp_lt_one_iff.mpr (neg_neg_of_pos hδ))
  have he (f : Fin r → ℕ) : ∏ i, exp (-δ) ^ f i = exp (-(δ * Color.size f)) := by
    rw [show -(δ * Color.size f) = (Color.size f : ℝ) * (-δ) by ring]
    simp only [Color.size, Nat.cast_sum, sum_mul, exp_sum, exp_nat_mul]
  simpa only [he, prod_const, card_univ, Fintype.card_fin] using h

theorem strip_abs_le {δ M : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M) (ha : a ≤ d)
    (F : (Fin r → ℕ) → ℕ → ℝ)
    (h : ∀ f j, j ≤ d → |F f j| ≤ M * exp (-(δ * Color.size f))) :
    |stripSum r b a d F| ≤ (d-a : ℕ) * M * ((1-exp (-δ))⁻¹)^r := by
  unfold stripSum
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ f ∈ Color.box r b, (d-a : ℕ) * (M * exp (-(δ * Color.size f))) := by
      apply sum_le_sum
      intro f _
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ _j ∈ Ico (a+1-Color.size f) (d+1-Color.size f), M * exp (-(δ * Color.size f)) :=
          sum_le_sum fun j hj => h f j (by have := (mem_Ico.mp hj).2; omega)
        _ ≤ _ := by
          rw [sum_const, nsmul_eq_mul, Nat.card_Ico]
          apply mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (by positivity)
    _ ≤ _ := by
      simp_rw [← mul_assoc]
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (geom_color hδ) (by positivity)

end
end Foulkes.FixedScale.Diagonal
