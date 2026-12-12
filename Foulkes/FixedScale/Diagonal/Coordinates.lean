import Foulkes.FixedScale.Diagonal.Match

namespace Foulkes.FixedScale.Diagonal
open Finset Real Filter Topology Foulkes.Finite LargeBox
noncomputable section

variable {r a b d : ℕ}

def atomScale (r a : ℕ) : Fin (r+3) → ℝ :=
  Fin.cons a (Fin.cons (a:ℝ) (fun _ : Fin (r+1) => 1))

def atomCoord (a d : ℕ) (f : Fin (r+1) → ℕ) (j : ℕ) : Fin (r+3) → ℝ :=
  Fin.cons (((d:ℝ)-j-Color.size f)/a) (Fin.cons ((j:ℝ)/a) (fun i => (f i:ℝ)))

def atomBump (k : Option (Fin (r+1))) (i : Fin (r+3)) : ℝ :=
  if k.map (fun j => j.succ.succ) = some i then 1 else 0

theorem atomScale_pos (ha : 0 < a) (i : Fin (r+3)) : 0 < atomScale r a i := by
  cases i using Fin.cases with
  | zero => exact Nat.cast_pos.mpr ha
  | succ i => cases i using Fin.cases <;> simp [atomScale,ha]

theorem atomScale_ge (ha : 0 < a) (i : Fin (r+3)) : 1 ≤ atomScale r a i := by
  have h : (1:ℝ) ≤ a := by exact_mod_cast Nat.succ_le_of_lt ha
  cases i using Fin.cases with
  | zero => exact h
  | succ i => cases i using Fin.cases <;> simp [atomScale,h]

theorem atomCoord_eval (α : InnerWeights (r+3) d) (i : Fin (r+3)) :
    atomCoord a d (fun k => α.val k.succ.succ) (α.val (Fin.succ 0)) i =
      (α.val i:ℝ)/atomScale r a i := by
  cases i using Fin.cases with
  | zero =>
    have hs := (mem_piAntidiag.mp α.property).1
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ] at hs
    have ht : ((α.val 0:ℝ)+(α.val (Fin.succ 0):ℝ)) +
        ∑ k : Fin (r+1), (α.val k.succ.succ:ℝ) = d := by
      exact_mod_cast (by omega : α.val 0 + α.val (Fin.succ 0) +
        ∑ k : Fin (r+1), α.val k.succ.succ = d)
    simp only [atomCoord,atomScale,Fin.cons_zero,Color.size,Nat.cast_sum]
    congr 1
    linarith only [ht]
  | succ i => cases i using Fin.cases <;> simp [atomCoord,atomScale]

theorem atomCoord_shift (α : InnerWeights (r+3) d) (i : Fin (r+3)) (k : Fin (r+1)) :
    atomCoord a d (fun j => α.val j.succ.succ) (α.val (Fin.succ 0)) i + atomBump (some k) i =
      ((addLetter k.succ.succ α).val i:ℝ)/atomScale r a i := by
  rw [atomCoord_eval]
  by_cases he : i=k.succ.succ
  · subst i
    simp [addLetter,atomBump,atomScale]
  · simp [addLetter,atomBump,he,Ne.symm he]

theorem atomBump_abs_le (k : Option (Fin (r+1))) (i : Fin (r+3)) : |atomBump k i| ≤ 1 := by
  unfold atomBump
  split <;> norm_num

theorem atomCoord_abs_le (ha : 0 < a) {C : ℝ} (hC : 0 ≤ C)
    (hb : (b:ℝ) ≤ C*a) (hd : d ≤ b) (f : Fin (r+1) → ℕ) {j : ℕ} (hj : j ≤ b)
    (i : Fin (r+3)) :
    |atomCoord a d f j i| ≤ (2*C+1)*(1+Color.size f) := by
  have hap : (0:ℝ) < a := Nat.cast_pos.mpr ha
  have ha1 : (1:ℝ) ≤ a := by exact_mod_cast Nat.succ_le_of_lt ha
  have hds : (d:ℝ)/a ≤ C :=
    (div_le_iff₀ hap).mpr ((Nat.cast_le.mpr hd).trans hb)
  have hjs : (j:ℝ)/a ≤ C :=
    (div_le_iff₀ hap).mpr ((Nat.cast_le.mpr hj).trans hb)
  have hf : (Color.size f:ℝ)/a ≤ Color.size f :=
    div_le_self (Nat.cast_nonneg _) ha1
  have hCs := mul_nonneg hC (Nat.cast_nonneg (α:=ℝ) (Color.size f))
  have hn := Nat.cast_nonneg (α:=ℝ) (Color.size f)
  cases i using Fin.cases with
  | zero =>
    simp only [atomCoord,Fin.cons_zero,sub_div]
    have ht := (abs_sub _ ((Color.size f:ℝ)/a)).trans
      (add_le_add (abs_sub ((d:ℝ)/a) ((j:ℝ)/a)) le_rfl)
    rw [abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hap.le),
      abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hap.le),
      abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hap.le)] at ht
    linarith only [ht,hds,hjs,hf,hCs,hn,hC]
  | succ i =>
    cases i using Fin.cases with
    | zero =>
      simp only [atomCoord,Fin.cons_succ,Fin.cons_zero,
        abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hap.le)]
      linarith only [hjs,hCs,hn,hC]
    | succ i =>
      simp only [atomCoord,Fin.cons_succ,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (f i))]
      have hfi : (f i:ℝ) ≤ Color.size f := Nat.cast_le.mpr
        (single_le_sum (f:=f) (fun _ _ => Nat.zero_le _) (mem_univ i))
      linarith only [hfi,hCs,hn,hC]

theorem atomCoord_diff {e₁ e₂ : ℕ} (ha : 0 < a) (hab : a ≤ b) (he : e₂ ≤ e₁)
    (hgap : e₁-e₂ ≤ b-a) (f : Fin (r+1) → ℕ) (j : ℕ) (i : Fin (r+3)) :
    |atomCoord a e₁ f j i-atomCoord a e₂ f j i| ≤ ((b:ℝ)-a)/a := by
  have hap : (0:ℝ) < a := Nat.cast_pos.mpr ha
  have hgap' : (e₁:ℝ)-e₂ ≤ (b:ℝ)-a := by
    rw [← Nat.cast_sub he,← Nat.cast_sub hab]
    exact_mod_cast hgap
  cases i using Fin.cases with
  | zero =>
    simp only [atomCoord,Fin.cons_zero,← sub_div,sub_sub_sub_cancel_right]
    rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr he)) hap.le)]
    exact div_le_div_of_nonneg_right hgap' hap.le
  | succ i =>
    simp only [atomCoord,Fin.cons_succ,sub_self,abs_zero]
    exact div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hab)) hap.le

end
end Foulkes.FixedScale.Diagonal
