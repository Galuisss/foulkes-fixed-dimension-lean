import Foulkes.FixedScale.LargeBox.GapUpper

namespace Foulkes.FixedScale.LargeBox.Saddle
open Finset Real
noncomputable section
variable {r n d m e : ℕ} {x : Configuration r} (z : Saddle x n d) (y : Saddle x m e)
  {C A : ℝ}

def Comparable (_ : Saddle x n d) (_ : Saddle x m e) (C : ℝ) :=
  1 ≤ C ∧ (n:ℝ) ≤ C*m ∧ (m:ℝ) ≤ C*n

theorem comparable_symm (h : z.Comparable y C) : y.Comparable z C := ⟨h.1,h.2.2,h.2.1⟩

theorem compare_length (h : z.Comparable y C) (i) : z.length i ≤ C*y.length i := by
  have hi := weight_pos x i
  have hu : weight x i/n ≤ C*(weight x i/m) := by
    rw [← mul_div_assoc,div_le_div_iff₀ z.n_pos y.n_pos]
    linarith only [mul_le_mul_of_nonneg_left h.2.2 hi.le]
  rw [length,length,mul_add,mul_one]
  exact add_le_add h.1 hu

theorem compare_odds (h : z.Comparable y C) (i) : z.odds i ≤ C*y.odds i := by
  have hw := weight_pos x i.succ
  rw [odds,odds,← mul_div_assoc,div_le_div_iff₀ (add_pos hw z.n_pos) (add_pos hw y.n_pos)]
  exact_mod_cast (show weight x i.succ * (weight x i.succ + (m:ℝ)) ≤
    C * weight x i.succ * (weight x i.succ + (n:ℝ)) from by
      linarith only [mul_le_mul_of_nonneg_left h.2.2 hw.le,
        mul_le_mul_of_nonneg_right h.1 (sq_nonneg (weight x i.succ))])

theorem compare_sizes (h : z.Comparable y C) (i) : z.sizes i ≤ C^2*y.sizes i := by
  have hc := zero_lt_one.trans_le h.1
  have hs {a b : ℝ} (hb : 0 ≤ b) (hab : a ≤ C^2*b) : √a ≤ C*√b := by
    refine (sqrt_le_sqrt hab).trans_eq ?_
    rw [sqrt_mul (sq_nonneg _),sqrt_sq hc.le]
  cases i using Fin.cases with
  | zero =>
    have hC : C ≤ C^2 := le_self_pow₀ h.1 (by decide)
    have hn := h.2.1.trans (mul_le_mul_of_nonneg_right hC y.n_pos.le)
    exact (hs y.n_pos.le hn).trans (mul_le_mul_of_nonneg_right hC (sqrt_nonneg _))
  | succ i =>
    have hu : (n:ℝ)*z.odds i ≤ C^2*((m:ℝ)*y.odds i) := by
      refine (mul_le_mul h.2.1 (z.compare_odds y h i) (z.odds_pos i).le
        (mul_nonneg hc.le y.n_pos.le)).trans_eq ?_
      ring
    have hm := hs (mul_nonneg y.n_pos.le (y.odds_pos i).le) hu
    have hl : z.span i ≤ C*y.span i := z.compare_length y h i.succ
    rw [sizes,sizes,Fin.cons_succ,Fin.cons_succ]
    refine (mul_le_mul hl hm (sqrt_nonneg _) (mul_nonneg hc.le (y.span_pos _).le)).trans_eq ?_
    ring

def radiusConstant (A C : ℝ) := 2*A*C

theorem radiusConstant_ge (hA : 1 ≤ A) (hC : 1 ≤ C) : 1 ≤ radiusConstant A C :=
  one_le_mul_of_one_le_of_one_le (by linarith) hC

theorem compare_radius (h : z.Comparable y C) (hz : z.Regular A) (i) :
    exp (z.v i) ≤ radiusConstant A C*exp (y.v i) := by
  cases i using Fin.cases with
  | zero => simpa [z.eqs.1,y.eqs.1] using radiusConstant_ge hz.one h.1
  | succ i =>
    have hc := zero_lt_one.trans_le h.1
    have hA := zero_lt_one.trans_le hz.one
    rw [radiusConstant,mul_assoc]
    exact (z.space_upper hz.one hz.count i).trans (mul_le_mul_of_nonneg_left
      ((z.compare_odds y h i).trans (mul_le_mul_of_nonneg_left (y.odds_le i) hc.le)) (by positivity))

theorem edgeConstant_pos (hA : 1 ≤ A) : 0 < edgeConstant r A :=
  mul_pos (curvatureBound_pos hA) (add_pos secondConstant_pos one_pos)

def changeBound (r : ℕ) (A C : ℝ) := 32*A*edgeConstant r A*C

theorem compare_edge (h : z.Comparable y C) (hz : z.Regular A) (hy : y.Regular A)
    {i j} (hij : i < j) : z.edgeSum i j ≤ changeBound r A C * y.edgeSum i j := by
  have hp := edgeConstant_pos (r:=r) hz.one
  have hw := weight_pos x i
  have hc := zero_lt_one.trans_le h.1
  unfold changeBound
  linarith only [z.edge_upper hz hij,
    mul_le_mul_of_nonneg_left (z.compare_length y h j) (mul_nonneg hp.le hw.le),
    mul_le_mul_of_nonneg_left (y.edge_lower hy hij) (mul_nonneg hp.le hc.le)]

theorem compare_root (h : z.Comparable y C) (hz : z.Regular A) (hy : y.Regular A)
    {i j} (hij : i < j) :
    1-z.quotientRadius i j ≤ changeBound r A C * (1-y.quotientRadius i j) := by
  have hp := (weight_pos x i).trans_le (z.edge_ge_load hij)
  apply le_of_mul_le_mul_right _ hp
  rw [← z.edge_identity hij,y.edge_identity hij]
  have hs := y.compare_edge z (z.comparable_symm y h) hy hz hij
  linarith only [mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr (y.quotient_le hij))]

theorem gap_eq (i j : Fin (r+3)) : z.gap i j = exp (z.v i)*(1-z.quotientRadius i j) := by
  rw [gap,quotientRadius,mul_sub,mul_one,← exp_add,add_sub_cancel]

theorem compare_gap (h : z.Comparable y C) (hz : z.Regular A) (hy : y.Regular A)
    {i j} (hij : i < j) :
    z.gap i j ≤ (radiusConstant A C * changeBound r A C)*y.gap i j := by
  have hp := zero_lt_one.trans_le (radiusConstant_ge hz.one h.1)
  rw [z.gap_eq,y.gap_eq]
  refine (mul_le_mul (z.compare_radius y h hz i) (z.compare_root y h hz hy hij)
    (sub_nonneg.mpr (z.quotient_le hij)) (mul_nonneg hp.le (exp_pos _).le)).trans_eq ?_
  ring

end
end Foulkes.FixedScale.LargeBox.Saddle
