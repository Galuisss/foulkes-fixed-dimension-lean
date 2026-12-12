import Foulkes.FixedScale.Diagonal.Edge
import Foulkes.FixedScale.Diagonal.HessianFormula

namespace Foulkes.FixedScale.Diagonal
open Finset Real Filter Topology Foulkes.Finite LargeBox
noncomputable section

variable {r n d : ℕ} {x : Configuration r} {A C T Θ δ ε : ℝ}

def hessianBound (A C ε : ℝ) := max (2/ε) (2*A)*max 1 (2*C/ε)

theorem hessianBound_ge (hA : 1 ≤ A) : 1 ≤ hessianBound A C ε := by
  have hl : 1 ≤ max (2/ε) (2*A) := (by linarith only [hA] : 1 ≤ 2*A).trans (le_max_right _ _)
  exact one_le_mul_of_one_le_of_one_le hl (le_max_left _ _)

theorem sizes_sq_eq (z : Saddle x n d) (i : Fin (r+2)) :
    z.sizes i.succ ^ 2 = weight x i.succ * z.length i.succ := by
  have hm := z.mass_time_length i
  change (n:ℝ)*z.odds i*z.length i.succ = weight x i.succ at hm
  simp only [Saddle.sizes,Fin.cons_succ,mul_pow,Real.sq_sqrt (mul_nonneg z.n_pos.le (z.odds_pos _).le)]
  change z.length i.succ ^ 2 * ((n:ℝ)*z.odds i) = _
  rw [← hm]
  ring

theorem hessianScale_sq_le (z : Saddle x n d) (h : z.Regular A) (hC : 0 < C)
    (hn : (n:ℝ) ≤ C*x.a) (ha : r+3 ≤ x.a) (hε : 0 < ε) (hm : ε*x.a*x.b ≤ x.m)
    (i : Fin (r+3)) :
    (x.a:ℝ)*markRadius z (markOf i) * (hessianUnit r x.a i/z.sizes i)^2 ≤ hessianBound A C ε := by
  have ha' : 0 < x.a := by have := x.a_ge_two; omega
  have hK := hessianBound_ge (C:=C) (ε:=ε) h.one
  rw [div_pow,← mul_div_assoc,div_le_iff₀ (sq_pos_of_pos (z.sizes_pos i))]
  cases i using Fin.cases with
  | zero =>
    simp only [hessianUnit,ite_true,markOf,Fin.cases_zero,markRadius,Option.elim_none,mul_one,one_pow,
      Saddle.sizes,Fin.cons_zero,Real.sq_sqrt z.n_pos.le]
    exact (Nat.cast_le.mpr z.hn).trans (le_mul_of_one_le_left z.n_pos.le hK)
  | succ i =>
    have hL : 0 ≤ max (2/ε) (2*A) := (by linarith only [h.one] : 0 ≤ 2*A).trans (le_max_right _ _)
    have h₁ := rowWeight_bound z h ha hε hm i.succ
    have h₂ := atomScale_length z hC hn ha hε hm i.succ
    have hh := mul_le_mul h₁ h₂ (atomScale_pos ha' _).le (mul_nonneg hL (weight_pos _ _).le)
    rw [hessianUnit,ite_eq_right (Fin.succ_ne_zero i),sizes_sq_eq,hessianBound]
    linarith only [hh]

theorem markRadius_markOf (z : Saddle x n d) (i : Fin (r+3)) :
    markRadius z (markOf i) = if i ≤ (Fin.succ 0 : Fin (r+3)) then 1 else exp (z.v i) := by
  cases i using Fin.cases with
  | zero => simp [markRadius,markOf]
  | succ i =>
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      rw [ite_eq_right (by simp only [Fin.succ_le_succ_iff]; exact not_le_of_gt (Fin.succ_pos _))]
      rfl

theorem markRadius_antitone (z : Saddle x n d) :
    Antitone (fun i : Fin (r+3) => markRadius z (markOf i)) := by
  intro i j hij
  change markRadius z (markOf j) ≤ markRadius z (markOf i)
  rw [markRadius_markOf,markRadius_markOf]
  by_cases hj : j ≤ Fin.succ 0
  · rw [ite_eq_left hj,ite_eq_left (hij.trans hj)]
  · rw [ite_eq_right hj]
    split
    · exact exp_le_one_iff.mpr (z.v_nonpos _)
    · exact exp_le_exp.mpr (z.data.2.1 hij)

theorem hessianFactor_bound (z : Saddle x n d) (h : z.Regular A) (hC : 0 < C)
    (hn : (n:ℝ) ≤ C*x.a) (ha : r+3 ≤ x.a) (hε : 0 < ε) (hm : ε*x.a*x.b ≤ x.m)
    (i j : Fin (r+3)) :
    hessianFactor z i j ≤ hessianBound A C ε/2 := by
  let R (k : Fin (r+3)) := markRadius z (markOf k)
  let X (k : Fin (r+3)) := hessianUnit r x.a k/z.sizes k
  let K := hessianBound A C ε
  have hK : 0 ≤ K := zero_le_one.trans (hessianBound_ge h.one)
  have hR (k : Fin (r+3)) : 0 < R k := markRadius_pos z _
  have hmR : R (max i j)^2 ≤ R i * R j := by
    have hi := markRadius_antitone z (le_max_left i j)
    have hj := markRadius_antitone z (le_max_right i j)
    rw [pow_two]
    exact mul_le_mul hi hj (hR _).le (hR _).le
  have hi : (x.a:ℝ)*R i*(X i)^2 ≤ K := hessianScale_sq_le z h hC hn ha hε hm i
  have hj : (x.a:ℝ)*R j*(X j)^2 ≤ K := hessianScale_sq_le z h hC hn ha hε hm j
  have hh := mul_le_mul hi hj (mul_nonneg (mul_nonneg x.a_pos.le (hR j).le) (sq_nonneg _)) hK
  have hprod := mul_le_mul_of_nonneg_right hmR
    (mul_nonneg (mul_nonneg (sq_nonneg (x.a:ℝ)) (sq_nonneg (X i))) (sq_nonneg (X j)))
  have hs : (2*hessianFactor z i j)^2 ≤ K^2 := by
    change (2*((x.a:ℝ)*R (max i j)/2*X i*X j))^2 ≤ _
    linarith only [hh,hprod]
  by_contra! hn
  have hn' : K < 2*hessianFactor z i j := by linarith only [hn]
  exact (not_lt_of_ge hs) (pow_lt_pow_left₀ hn' hK (by decide))

variable {s : CaseSequence r}

theorem matrix_vanish (h : ∀ᶠ t in atTop,
    Controls (src (s t)) A T Θ δ ∧ Controls (tgt (s t)) A T Θ δ)
    (hδ : 0 < δ) (hC : 1 ≤ C) (hb : ∀ᶠ t in atTop, ((s t).b:ℝ) ≤ C*(s t).a)
    (ha : ∀ᶠ t in atTop, r+3 ≤ (s t).a) (hε : 0 < ε)
    (hm : ∀ᶠ t in atTop, ε*(s t).a*(s t).b ≤ (s t).m)
    (hr : Tendsto (fun t => ((s t).b:ℝ)/(s t).a) atTop (𝓝 1))
    (he : Tendsto (fun t => energy (s t)/(s t).a) atTop (𝓝 0))
    (i j : Fin (r+3)) :
    Tendsto (fun t => (src (s t)).matrix i j-(tgt (s t)).matrix i j) atTop (𝓝 0) := by
  have hmom := hessianMoment_vanish h hδ (zero_le_one.trans hC) hb hr he i j
  have hfac := hessianFactor_ratio hr (fun k => logRadius_vanish h hδ he hr k) i j
  have hl := (hmom.abs.const_mul (hessianBound A C ε/2)).add
    ((hfac.sub_const 1).abs.mul_const (Saddle.matrixBound r A))
  simp only [abs_zero,sub_self,mul_zero,zero_mul,add_zero] at hl
  refine squeeze_zero_norm' ?_ hl
  filter_upwards [h,ha,hm] with t ht ha' hm'
  let z := src (s t)
  let y := tgt (s t)
  let F := hessianFactor z i j
  let G := hessianFactor y i j
  have hpF : 0 < F := hessianFactor_pos _ _ _
  have hpG : 0 < G := hessianFactor_pos _ _ _
  have hF : F ≤ hessianBound A C ε/2 := hessianFactor_bound z ht.1.regular
    (zero_lt_one.trans_le hC) (le_mul_of_one_le_left (s t).a_pos.le hC) ha' hε hm' i j
  have hM := y.matrix_entry ht.2.regular i j
  have heq : z.matrix i j-y.matrix i j =
      F*(hessianMoment z i j-hessianMoment y i j) + (F/G-1)*y.matrix i j := by
    rw [matrix_eq_hessianMoment z,matrix_eq_hessianMoment y]
    change F*hessianMoment z i j-G*hessianMoment y i j =
      F*(hessianMoment z i j-hessianMoment y i j)+(F/G-1)*(G*hessianMoment y i j)
    rw [← mul_assoc,sub_mul,one_mul,div_mul_cancel₀ _ hpG.ne']
    ring
  change ‖z.matrix i j-y.matrix i j‖ ≤ _
  rw [Real.norm_eq_abs,heq]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos hpF]
  exact add_le_add (mul_le_mul_of_nonneg_right hF (abs_nonneg _))
    (mul_le_mul_of_nonneg_left hM (abs_nonneg _))

theorem halfForm_vanish (h : ∀ᶠ t in atTop,
    Controls (src (s t)) A T Θ δ ∧ Controls (tgt (s t)) A T Θ δ)
    (hδ : 0 < δ) (hC : 1 ≤ C) (hb : ∀ᶠ t in atTop, ((s t).b:ℝ) ≤ C*(s t).a)
    (ha : ∀ᶠ t in atTop, r+3 ≤ (s t).a) (hε : 0 < ε)
    (hm : ∀ᶠ t in atTop, ε*(s t).a*(s t).b ≤ (s t).m)
    (hr : Tendsto (fun t => ((s t).b:ℝ)/(s t).a) atTop (𝓝 1))
    (he : Tendsto (fun t => energy (s t)/(s t).a) atTop (𝓝 0))
    (v : Phases r) :
    Tendsto (fun t => (src (s t)).halfForm v-(tgt (s t)).halfForm v) atTop (𝓝 0) := by
  have hmatrix {n d : ℕ} {x : Configuration r} (z : Saddle x n d) : z.halfForm v = ∑ i, ∑ j, v i * z.matrix i j * v j := by
    rw [← z.bilinear_diag,← Matrix.toBilin'_toMatrix' z.bilinear,Matrix.toBilin'_apply]
    rfl
  have ht := tendsto_finsetSum (s:=univ) (fun i (_ : i ∈ univ) =>
    tendsto_finsetSum (s:=univ) (fun j (_ : j ∈ univ) =>
      ((matrix_vanish h hδ hC hb ha hε hm hr he i j).const_mul (v i)).mul_const (v j)))
  simp only [mul_zero,zero_mul,sum_const_zero] at ht
  refine ht.congr (fun t => ?_)
  rw [hmatrix,hmatrix,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [← sum_sub_distrib]
  exact sum_congr rfl (fun j _ => by ring)

end
end Foulkes.FixedScale.Diagonal
