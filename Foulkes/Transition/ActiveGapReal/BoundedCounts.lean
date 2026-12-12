import Foulkes.Transition.ActiveReal.Axis
import Foulkes.FixedScale.FarSource

namespace Foulkes.FixedScale.Transition.ActiveGapReal

open Finset Real Spatial Foulkes.Finite
open scoped Classical
noncomputable section

variable {r d : ℕ} {u : ℝ} {v : Fin (r+2) → ℝ}

private def heads : Option (Fin (r+1)) → ℕ
  | none => 0
  | some _ => 1

private def colors : Option (Fin (r+1)) → Fin (r+1) → ℕ
  | none => fun i => if i=0 then 2 else 0
  | some j => fun i => if i=j then 1 else 0

private theorem colors_sum (c : Option (Fin (r+1))) : heads c + ∑ i, colors c i = 2 := by
  cases c <;> simp [heads,colors]

private theorem colors_injective : Function.Injective (@colors r) := by
  intro x y h
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some i =>
      have hh := congrFun h 0
      by_cases hi : (0:Fin (r+1)) = i <;> simp [colors,hi] at hh
  | some i =>
    cases y with
    | none =>
      have hh := congrFun h 0
      by_cases hi : (0:Fin (r+1)) = i <;> simp [colors,hi] at hh
    | some j =>
      by_cases hij : i=j
      · simp [hij]
      · have hh := congrFun h i
        simp [colors,hij] at hh

private def progression (p : Option (Fin (r+1)) × Fin (d-1)) : Spatial.Atom (r+2) d :=
  Box.Rectangle.complete (Fin.cons (p.2.val+heads p.1) (colors p.1)) (by
    rw [Fin.sum_univ_succ,Fin.cons_zero]
    simp only [Fin.cons_succ,add_assoc,colors_sum]
    have := p.2.isLt
    omega)

private theorem progression_part (p : Option (Fin (r+1)) × Fin (d-1)) :
    part (progression p) = Fin.cons (p.2.val+heads p.1) (colors p.1) := rfl

private theorem progression_injective :
    Function.Injective (@progression r d) := by
  intro p q hpq
  have he := congrArg part hpq
  rw [progression_part,progression_part] at he
  have hc : p.1 = q.1 := colors_injective (funext fun i =>
    congrFun he i.succ)
  have hj := congrFun he 0
  simp only [Fin.cons_zero,hc] at hj
  exact Prod.ext hc (Fin.ext (Nat.add_right_cancel hj))

private theorem progression_mem (p : Option (Fin (r+1)) × Fin (d-1)) :
    progression p ∈ ActiveReal.positiveParts r d := by
  rw [ActiveReal.positiveParts,mem_filter,parts,mem_filter]
  refine ⟨⟨mem_univ _,?_⟩,?_⟩
  · rw [progression_part,Fin.sum_univ_succ,Fin.cons_zero]
    simp only [Fin.cons_succ,add_assoc,colors_sum,Nat.le_add_left]
  · rw [progression_part]
    cases hc : p.1 with
    | none => exact ⟨0,by simp [colors]⟩
    | some i => exact ⟨i,by simp [colors]⟩

private def colorLog (u : ℝ) (v : Fin (r+2) → ℝ) : Option (Fin (r+1)) → ℝ
  | none => u+2*v ((0:Fin (r+1)).succ)
  | some i => u+v 0+v i.succ

private theorem colorLog_neg (hu : u ≤ 0) (hv : ∀ i,v i < 0) (c : Option (Fin (r+1))) :
    colorLog u v c < 0 := by
  cases c with
  | none => simp only [colorLog]; linarith only [hu,hv (0:Fin (r+1)).succ]
  | some i => simp only [colorLog]; linarith only [hu,hv 0,hv i.succ]

private theorem log_progression (p : Option (Fin (r+1)) × Fin (d-1)) :
    logAt (progression p) u v = colorLog u v p.1+(p.2.val:ℝ)*v 0 := by
  rw [logAt,progression_part,Fin.sum_univ_succ]
  cases hc : p.1 <;> simp [heads,colors,colorLog,Nat.cast_add] <;> ring

/-- Single-color progressions account for the elementary color product.
The length-two progression in one color gives a strictly positive surplus. -/
theorem positiveMean_progressions (hu : u ≤ 0) (hv : ∀ i,v i < 0)
    (ht : exp (((d-1:ℕ):ℝ)*v 0) ≤ 1/2) :
    (∑ i : Fin (r+1), binaryPotential (u+v 0+v i.succ)) +
      binaryPotential (u+2*v ((0:Fin (r+1)).succ)) -
        2*(r+2:ℝ)*exp (((d-1:ℕ):ℝ)*v 0) ≤ (-v 0)*ActiveReal.positiveMean d u v := by
  let S := ActiveReal.positiveParts r d
  let f (α : Spatial.Atom (r+2) d) := binaryDensity (logAt α u v)
  let J := Option (Fin (r+1))
  let τ := -v 0
  let h := fun c : J => ∑ j ∈ range (d-1),
    Transition.axisMean (exp (v 0)) (exp (colorLog u v c)) j
  have hsum : (∑ c, h c) ≤ ActiveReal.positiveMean d u v := by
    have hsub : univ.image (@progression r d) ⊆ S :=
      image_subset_iff.mpr (fun p _ => progression_mem p)
    have hh := sum_le_sum_of_subset_of_nonneg (f:=f) hsub
      (fun α hα _ => Color.density_nonneg (logAt_neg hu hv
        (nonsingleton _ _ α (mem_filter.mp hα).1)))
    rw [sum_image progression_injective.injOn,Fintype.sum_prod_type] at hh
    have he (c : J) : (∑ j : Fin (d-1), f (progression (c,j))) = h c := by
      unfold h
      rw [← Fin.sum_univ_eq_sum_range]
      apply sum_congr rfl
      intro j _
      simp only [f,log_progression,Transition.axisMean,binaryDensity,exp_add,exp_nat_mul]
    simp only [he] at hh
    exact hh
  have hpoint (c : J) : binaryPotential (colorLog u v c) -
      2*exp (((d-1:ℕ):ℝ)*v 0) ≤ τ*h c := by
    have hneg := colorLog_neg hu hv c
    have hh := (axisMean_sum_log_bounds (exp_pos (v 0)) (exp_lt_one_iff.mpr (hv 0))
      (exp_pos (colorLog u v c)).le (exp_lt_one_iff.mpr hneg) (d-1)).2
    rw [log_exp,← exp_nat_mul,← exp_add] at hh
    have hb : exp (colorLog u v c+((d-1:ℕ):ℝ)*v 0) ≤ exp (((d-1:ℕ):ℝ)*v 0) :=
      exp_le_exp.mpr (add_le_of_nonpos_left hneg.le)
    have hlog := (neg_log_one_sub_le_two_mul (exp_pos _).le (hb.trans ht)).trans
      (mul_le_mul_of_nonneg_left hb (by norm_num))
    change _ ≤ -v 0*h c
    unfold h binaryPotential
    linarith only [hh,hlog]
  have hh := sum_le_sum (s:=univ) (fun c _ => hpoint c)
  rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum] at hh
  have hcard : Fintype.card J = r+2 := by simp [J]
  have he : (∑ c : J, binaryPotential (colorLog u v c)) =
      (∑ i : Fin (r+1), binaryPotential (u+v 0+v i.succ))+
        binaryPotential (u+2*v ((0:Fin (r+1)).succ)) := by
    change (∑ c : Option (Fin (r+1)), binaryPotential (colorLog u v c)) = _
    rw [Fintype.sum_option]
    exact add_comm _ _
  rw [hcard,he,Nat.cast_add,Nat.cast_ofNat] at hh
  linarith only [hh,mul_le_mul_of_nonneg_left hsum (neg_nonneg.mpr (hv 0).le)]

/-- The bounded-color surplus stays quantitative when the tail radii
are bounded away from one and one color radius is bounded below. -/
theorem positiveMean_color_surplus (hu : u ≤ 0) (hv : ∀ i,v i < 0)
    {W p z₀ : ℝ} (hW : ∀ i : Fin (r+1), width v i.succ ≤ W)
    (hp : 0 ≤ p) (hcolor : p ≤ exp (v ((0:Fin (r+1)).succ)))
    (hcount : z₀ ≤ exp u) (ht : exp (((d-1:ℕ):ℝ)*v 0) ≤ 1/2) :
    (∑ i : Fin (r+1), binaryPotential (v i.succ)) + z₀*p^2 -
      ((r+1:ℝ)*W*(-u-v 0)+2*(r+2:ℝ)*exp (((d-1:ℕ):ℝ)*v 0)) ≤
      (-v 0)*ActiveReal.positiveMean d u v := by
  have hh := positiveMean_progressions hu hv ht
  have hΔ : 0 ≤ -u-v 0 := by linarith only [hu,hv 0]
  have hpoint (i : Fin (r+1)) : binaryPotential (v i.succ)-W*(-u-v 0) ≤
      binaryPotential (u+v 0+v i.succ) := by
    have hd : binaryDensity (v i.succ) ≤ W :=
      (mul_le_of_le_one_left
        (inv_nonneg.mpr (sub_nonneg.mpr (exp_le_one_iff.mpr (hv i.succ).le)))
        (exp_le_one_iff.mpr (hv i.succ).le)).trans (hW i)
    have h := binaryPotential_support (hv i.succ) (by linarith only [hu,hv 0,hv i.succ] :
      u+v 0+v i.succ < 0)
    linarith only [h,mul_le_mul_of_nonneg_right hd hΔ]
  have hsum := sum_le_sum (s:=univ) (fun i _ => hpoint i)
  rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at hsum
  have hpole : exp (u+2*v ((0:Fin (r+1)).succ)) < 1 :=
    exp_lt_one_iff.mpr (by linarith only [hu,hv (0:Fin (r+1)).succ])
  have hplus : z₀*p^2 ≤ binaryPotential (u+2*v ((0:Fin (r+1)).succ)) := by
    have ht0 := (log_one_sub_difference (exp_pos _).le hpole).1
    simp only [sub_zero,log_one,zero_sub,div_one] at ht0
    unfold binaryPotential
    refine (mul_le_mul hcount (pow_le_pow_left₀ hp hcolor 2) (sq_nonneg _)
      (exp_pos _).le).trans ?_
    rw [← exp_nat_mul,← exp_add]
    exact ht0
  linarith only [hh,hsum,hplus]

end
end Foulkes.FixedScale.Transition.ActiveGapReal
