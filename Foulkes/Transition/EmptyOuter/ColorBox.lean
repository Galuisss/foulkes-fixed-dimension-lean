import Foulkes.Transition.CountColorBox
import Foulkes.Transition.ReferenceChart
import Foulkes.Transition.EmptyLocal.Actual

namespace Foulkes.FixedScale.Transition.EmptyOuter

open Finset Real Spatial Spatial.Sample Transition.Box Foulkes.Finite
open EmptyLocal (mixedPoint actualAmplitudeAt)
open LargeBox (Phases)
open scoped Classical
noncomputable section

variable {r d : ℕ}

def rectangle (x : Sample r) (hd : x.d ≤ d) : Rectangle r d where
  width := steps x.z.v
  width_pos := steps_pos x.z.neg
  anchor := (0 : Fin (r+1)).succ
  offset := 2
  offset_pos := by decide
  room := x.z.fits.trans hd

def odds (x : Sample r) (i : Fin (r+2)) : ℝ :=
  if 1 < steps x.z.v i then 1 else exp (-1/2)*exp (x.z.v i)

theorem odds_nonneg (x : Sample r) (i : Fin (r+2)) : 0 ≤ odds x i := by
  unfold odds
  split_ifs <;> positivity

theorem odds_compare (x : Sample r) (i : Fin (r+2)) :
    exp (-1/2)*x.z.sparsity i ≤ odds x i := by
  unfold odds Saddle.sparsity
  split_ifs
  · rw [mul_one]
    exact exp_le_one_iff.mpr (by norm_num)
  · rfl

theorem radii (x : Sample r) (hd : x.d ≤ d) (c : Fin (r+2) → ℝ) (hc : ∀ i, |c i| ≤ 1/2)
    {ξ T κ : ℝ} (hξ : -T ≤ ξ) (hκ : 0 < κ) (hAnchor : κ ≤ exp (-1/2)*exp (x.z.v 1)) :
    (rectangle x hd).Radii ξ (Saddle.pad (referenceChart x.z.v c)) (odds x) T 3 κ := by
  have h₁ : ∀ i, odds x i ≤ 1 := by
    intro i
    unfold odds
    split_ifs
    · rfl
    · rw [← exp_add,exp_le_one_iff]
      linarith only [x.z.neg i]
  refine ⟨rfl,hξ,by norm_num,hκ,?_,?_,h₁,fun i hi => ite_eq_left hi,?_⟩
  · refine hAnchor.trans ?_
    change exp (-1/2)*exp (x.z.v 1) ≤ odds x 1
    unfold odds
    split_ifs
    · rw [← exp_add,exp_le_one_iff]
      linarith only [x.z.neg 1]
    · rfl
  · intro i
    unfold odds
    split_ifs <;> positivity
  · intro i
    change log (odds x i)-3/(steps x.z.v i:ℝ) ≤ referenceChart x.z.v c i
    have hw := x.z.width_pos i
    have hs : (0:ℝ) < steps x.z.v i := Nat.cast_pos.mpr (steps_pos x.z.neg i)
    have hshift : -(1/2:ℝ)/width x.z.v i ≤ referenceChart x.z.v c i-x.z.v i := by
      rw [referenceChart,add_sub_cancel_left,div_eq_mul_inv]
      have he : (width x.z.v i)⁻¹ = 1-exp (x.z.v i) := inv_inv _
      rw [he,mul_comm]
      exact mul_le_mul_of_nonneg_left ((neg_abs_le (c i)).trans' (neg_le_neg (hc i)))
        (sub_nonneg.mpr (exp_le_one_iff.mpr (x.z.neg i).le))
    have hshift' : -(1/2:ℝ)/(steps x.z.v i:ℝ) ≤ referenceChart x.z.v c i-x.z.v i := by
      refine le_trans ?_ hshift
      rw [neg_div,neg_div]
      exact neg_le_neg (div_le_div_of_nonneg_left (by norm_num) hs (steps_le x.z.neg i))
    unfold odds
    split_ifs with h
    · have he := step_decay x.z.neg i (m:=steps x.z.v i-1)
        (Nat.sub_lt (steps_pos x.z.neg i) zero_lt_one)
      rw [Nat.cast_sub (show 1 ≤ steps x.z.v i from steps_pos x.z.neg i),Nat.cast_one] at he
      have ht : (2:ℝ) ≤ steps x.z.v i := by exact_mod_cast h
      have hh := mul_le_mul_of_nonpos_right ht (x.z.neg i).le
      have hl : -2/(steps x.z.v i:ℝ) ≤ x.z.v i := by
        rw [div_le_iff₀ hs]
        linarith only [he,hh]
      rw [log_one,zero_sub]
      rw [neg_div] at hl hshift'
      have hs' := (div_le_div_iff_of_pos_right hs).2 (by norm_num : 2+(1/2:ℝ) ≤ 3)
      rw [add_div] at hs'
      linarith only [hshift',hl,hs']
    · rw [← exp_add,log_exp]
      rw [neg_div] at hshift
      linarith only [hshift,show (1/2:ℝ)/width x.z.v i ≤ 1/2 from
        div_le_self (by norm_num) (width_ge x.z.neg i),show (0:ℝ) ≤ 3/(steps x.z.v i:ℝ) by positivity]

def spatialPenalty (x : Sample r) (φ : Fin (r+2) → ℝ) : ℝ :=
  volume x.z.v * ∑ i, odds x i * (min 1 ((steps x.z.v i:ℝ)*|φ i|))^2

theorem spatialPenalty_nonneg (x : Sample r) (φ : Fin (r+2) → ℝ) : 0 ≤ spatialPenalty x φ :=
  mul_nonneg (zero_le_one.trans (volume_ge x.z.neg))
    (sum_nonneg fun i _ => mul_nonneg (odds_nonneg x i) (sq_nonneg _))

def rate (r : ℕ) (T κ : ℝ) :=
  exp (-T+2*(2*log κ-3*((r+2:ℝ)*(1+2))))/(4*2^(r+2)*Rectangle.phaseBound r)

theorem rate_pos (r : ℕ) (T κ : ℝ) : 0 < rate r T κ := by
  have := Rectangle.phaseBound_pos (r:=r)
  unfold rate
  positivity

theorem positive_atom_lt {ν : Fin (r+2) → ℝ} (hν : ∀ i, ν i < 0)
    {ξ : ℝ} (hξ : ξ ≤ 0) (α : Box.Atom r d) (hα : α ∈ positiveAtoms r d) :
    atomRadius ξ (Saddle.pad ν) α < 1 := by
  obtain ⟨i,hi⟩ := (mem_filter.mp hα).2
  rw [atomRadius,Rectangle.affine_of_succ _ _ _ rfl,exp_lt_one_iff]
  exact add_neg_of_nonpos_of_neg hξ (sum_neg'
    (fun i _ => mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (hν i).le)
    ⟨i.succ,mem_univ _,mul_neg_of_pos_of_neg (Nat.cast_pos.mpr hi) (hν _)⟩)

theorem colorbox (x : Sample r) (hd : x.d ≤ d) (c φ : Fin (r+2) → ℝ) (hc : ∀ i, |c i| ≤ 1/2)
    {ξ T κ ψ : ℝ} (hξ : -T ≤ ξ) (hξ₀ : ξ ≤ 0) (hκ : 0 < κ)
    (hAnchor : κ ≤ exp (-1/2)*exp (x.z.v 1)) (hφ : ∀ i, |φ i| ≤ π) (hψ : |ψ| ≤ π) :
    ‖complexEuler (positiveAtoms r d) ξ (Saddle.pad (referenceChart x.z.v c)) ψ (Saddle.pad φ)‖ /
      realEuler (positiveAtoms r d) ξ (Saddle.pad (referenceChart x.z.v c)) ≤
        exp (-(rate r T κ*spatialPenalty x φ)) := by
  have hv : ∀ i, referenceChart x.z.v c i < 0 := fun i =>
    (referenceChart_width_comparable x.z.v c x.z.neg hc i).2.1.trans_lt
      (div_neg_of_neg_of_pos (x.z.neg i) (by norm_num))
  have hcard := filled_size x.z.neg x.z.fits
  rw [Rectangle.card_grid,Nat.cast_prod] at hcard
  have hb := (rectangle x hd).colorbox (φ:=Saddle.pad φ)
    ((rectangle x hd).positive_coverage (i:=(0:Fin (r+1))) rfl)
    (radii x hd c hc hξ hκ hAnchor) (by positivity : (0:ℝ) < 2^(r+2)) hcard
    (positive_atom_lt hv hξ₀) rfl hφ hψ
  refine hb.trans (exp_le_exp.mpr (neg_le_neg ?_))
  have he : (rectangle x hd).damping T 3 κ (2^(r+2)) = rate r T κ := rfl
  rw [he,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (rate_pos r T κ).le
  unfold spatialPenalty
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans (volume_ge x.z.neg))
  exact le_add_of_nonneg_left (sq_nonneg ψ)

end
end Foulkes.FixedScale.Transition.EmptyOuter
