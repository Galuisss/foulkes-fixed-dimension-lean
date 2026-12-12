import Foulkes.Transition.Box.Geometry

namespace Foulkes.FixedScale.Transition.Box
open Finset Foulkes.Finite Real
noncomputable section

variable {r d : ℕ}

def deficit (t : ℝ) := 1-cos t

theorem deficit_nonneg (t : ℝ) : 0 ≤ deficit t := sub_nonneg.mpr (cos_le_one t)

theorem count_isolated (a b : ℝ) : deficit (2*a-b) ≤ 8*deficit a+2*deficit b := by
  have h := one_sub_cos_sub_le (2*a) b
  have ha := one_sub_cos_sub_le a (-a)
  rw [sub_neg_eq_add,← two_mul,cos_neg] at ha
  unfold deficit
  linarith only [h,ha]

def weightedDeficit (p : Atom r d → ℝ) (ψ : ℝ) (φ : Fin (r+3) → ℝ) (α : Atom r d) :=
  p α * deficit (affineColorLog α ψ φ)

def loss (S : Finset (Atom r d)) (p : Atom r d → ℝ) (ψ : ℝ) (φ : Fin (r+3) → ℝ) :=
  ∑ α ∈ S, weightedDeficit p ψ φ α

theorem image_loss_le {ι : Type*} [Fintype ι] {S : Finset (Atom r d)}
    {p : Atom r d → ℝ} (hp : ∀ α ∈ S, 0 ≤ p α) (ψ : ℝ) (φ : Fin (r+3) → ℝ)
    {f : ι → Atom r d} (hf : Function.Injective f) (hS : ∀ k, f k ∈ S) :
    ∑ k, weightedDeficit p ψ φ (f k) ≤ loss S p ψ φ := by
  classical
  rw [← sum_image hf.injOn,loss]
  refine sum_le_sum_of_subset_of_nonneg (fun α hα => ?_) (fun α hα _ =>
    mul_nonneg (hp α hα) (deficit_nonneg _))
  obtain ⟨k,_,rfl⟩ := mem_image.mp hα
  exact hS k

namespace Rectangle
variable (B : Rectangle r d) {S : Finset (Atom r d)} {p : Atom r d → ℝ}
    {e : Fin (r+2) → ℝ} {q : ℝ} (ψ : ℝ) (φ : Fin (r+3) → ℝ)

/-- Mass bounds on the three families used in the count and spatial estimates. -/
structure Weights (p : Atom r d → ℝ) (e : Fin (r+2) → ℝ) (q : ℝ) : Prop where
  base : ∀ k, q ≤ p (B.base k)
  twice : ∀ k, q ≤ p (B.twice k)
  shifted : ∀ i j (hj : j ≤ B.width i) k, q*e i ≤ p (B.shifted i j hj k)

def phaseSize (e : Fin (r+2) → ℝ) :=
  ψ^2 + ∑ i, e i*(min 1 ((B.width i:ℝ)*|φ i.succ|))^2

theorem count_loss (hS : B.Coverage S) (hW : B.Weights p e q) (hq : 0 ≤ q)
    (hp : ∀ α ∈ S, 0 ≤ p α) (hφ : φ 0 = 0) (hψ : |ψ| ≤ π) :
    ((Fintype.card B.Grid:ℝ)*q)*ψ^2 ≤ 5*π^2*loss S p ψ φ := by
  let f := weightedDeficit p ψ φ
  let V := loss S p ψ φ
  let M := (Fintype.card B.Grid:ℝ)*q
  have hM : 0 ≤ M := by unfold M; positivity
  have hpoint (k : B.Grid) :
      q*deficit ψ ≤ 8*f (B.base k)+2*f (B.twice k) := by
    have hphas : 2*affineColorLog (B.base k) ψ φ-affineColorLog (B.twice k) ψ φ = ψ := by
      rw [B.affine_twice ψ φ hφ]
      ring
    refine (mul_le_mul_of_nonneg_left (hphas ▸
      count_isolated (affineColorLog (B.base k) ψ φ) (affineColorLog (B.twice k) ψ φ)) hq).trans ?_
    have h₁ := mul_le_mul_of_nonneg_right (hW.base k) (deficit_nonneg (affineColorLog (B.base k) ψ φ))
    have h₂ := mul_le_mul_of_nonneg_right (hW.twice k) (deficit_nonneg (affineColorLog (B.twice k) ψ φ))
    unfold f weightedDeficit
    linarith only [h₁,h₂]
  have hsum := sum_le_sum (s:=univ) (fun k _ => hpoint k)
  rw [sum_const,card_univ,nsmul_eq_mul,sum_add_distrib,← mul_sum,← mul_sum] at hsum
  have hbase := image_loss_le hp ψ φ B.base_injective hS.1
  have htwice := image_loss_le hp ψ φ B.twice_injective hS.2.1
  have hdef : M*deficit ψ ≤ 10*V := by
    unfold M V f at *
    linarith only [hsum,hbase,htwice]
  have hcos : 2/π^2*ψ^2 ≤ deficit ψ := by
    unfold deficit
    linarith only [Real.cos_le_one_sub_mul_cos_sq hψ]
  have ht := (mul_le_mul_of_nonneg_left hcos hM).trans hdef
  rw [show M*(2/π^2*ψ^2) = (2*(M*ψ^2))/π^2 by ring,
    div_le_iff₀ (sq_pos_of_pos pi_pos)] at ht
  linarith only [ht]

theorem spatial_loss (hS : B.Coverage S) (hW : B.Weights p e q) (hq : 0 ≤ q)
    (he : ∀ i, 0 ≤ e i) (hp : ∀ α ∈ S, 0 ≤ p α) (hφ : φ 0 = 0)
    (i : Fin (r+2)) (hi : |φ i.succ| ≤ π) :
    ((Fintype.card B.Grid:ℝ)*q)*e i*(min 1 ((B.width i:ℝ)*|φ i.succ|))^2 ≤
      36*π^2*loss S p ψ φ := by
  let W := B.width i+1
  let f := weightedDeficit p ψ φ
  let V := loss S p ψ φ
  let g (j : ℕ) (k : B.Grid) : ℝ :=
    if hj : j ≤ B.width i then f (B.shifted i j hj k) else 0
  let m := min 1 ((B.width i:ℝ)*|φ i.succ|)
  have hW' : 2 ≤ W := by have := B.width_pos i; unfold W; omega
  have hw : (0:ℝ) < W := by exact_mod_cast (show 0 < W by omega)
  have hmin : m ≤ min 1 ((W:ℝ)*|φ i.succ|) :=
    min_le_min le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ _)) (abs_nonneg _))
  have hm : 0 ≤ m := le_min zero_le_one (by positivity)
  have hpoint (k : B.Grid) :
      q*e i*((1/(36*π^2))*(W:ℝ)*m^2) ≤ ∑ j ∈ range W, g j k := by
    have hcos := binary_cosine_deficit_block hW' hi (affineColorLog (B.base k) ψ φ)
    have hscale := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm hmin 2)
      (by positivity : 0 ≤ (1/(36*π^2))*(W:ℝ))
    have hterm := mul_le_mul_of_nonneg_left (hscale.trans hcos) (mul_nonneg hq (he i))
    rw [mul_sum] at hterm
    refine hterm.trans ?_
    apply sum_le_sum
    intro j hj
    have hj' : j ≤ B.width i := by have := mem_range.mp hj; unfold W at this; omega
    simp only [g,dite_eq_left hj',f,weightedDeficit,B.affine_shifted ψ φ hφ]
    exact mul_le_mul_of_nonneg_right (hW.shifted i j hj' k) (deficit_nonneg _)
  have hsum := sum_le_sum (s:=univ) (fun k _ => hpoint k)
  rw [sum_const,card_univ,nsmul_eq_mul,sum_comm] at hsum
  have hbound : ∑ j ∈ range W, ∑ k, g j k ≤ (W:ℝ)*V := by
    calc
      _ ≤ ∑ _j ∈ range W, V := by
        apply sum_le_sum
        intro j hj
        have hj' : j ≤ B.width i := by have := mem_range.mp hj; unfold W at this; omega
        simp only [g,dite_eq_left hj',f]
        exact image_loss_le hp ψ φ (B.shifted_injective i hj') (hS.2.2 i j hj')
      _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]
  have hh := hsum.trans hbound
  have ht : (W:ℝ)*(((Fintype.card B.Grid:ℝ)*q)*e i*m^2)/(36*π^2) ≤ (W:ℝ)*V :=
    le_trans (le_of_eq (by ring)) hh
  rw [div_le_iff₀ (mul_pos (by norm_num) (sq_pos_of_pos pi_pos)),mul_right_comm _ V] at ht
  apply le_of_mul_le_mul_left _ hw
  change (W:ℝ)*(((Fintype.card B.Grid:ℝ)*q)*e i*m^2) ≤ (W:ℝ)*(36*π^2*V)
  rw [← mul_assoc (W:ℝ) (36*π^2) V]
  exact ht

def phaseBound (r : ℕ) : ℝ := 5*π^2 + (r+2:ℝ)*(36*π^2)

theorem phaseBound_pos : 0 < phaseBound r := by unfold phaseBound; have := pi_pos; positivity

theorem box_loss (hS : B.Coverage S) (hW : B.Weights p e q) (hq : 0 ≤ q)
    (he : ∀ i, 0 ≤ e i) (hp : ∀ α ∈ S, 0 ≤ p α) (hφ : φ 0 = 0)
    (hs : ∀ i : Fin (r+2), |φ i.succ| ≤ π) (hψ : |ψ| ≤ π) :
    ((Fintype.card B.Grid:ℝ)*q)*B.phaseSize ψ φ e ≤ phaseBound r*loss S p ψ φ := by
  rw [phaseSize,phaseBound,mul_add,add_mul,mul_sum]
  apply add_le_add (B.count_loss ψ φ hS hW hq hp hφ hψ)
  simp_rw [← mul_assoc]
  have h := sum_le_sum (s:=univ) (fun i _ => B.spatial_loss ψ φ hS hW hq he hp hφ i (hs i))
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc,Nat.cast_add,Nat.cast_ofNat] at h
  simpa only [mul_assoc] using h

end Rectangle
end
end Foulkes.FixedScale.Transition.Box
