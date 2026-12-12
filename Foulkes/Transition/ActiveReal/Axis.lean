import Foulkes.Transition.ActiveReal.Basic
import Foulkes.Transition.AxisGap

namespace Foulkes.FixedScale.Transition.ActiveReal

open Finset Real Spatial

noncomputable section

variable {r d : ℕ}

def axisParts (r d : ℕ) : Finset (Atom (r+2) d) :=
  (parts (r+2) d 2).filter fun α => ∀ i : Fin (r+1), part α i.succ = 0

def axisMean (d : ℕ) (u v : ℝ) :=
  ∑ j ∈ range (d-1), Transition.axisMean (exp v) (exp (u+2*v)) j

theorem mean_eq_positive_add_axis (d : ℕ) (u : ℝ) (v : Fin (r+2) → ℝ) :
    mean (parts (r+2) d 2) u v = positiveMean d u v + axisMean d u (v 0) := by
  have hAxis : mean (axisParts r d) u v = axisMean d u (v 0) := by
    symm
    unfold axisMean mean
    let F (j : ℕ) (hj : j ∈ range (d-1)) : Atom (r+2) d :=
      Box.Rectangle.complete (fun i => if i=0 then j+2 else 0) (by
        have hj' := mem_range.mp hj
        simp only [sum_ite_eq',mem_univ,ite_true]
        omega)
    have hF (j : ℕ) (hj : j ∈ range (d-1)) (i : Fin (r+2)) :
        part (F j hj) i = if i=0 then j+2 else 0 := rfl
    have htotal (j : ℕ) (hj : j ∈ range (d-1)) : ∑ i, part (F j hj) i = j+2 := by
      simp only [hF,sum_ite_eq',mem_univ,ite_true]
    refine sum_bij F ?_ ?_ ?_ ?_
    · intro j hj
      apply mem_filter.mpr
      refine ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
      · rw [htotal j hj]
        omega
      · intro i
        simp [hF j hj,Fin.succ_ne_zero]
    · intro j hj k hk he
      have hh := congrArg (fun α => part α 0) he
      simp only [hF,ite_true] at hh
      omega
    · intro α hα
      have hc := (mem_filter.mp hα).2
      have he : ∑ i, part α i = part α 0 := by
        simp [Fin.sum_univ_succ,hc]
      have h₂ : 2 ≤ part α 0 := he ▸ (mem_filter.mp (mem_filter.mp hα).1).2
      let j := part α 0-2
      have hj : j ∈ range (d-1) := by
        have hp := part_le α 0
        apply mem_range.mpr
        dsimp [j]
        omega
      refine ⟨j,hj,part_injective (funext fun i => ?_)⟩
      cases i using Fin.cases with
      | zero => rw [hF j hj,ite_eq_left rfl];dsimp [j];omega
      | succ i => rw [hF j hj,ite_eq_right (Fin.succ_ne_zero _),hc]
    · intro j hj
      have he : exp (logAt (F j hj) u v) = exp (u+2*v 0)*exp (v 0)^j := by
        simp only [logAt,hF,Nat.cast_ite,Nat.cast_zero,ite_mul,zero_mul,sum_ite_eq',
          mem_univ,ite_true,Nat.cast_add,Nat.cast_ofNat,← exp_nat_mul,← exp_add]
        congr 1
        ring
      simp only [Transition.axisMean,binaryDensity,he]
  unfold positiveMean
  rw [← hAxis]
  unfold mean positiveParts axisParts
  have hf : ((parts (r+2) d 2).filter fun α => ¬ ∃ i : Fin (r+1), 0 < part α i.succ) =
      ((parts (r+2) d 2).filter fun α => ∀ i : Fin (r+1), part α i.succ = 0) := by
    ext α
    simp only [mem_filter,not_exists,not_lt,nonpos_iff_eq_zero]
  rw [← hf,sum_filter_add_sum_filter_not]

theorem axisMean_lower_log {u v : ℝ} (hu : u ≤ 0) (hv : v < 0) (hd : 2 ≤ d) :
    log (1-exp (u+((d:ℝ)+1)*v)) - log (1-exp (u+2*v)) ≤
      (-v)*axisMean d u v := by
  have h₁ : u+2*v < 0 := by linarith
  have h := (axisMean_sum_log_bounds (exp_pos v) (exp_lt_one_iff.mpr hv)
    (exp_pos (u+2*v)).le (exp_lt_one_iff.mpr h₁) (d-1)).2
  rw [log_exp,← exp_nat_mul,← exp_add,Nat.cast_sub (by omega),Nat.cast_one] at h
  have he : u+2*v+((d:ℝ)-1)*v = u+((d:ℝ)+1)*v := by ring
  rwa [he] at h

theorem axisMean_upper_log {u v : ℝ} (hu : u ≤ 0) (hv : v < 0) (hd : 2 ≤ d) :
    (-v)*axisMean d u v ≤
      log (1-exp (u+(d:ℝ)*v)) - log (1-exp (u+v)) := by
  have h₁ : u+v < 0 := add_neg_of_nonpos_of_neg hu hv
  have h := (axisMean_sum_log_bounds (exp_pos v) (exp_lt_one_iff.mpr hv)
    (exp_pos (u+v)).le (exp_lt_one_iff.mpr h₁) (d-1)).1
  rw [log_exp,← exp_nat_mul,← exp_add,Nat.cast_sub (by omega),Nat.cast_one] at h
  convert h using 1
  · unfold axisMean
    apply congrArg ((-v)*·)
    apply sum_congr rfl
    intro i _
    unfold Transition.axisMean
    rw [pow_succ, ← mul_assoc,mul_right_comm (exp (u+v)),← exp_add]
    rw [show u+v+v = u+2*v by ring]
  · ring_nf

theorem positiveMean_nonneg {d : ℕ} {u : ℝ} {v : Fin (r+2) → ℝ}
    (hu : u ≤ 0) (hv : ∀ i, v i < 0) : 0 ≤ positiveMean d u v :=
  sum_nonneg fun α hα =>
    Color.density_nonneg (logAt_neg hu hv (nonsingleton _ _ α (mem_filter.mp hα).1))

theorem positiveMean_lower {d : ℕ} {w : Fin (r+2) → ℝ} {u M κ : ℝ}
    (z : Saddle d w u) (hw : 2^(r+3) < w 0) (hm : -M ≤ u)
    (hκ : κ ≤ exp (z.v 1)) :
    z.box.floorMass M 2 (exp (-1)) * κ * (volume z.v/2^(r+2)) ≤
      positiveMean d u z.v := by
  let i : Fin (r+2) := (0 : Fin (r+1)).succ
  let T (g : z.box.Grid) := z.box.shifted i (steps z.v i) le_rfl g
  have hT (g : z.box.Grid) : T g ∈ positiveParts r d := by
    apply mem_filter.mpr
    refine ⟨(covers z.neg z.fits).2.2 _ _ _ _,⟨0,?_⟩⟩
    change 0 < (z.box.shifted i (z.box.width i) le_rfl g).val i.succ
    rw [Box.Rectangle.shifted_succ]
    simp only [Box.Rectangle.translation,ite_true]
    exact (steps_pos z.neg i).trans_le (Nat.le_add_left _ _)
  let P := z.box.floorMass M 2 (exp (-1))
  let F (α : Atom (r+2) d) := binaryDensity (logAt α u z.v)
  have hPoint (g : z.box.Grid) : P*κ ≤ F (T g) := by
    have hk := z.box.radii_weights (z.radii hw hm)
    have hR := hk.shifted i (steps z.v i) le_rfl g
    change P*z.sparsity i ≤ exp (affineColorLog (T g) u (Saddle.pad z.v)) at hR
    rw [z.pad_log] at hR
    exact ((mul_le_mul_of_nonneg_left (hκ.trans (z.radius_le i))
      (z.box.floorMass_pos _ _ _).le).trans hR).trans
      (density_ge (logAt_neg z.count z.neg (nonsingleton _ _ _ (mem_filter.mp (hT g)).1)))
  have hSum : ∑ g, F (T g) ≤ positiveMean d u z.v := by
    have hI : Function.Injective T := z.box.shifted_injective i le_rfl
    rw [← sum_image hI.injOn]
    exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr fun g _ => hT g)
      (fun α ha _ => Color.density_nonneg
        (logAt_neg z.count z.neg (nonsingleton _ _ α (mem_filter.mp ha).1)))
  have hg : volume z.v/2^(r+2) ≤ (Fintype.card z.box.Grid:ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    rw [mul_comm,Saddle.box]
    exact filled_size z.neg z.fits
  rcases le_total κ 0 with hn|hn
  · exact (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (z.box.floorMass_pos _ _ _).le hn)
        (div_nonneg z.volume_pos.le (by positivity)))
      |>.trans (positiveMean_nonneg z.count z.neg)
  have h := (sum_le_sum (s:=univ) (fun g _ => hPoint g)).trans hSum
  rw [sum_const,card_univ,nsmul_eq_mul,mul_comm] at h
  exact (mul_le_mul_of_nonneg_left hg (mul_nonneg (z.box.floorMass_pos _ _ _).le hn)).trans h

end
end Foulkes.FixedScale.Transition.ActiveReal
