import Foulkes.Transition.EmptyCenter.Envelope

namespace Foulkes.FixedScale.Transition.EmptyCenter

open Finset Real Spatial Spatial.Saddle Walls Equiv
open LargeBox (Phases)
open scoped Classical
noncomputable section

variable {r : ℕ}

def axisRadius (x : Sample r) (a : ℕ) (s₀ : ℝ) : ℝ :=
  exp (x.z.v 0*((a:ℝ)-s₀)/2)

def axisOccupationBound (b : ℕ) : ℝ := 3*(b:ℝ)+1

theorem mixedCenter_error_on_actual_disk (x : Sample r) (q : Configuration r)
    (hx : x.d = q.a) (hu : x.u = 0) (hw : 2^(r+3) < x.w 0)
    (ν : Fin (r+2) → ℝ) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (σ : Perm (Fin (r+2))) (hσ : σ 0 = 0) (V : Phases r) {K : ℝ}
    (hOrb : ‖x.orbit false σ V‖ ≤ K*‖V‖)
    {e δ : ℝ} (he : 0 ≤ e) (hδ : 0 ≤ δ) (hdisk : δ/(1+‖V‖^2)+e ≤ 1/8)
    (hnear : ∀ i, |ν i-x.z.v i| ≤ e*slack x.z.v i)
    {p : Fin (r+2) → ℂ}
    (hp : p ∈ disk (ν ∘ σ) (slack x.z.v ∘ σ) (δ/(1+‖V‖^2)))
    (s ξ : ℂ) (s₀ : ℝ) (hs₀ : 0 ≤ s₀) (hs₀' : s₀ ≤ (q.a:ℝ))
    (hs : ‖s-(s₀:ℂ)‖ ≤ ((q.a:ℝ)-s₀)/8)
    (hξ : ∀ i : Fin (r+1), ‖ξ‖ ≤ e*slack x.z.v i.succ)
    (hR : axisRadius x q.a s₀ ≤ 1/2) (hφ : |x.phi false V 0| ≤ -x.z.v 0) :
    ‖mixedCenter q t s ξ p (x.phi false V)-x.z.localLog false (x.orbit false σ V)‖ ≤
      K^2*(centerCost x q.b e (axisRadius x q.a s₀) (axisOccupationBound q.b)*‖V‖^2 +
        16*δ*spectralCost r 0*(r+3:ℝ)) := by
  let V' := x.orbit false σ V
  let R := axisRadius x q.a s₀
  let B := axisOccupationBound q.b
  let H := 1+‖V‖^2
  let η := δ/H+e
  have hδ₀ : 0 ≤ δ/H := div_nonneg hδ (by unfold H; positivity)
  have hη : 0 ≤ η := add_nonneg hδ₀ he
  have hp' : p ∘ σ.symm ∈ disk x.z.v (slack x.z.v) η :=
    disk_at_orbit x σ (actual_disk_subset hnear σ hp)
  have hξ' (i : Fin (r+1)) : ‖ξ‖ ≤ η*slack x.z.v i.succ :=
    (hξ i).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hδ₀) (slack_pos x.z.neg _).le)
  have hσ' : σ.symm 0 = 0 := σ.symm_apply_eq.mpr hσ.symm
  have hφ' : x.phi false V' 0 = x.phi false V 0 := by
    rw [show V' = x.orbit false σ V from rfl,x.orbit_phi,Function.comp_apply,hσ']
  have hclose : ‖p 0-(x.z.v 0:ℂ)‖ ≤ (-x.z.v 0)/8 := by
    have h := hp' 0
    simp only [Function.comp_apply,hσ'] at h
    have h₀ := mul_le_mul_of_nonneg_right hdisk (slack_pos x.z.neg 0).le
    linarith only [h,h₀,slack_le x.z.v 0]
  have hsn : ‖s‖ ≤ (q.b:ℝ) := by
    have h := norm_sub_le_norm_sub_add_norm_sub s (s₀:ℂ) 0
    have hq : (q.a:ℝ) ≤ (q.b:ℝ) := Nat.cast_le.mpr q.a_le_b
    simp only [sub_zero,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs₀] at h
    linarith only [h,hs,hq,hs₀']
  have hn (n : ℕ) (hn : n ∈ ({q.a,q.b} : Finset ℕ)) : q.a ≤ n ∧ n ≤ q.b := by
    rcases mem_insert.mp hn with rfl|hn
    · exact ⟨le_rfl,q.a_le_b⟩
    rw [mem_singleton.mp hn]
    exact ⟨q.a_le_b,le_rfl⟩
  have hB (n : ℕ) (hn' : n ∈ ({q.a,q.b} : Finset ℕ)) (i : ℕ) (hi : i ∈ range q.b) :
      ‖(n:ℂ)+i+1-s‖ ≤ B := by
    have h := norm_sub_le (↑n+↑i+1:ℂ) s
    have he : (↑n+↑i+1:ℂ) = ((n+i+1:ℕ):ℂ) := by
      simp only [Nat.cast_add,Nat.cast_one]
    rw [he,Complex.norm_natCast] at h
    push_cast at h
    unfold B axisOccupationBound
    have h₀ : (n:ℝ) ≤ (q.b:ℝ) := Nat.cast_le.mpr (hn n hn').2
    have h₁ : (i:ℝ) ≤ (q.b:ℝ) := Nat.cast_le.mpr (mem_range.mp hi).le
    linarith only [h,h₀,h₁,hsn]
  have hpole (n : ℕ) (hn' : n ∈ ({q.a,q.b} : Finset ℕ)) (i : ℕ) (_ : i ∈ range q.b)
      (τ : ℝ) (hτ : τ ∈ Set.Icc (0:ℝ) 1) :
      ‖Complex.exp ((p ∘ σ.symm) 0*((n:ℂ)+i+1-s) +
        (phase (x.phi false V') 0*((n:ℂ)+i+1-s))*(τ:ℂ))‖ ≤ R := by
    have ha : (q.a:ℝ) ≤ (n:ℝ) := Nat.cast_le.mpr (hn n hn').1
    have hb := hs.trans (by linarith only [ha] : ((q.a:ℝ)-s₀)/8 ≤ ((n:ℝ)-s₀)/8)
    simp only [Function.comp_apply,hσ',phase,hφ']
    refine (numerator_segment_le (x.z.neg 0) hclose hφ n i (hs₀'.trans ha) hb τ hτ).trans ?_
    unfold R axisRadius
    apply exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonpos_left ha (x.z.neg 0).le]
  rw [mixedCenter_orbit x q t s ξ σ hσ p V]
  have h := mixedCenter_error x q hx hu hw ht (R:=R) (B:=B) hη hdisk (exp_pos _).le hR s ξ hξ' hp' V' hB hpole
  refine h.trans ?_
  have hSq : ‖V'‖^2 ≤ K^2*‖V‖^2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hOrb _
  refine (mul_le_mul_of_nonneg_left hSq (centerCost_nonneg x q.b hη (exp_pos _).le)).trans ?_
  have hH : 0 < H := by unfold H; positivity
  have hrel : ‖V‖^2/H ≤ 1 := (div_le_one hH).mpr (le_add_of_nonneg_left zero_le_one)
  have hE : 0 ≤ 16*δ*spectralCost r 0*(r+3:ℝ) := by
    have := upper_pos r 0
    positivity
  have hEq : centerCost x q.b η R B*(K^2*‖V‖^2) =
      K^2*(centerCost x q.b e R B*‖V‖^2 +
        (16*δ*spectralCost r 0*(r+3:ℝ))*(‖V‖^2/H)) := by
    unfold centerCost η
    ring
  change centerCost x q.b η R B*(K^2*‖V‖^2) ≤
    K^2*(centerCost x q.b e R B*‖V‖^2+16*δ*spectralCost r 0*(r+3:ℝ))
  rw [hEq]
  refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (sq_nonneg _)
  exact mul_le_of_le_one_right hE hrel

end
end Foulkes.FixedScale.Transition.EmptyCenter
