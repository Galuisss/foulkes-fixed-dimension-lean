import Foulkes.Transition.EmptyMoments.Phase
import Foulkes.Transition.CountPressure
import Foulkes.FixedScale.Spatial.Inflation
import Foulkes.FixedScale.Spatial.PhaseLimit

namespace Foulkes.FixedScale.Transition.EmptyMoments

open Finset Real Spatial Foulkes.Finite Foulkes.TailStability
open scoped Classical

noncomputable section
variable {r : ℕ}

private theorem positiveAlphabet_sum_le_atoms (d : ℕ) (f : Atom (r+2) d → ℝ)
    (hf : ∀ a, 0 ≤ f a) :
    (∑ a : PositiveAlphabet r d, f ((boundedTailEquiv r d).symm a.val)) ≤ ∑ a, f a := by
  let F (a : FirstRowAlphabet (r+2) d) := f ((boundedTailEquiv r d).symm a)
  have he : (∑ a : FirstRowAlphabet (r+2) d, F a) = ∑ a, f a :=
    (boundedTailEquiv r d).symm.sum_comp f
  rw [← he,← Fintype.sum_subtype_add_sum_subtype CountCurve.positiveColor F]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ ↦ hf _)

private theorem colorSum_le_volume (d : ℕ) (v : Fin (r+2) → ℝ) (hv : ∀ i, v i < 0) :
    (∑ a : PositiveAlphabet r d, positiveWeight (fun i ↦ exp (v i)) a) ≤ volume v := by
  have he (a : PositiveAlphabet r d) : positiveWeight (fun i ↦ exp (v i)) a =
      exp (logAt ((boundedTailEquiv r d).symm a.val) 0 v) := by
    rw [← pow_one (exp (logAt _ _ _)),show (1:ℕ) = 0+1 from rfl,logAt_exp]
    simp only [Nat.zero_add,pow_one,exp_zero,one_mul]
    rfl
  simp_rw [he]
  exact (positiveAlphabet_sum_le_atoms d (fun a ↦ exp (logAt a 0 v)) (fun _ ↦ (exp_pos _).le)).trans
    (exp_sum_le univ (u:=0) le_rfl hv)

private theorem colorCoordinateSum_le_volume (d : ℕ) (v : Fin (r+2) → ℝ) (hv : ∀ i, v i < 0)
    (i : Fin (r+2)) :
    (∑ a : PositiveAlphabet r d, (a.val.2.val i:ℝ)*positiveWeight (fun j ↦ exp (v j)) a) ≤
      (width v i-1)*volume v := by
  let f (a : Atom (r+2) d) := (part a i:ℝ)*exp (logAt a 0 v)
  have he (a : PositiveAlphabet r d) : (a.val.2.val i:ℝ)*positiveWeight (fun i ↦ exp (v i)) a =
      f ((boundedTailEquiv r d).symm a.val) := by
    unfold f
    have h := logAt_exp ((boundedTailEquiv r d).symm a.val) 0 v 0
    simp only [Nat.zero_add,pow_one,exp_zero,one_mul] at h
    rw [h]
    rfl
  simp_rw [he]
  refine (positiveAlphabet_sum_le_atoms d f (fun _ ↦ by unfold f; positivity)).trans ?_
  simpa only [f,Nat.cast_zero,zero_add,one_pow,pow_one,div_one,mul_one,width_div hv] using
    box_first (univ : Finset (Atom (r+2) d)) (u:=0) le_rfl hv i 0

private theorem colorWeight_le_inflate {d : ℕ} {p : Fin (r+2) → ℂ} {w : Fin (r+2) → ℝ}
    (h : ∀ i, (p i).re ≤ inflate w i) (a : PositiveAlphabet r d) :
    positiveWeight (fun i ↦ exp (p i).re) a ≤ positiveWeight (fun i ↦ exp (inflate w i)) a := by
  unfold positiveWeight
  exact prod_le_prod₀ (fun i _ ↦ pow_nonneg (exp_pos _).le _) (fun i _ ↦
    pow_le_pow_left₀ (exp_pos _).le (exp_le_exp.mpr (h i)) _)

theorem diskVariance_le_volume {d : ℕ} (p : Fin (r+2) → ℂ) (ξ : ℂ) (v : Fin (r+2) → ℝ)
    {R δ : ℝ} (hδ : 0 < δ) (hv : ∀ i, v i < 0) (hp : ∀ i, (p i).re ≤ inflate v i)
    (hξR : exp (ξ.re+R) ≤ 2)
    (hPole : ∀ a : PositiveAlphabet r d, ‖Complex.exp ξ*positiveWeight (radii p) a‖*exp R ≤ 1-δ) :
    countDiskVariance d (radii p) (Complex.exp ξ) R ≤ (2:ℝ)^(r+3)*volume v/δ^2 := by
  unfold countDiskVariance
  let F (a : PositiveAlphabet r d) := positiveWeight (fun i ↦ exp (inflate v i)) a
  have hF (a : PositiveAlphabet r d) : 0 ≤ F a := prod_nonneg fun _ _ ↦ pow_nonneg (exp_pos _).le _
  have h (a : PositiveAlphabet r d) : ‖Complex.exp ξ*positiveWeight (radii p) a‖*exp R ≤ 2*F a := by
    rw [norm_atom_log_eq, mul_right_comm,← exp_add]
    exact mul_le_mul hξR (colorWeight_le_inflate hp a) (prod_nonneg fun _ _ ↦ pow_nonneg (exp_pos _).le _) (by norm_num)
  calc
    _ ≤ ∑ a : PositiveAlphabet r d, 2*F a/δ^2 := by
      apply sum_le_sum
      intro a _
      have he : δ ≤ 1-‖Complex.exp ξ*positiveWeight (radii p) a‖*exp R := by linarith only [hPole a]
      exact div_le_div₀ (mul_nonneg (by norm_num) (hF a)) (h a) (sq_pos_of_pos hδ) (pow_le_pow_left₀ hδ.le he _)
    _ = 2*(∑ a, F a)/δ^2 := by rw [← sum_div,← mul_sum]
    _ ≤ _ := by
      have he := (colorSum_le_volume d (inflate v) (inflate_neg hv)).trans (volume_inflate hv)
      refine div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left he (by norm_num)).trans_eq ?_) (sq_nonneg _)
      rw [pow_succ (2:ℝ) (r+2)]
      ring

private theorem width_sub_one_inflate {v : Fin (r+2) → ℝ} (hv : ∀ i, v i < 0) (i : Fin (r+2)) :
    width (inflate v) i-1 ≤ 4*(width v i-1) := by
  have hξ : exp (slack v i/2) ≤ 2 := by
    have hδ : slack v i ≤ 1 := sub_le_self _ (exp_pos _).le
    have hp : exp (-(slack v i/2)) ≥ 1/2 := by linarith only [add_one_le_exp (-(slack v i/2)),hδ]
    rw [exp_neg] at hp
    exact (inv_le_inv₀ (by norm_num : (0:ℝ) < 2) (exp_pos _)).mp (by simpa only [one_div] using hp)
  rw [← width_div (inflate_neg hv),← width_div hv]
  unfold inflate
  rw [exp_add]
  have he := mul_le_mul_of_nonneg_left (mul_le_mul hξ (width_inflate hv i)
    (zero_le_one.trans (width_ge (inflate_neg hv) i)) (by norm_num)) (exp_pos (v i)).le
  rw [← mul_assoc] at he
  exact he.trans_eq (by ring)

/-- The geometric first spatial moment of the complex count weights
preserves the vanishing of a reference radius in a short coordinate. -/
theorem colorCoordinateSum_le_load {d : ℕ} (x : Sample r) (p : Fin (r+2) → ℂ) (ξ : ℂ) {M : ℝ}
    (hLarge : 2^(r+3) < x.w 0) (hTilt : -M ≤ x.u) (hp : ∀ i, (p i).re ≤ inflate x.z.v i)
    (hξ : exp ξ.re ≤ 2) (i : Fin (r+2)) :
    (∑ a : PositiveAlphabet r d, (a.val.2.val i:ℝ)*‖Complex.exp ξ*positiveWeight (radii p) a‖) ≤
      ((2:ℝ)^(r+5)*Saddle.lowerConstant r M)*x.w i := by
  let v := x.z.v
  let F (a : PositiveAlphabet r d) := (a.val.2.val i:ℝ)*positiveWeight (fun j ↦ exp (inflate v j)) a
  have h (a : PositiveAlphabet r d) : ‖Complex.exp ξ*positiveWeight (radii p) a‖ ≤
      2*positiveWeight (fun j ↦ exp (inflate v j)) a := by
    rw [norm_atom_log_eq]
    exact mul_le_mul hξ (colorWeight_le_inflate hp a) (prod_nonneg fun _ _ ↦ pow_nonneg (exp_pos _).le _) (by norm_num)
  calc
    _ ≤ ∑ a, 2*F a := by
      apply sum_le_sum
      intro a _
      exact (mul_le_mul_of_nonneg_left (h a) (Nat.cast_nonneg _)).trans_eq (by unfold F; ring)
    _ ≤ 2*((width (inflate v) i-1)*volume (inflate v)) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (colorCoordinateSum_le_volume d _ (inflate_neg x.z.neg) i) (by norm_num)
    _ ≤ 2*((4*(width v i-1))*((2:ℝ)^(r+2)*volume v)) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (width_sub_one_inflate x.z.neg i) (volume_inflate x.z.neg)
          (zero_le_one.trans (volume_ge (inflate_neg x.z.neg)))
          (mul_nonneg (by norm_num) (sub_nonneg.mpr (width_ge x.z.neg i)))) (by norm_num)
    _ = (2:ℝ)^(r+5)*((width v i-1)*volume v) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (x.z.lower hLarge hTilt i) (by positivity : (0:ℝ) ≤ 2^(r+5))).trans_eq (mul_assoc _ _ _).symm

end
end Foulkes.FixedScale.Transition.EmptyMoments
