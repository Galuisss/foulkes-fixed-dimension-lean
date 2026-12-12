import Foulkes.Transition.CountPressure
import Foulkes.Transition.CountTilt
import Foulkes.Transition.ActiveGap
import Foulkes.FixedScale.Color.Tail

namespace Foulkes.FixedScale.Transition

open Finset Real Foulkes.Finite
open scoped BigOperators Classical
noncomputable section

/-- Positive-color count pressure in the finite rectangular color table. -/
theorem positiveCountPressure_eq_mesh {r : ℕ} (d : ℕ) (v : Fin (r+3) → ℝ)
    (hv : v 0 = 0) (ξ : ℝ) :
    positiveCountPressure d (fun i => exp (v i.succ)) ξ =
      ∑ f ∈ (Color.box (r+1) d).erase 0, Color.mesh d (Color.size f)
        (Color.parameter ξ v f) (Color.tilt v) := by
  have h := Color.pressure_sum (le_refl d) v hv ξ
  rw [← sum_erase_add _ _ Color.zero_mem,Color.size_zero,Color.parameter_zero] at h
  change discretePressure (exp ∘ v) d (exp ξ) = _ at h
  rw [pressure_eq_counts d v hv ξ] at h
  exact add_right_cancel h

private theorem parameter_nonzero_neg {r : ℕ} (v : Fin (r+2) → ℝ)
    (hv : ∀ i : Fin r, v i.succ.succ < 0) {ξ : ℝ} (hξ : ξ ≤ 0)
    (f : Fin r → ℕ) (hf : f ≠ 0) : Color.parameter ξ v f < 0 := by
  have hneg j : (f j:ℝ)*v j.succ.succ ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (hv j).le
  obtain ⟨i,hi⟩ : ∃ i, 0 < f i := by
    by_contra! h
    exact hf (funext fun i => Nat.eq_zero_of_le_zero (h i))
  have hi' : (0:ℝ) < f i := by exact_mod_cast hi
  rw [Color.parameter,← sum_erase_add _ _ (mem_univ i)]
  have hsum : (∑ j ∈ univ.erase i, (f j:ℝ)*v j.succ.succ) ≤ 0 :=
    sum_nonpos fun j _ => hneg j
  linarith only [hξ,hsum,mul_neg_of_pos_of_neg hi' (hv i)]

private theorem axisMean_eq_density {r : ℕ} (v : Fin (r+2) → ℝ)
    (f : Fin r → ℕ) (ξ : ℝ) (j : ℕ) :
    binaryDensity (Color.parameter ξ v f - Color.tilt v*j) =
      axisMean (exp (v (Fin.succ 0)))
        (exp ξ*colorWeight (fun i : Fin r => exp (v i.succ.succ)) f) j := by
  rw [binaryDensity,axisMean,Color.parameter,Color.tilt,colorWeight, ← exp_nat_mul]
  simp only [← exp_nat_mul,← exp_sum,← exp_add, neg_mul,sub_neg_eq_add]
  ring_nf

/-- Exact colorwise expression for the positive-color count mean. It
is valid at radius one because the empty part has been removed. -/
theorem positiveCountMean_eq_mesh {r : ℕ} (d : ℕ) (v : Fin (r+3) → ℝ)
    (h0 : v 0 = 0) (hv : ∀ i : Fin (r+2), v i.succ < 0)
    {ξ : ℝ} (hξ : ξ ≤ 0) :
    positiveCountMean d (fun i => exp (v i.succ)) ξ =
      ∑ f ∈ colorShell (Fin (r+1)) d, ∑ j ∈ range (d+1-Color.size f),
        axisMean (exp (v (Fin.succ 0)))
          (exp ξ * colorWeight (fun i : Fin (r+1) => exp (v i.succ.succ)) f) j := by
  let u i := exp (v (Fin.succ i))
  have hc (i : PositiveAlphabet r d) : exp ξ*positiveWeight u i < 1 := by
    obtain ⟨k,hk⟩ := i.property
    have hprod : positiveWeight u i < 1 := by
      rw [positiveWeight,← prod_erase_mul _ _ (mem_univ k.succ)]
      have hrest : (∏ j ∈ univ.erase k.succ, u j ^ i.val.2.val j) ≤ 1 :=
        prod_le_one₀ (fun j _ => pow_nonneg (exp_pos _).le _) (fun j _ =>
          pow_le_one₀ (exp_pos _).le (exp_lt_one_iff.mpr (hv j)).le)
      exact (mul_le_of_le_one_left (pow_nonneg (exp_pos _).le _) hrest).trans_lt
        (pow_lt_one₀ (exp_pos _).le (exp_lt_one_iff.mpr (hv k.succ)) hk.ne')
    exact (mul_le_of_le_one_left (prod_nonneg fun j _ => pow_nonneg (exp_pos _).le _)
      (exp_le_one_iff.mpr hξ)).trans_lt hprod
  have hD := positiveCountPressure_hasDerivAt d u ξ hc
  have hg : positiveCountPressure d u =
      fun t => ∑ f ∈ (Color.box (r+1) d).erase 0,
        Color.mesh d (Color.size f) (Color.parameter t v f) (Color.tilt v) :=
    funext (positiveCountPressure_eq_mesh d v h0)
  rw [hg] at hD
  have hM : HasDerivAt (fun t => ∑ f ∈ (Color.box (r+1) d).erase 0,
        Color.mesh d (Color.size f) (Color.parameter t v f) (Color.tilt v))
      (∑ f ∈ (Color.box (r+1) d).erase 0, ∑ j ∈ range (d+1-Color.size f),
        binaryDensity (Color.parameter ξ v f - Color.tilt v*j)) ξ := by
    apply HasDerivAt.fun_sum
    intro f hf
    unfold Color.mesh
    apply HasDerivAt.fun_sum
    intro j _
    have hn := parameter_nonzero_neg v (fun i => hv i.succ) hξ f (mem_erase.mp hf).1
    have htail : 0 ≤ Color.tilt v*j := mul_nonneg (neg_nonneg.mpr (hv 0).le) (Nat.cast_nonneg _)
    have hparam : HasDerivAt (fun t => Color.parameter t v f - Color.tilt v*j) 1 ξ :=
      HasDerivAt.sub_const _ (HasDerivAt.add_const (∑ i, (f i:ℝ)*v i.succ.succ) (hasDerivAt_id ξ))
    change HasDerivAt (binaryPotential ∘ fun t => Color.parameter t v f - Color.tilt v*j) _ ξ
    simpa only [mul_one] using
      (hasDerivAt_binaryPotential (sub_neg.mpr (hn.trans_le htail))).comp ξ hparam
  rw [hD.unique hM]
  simp_rw [axisMean_eq_density]
  symm
  apply sum_subset
  · intro f hf
    have hf' := (mem_colorShell f _).mp hf
    exact mem_erase.mpr ⟨hf'.1,Fintype.mem_piFinset.mpr fun i => mem_range.mpr (Nat.lt_succ_of_le
      ((single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)).trans hf'.2))⟩
  · intro f hf hs
    have hsize : ¬ Color.size f ≤ d := fun h => hs ((mem_colorShell _ _).mpr ⟨(mem_erase.mp hf).1,h⟩)
    simp [show d+1-Color.size f=0 by omega]

end
end Foulkes.FixedScale.Transition
