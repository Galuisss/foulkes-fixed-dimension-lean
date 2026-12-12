import Foulkes.Transition.MixedLoadJacobian

namespace Foulkes.FixedScale.Transition

open Finset Real Foulkes.Finite
open scoped BigOperators Classical
noncomputable section

private def atomOfParts {r d : ℕ} (p : Fin (r+2) → ℕ) (hp : ∑ i,p i ≤ d)
    (hc : ∃ i : Fin (r+1), 0 < p i.succ) : PositiveAlphabet r d :=
  ⟨⟨⟨∑ i,p i,Nat.lt_succ_of_le hp⟩,⟨p,mem_piAntidiag.mpr ⟨rfl,by simp⟩⟩⟩,hc⟩

private theorem spatialLog_atomOfParts {r d : ℕ} (p : Fin (r+2) → ℕ) (hp : ∑ i,p i ≤ d)
    (hc : ∃ i : Fin (r+1), 0 < p i.succ) (w : Fin (r+2) → ℝ) :
    positiveSpatialLog (atomOfParts p hp hc) w = ∑ i, (p i:ℝ)*w i := by
  rw [positiveSpatialLog_apply]
  rfl

/-- Singleton, doubled singleton, and mixed long-axis parts separate
all count and spatial directions in the positive-color alphabet. -/
theorem positiveAlphabet_affine_separates {r d : ℕ} (hd : 2 ≤ d)
    (v : Fin (r+2) → ℝ) (τ : ℝ)
    (h : ∀ i : PositiveAlphabet r d, τ+positiveSpatialLog i v = 0) : τ = 0 ∧ v = 0 := by
  have hOne (i : Fin (r+1)) : τ+v i.succ = 0 := by
    let p : Fin (r+2) → ℕ := Pi.single i.succ 1
    have hp : ∑ j,p j ≤ d := by simp [p,hd.trans' (by decide : 1 ≤ 2)]
    have hc : ∃ j : Fin (r+1), 0 < p j.succ := ⟨i,by simp [p]⟩
    have he := h (atomOfParts p hp hc)
    rw [spatialLog_atomOfParts] at he
    simpa only [p,Pi.single_apply,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,ite_mul,
      one_mul,zero_mul,sum_ite_eq',mem_univ,ite_true] using he
  have hTwo : τ+2*v (Fin.succ 0) = 0 := by
    let p : Fin (r+2) → ℕ := Pi.single (Fin.succ 0) 2
    have hp : ∑ j,p j ≤ d := by simp [p,hd]
    have hc : ∃ j : Fin (r+1), 0 < p j.succ := ⟨0,by simp [p]⟩
    have he := h (atomOfParts p hp hc)
    rw [spatialLog_atomOfParts] at he
    simpa only [p,Pi.single_apply,Nat.cast_ite,Nat.cast_ofNat,Nat.cast_zero,ite_mul,
      zero_mul,sum_ite_eq',mem_univ,ite_true] using he
  have hBoth : τ+(v 0+v (Fin.succ 0)) = 0 := by
    let p : Fin (r+2) → ℕ := Pi.single 0 1+Pi.single (Fin.succ 0) 1
    have hp : ∑ j,p j ≤ d := by simpa [p,sum_add_distrib] using hd
    have hc : ∃ j : Fin (r+1), 0 < p j.succ := ⟨0,by simp [p]⟩
    have he := h (atomOfParts p hp hc)
    rw [spatialLog_atomOfParts] at he
    simpa only [p,Pi.add_apply,Pi.single_apply,Nat.cast_add,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,
      add_mul,sum_add_distrib,ite_mul,one_mul,zero_mul,sum_ite_eq',mem_univ,ite_true] using he
  have hτ : τ = 0 := by linarith only [hOne 0,hTwo]
  refine ⟨hτ,funext fun i => ?_⟩
  cases i using Fin.cases with
  | zero => exact (show v 0 = 0 by linarith only [hτ,hOne 0,hBoth])
  | succ i => exact (show v i.succ = 0 by linarith only [hτ,hOne i])

/-- Quadratic form of the complete positive-color count-spatial
Hessian, before profiling away the count equation. -/
def positiveCountSpatialQuadratic {r : ℕ} (d : ℕ) (w : Fin (r+2) → ℝ) (ξ : ℝ)
    (v : Fin (r+2) → ℝ) (τ : ℝ) : ℝ :=
  ∑ i : PositiveAlphabet r d, binaryCurvature (ξ+positiveSpatialLog i w)*
    (τ+positiveSpatialLog i v)^2

theorem positiveCountSpatialQuadratic_pos {r d : ℕ} (hd : 2 ≤ d)
    (w v : Fin (r+2) → ℝ) (ξ τ : ℝ)
    (h : ∀ i : PositiveAlphabet r d, ξ+positiveSpatialLog i w < 0) (hv : v ≠ 0) :
    0 < positiveCountSpatialQuadratic d w ξ v τ := by
  let f (i : PositiveAlphabet r d) := binaryCurvature (ξ+positiveSpatialLog i w)*
    (τ+positiveSpatialLog i v)^2
  obtain ⟨i,hi⟩ : ∃ i : PositiveAlphabet r d, τ+positiveSpatialLog i v ≠ 0 := by
    by_contra! hh
    exact hv (positiveAlphabet_affine_separates hd v τ hh).2
  have hc (i : PositiveAlphabet r d) : 0 < binaryCurvature (ξ+positiveSpatialLog i w) :=
    div_pos (exp_pos _) (sq_pos_of_pos (sub_pos.mpr (exp_lt_one_iff.mpr (h i))))
  have hp : 0 < f i := mul_pos (hc i) (sq_pos_of_ne_zero hi)
  exact hp.trans_le (single_le_sum (s:=univ) (f:=f)
    (fun j _ => mul_nonneg (hc j).le (sq_nonneg _)) (mem_univ i))

end
end Foulkes.FixedScale.Transition
