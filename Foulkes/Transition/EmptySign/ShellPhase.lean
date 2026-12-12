import Foulkes.Transition.EmptySign.PhaseBase
import Foulkes.Transition.ActiveShell.Moments
import Foulkes.Transition.CountPressure

namespace Foulkes.FixedScale.Transition.EmptySign

open Finset Real Spatial ActiveShell EmptyCenter Foulkes.Finite
open scoped Classical
noncomputable section

variable {r a b : ℕ}

private def positiveAtoms (r d : ℕ) : Finset (Atom (r+2) d) :=
  univ.filter fun α => ∃ i : Fin (r+1), 0 < part α i.succ

private def positiveEquiv (r d : ℕ) : PositiveAlphabet r d ≃ ↥(positiveAtoms r d) where
  toFun i := ⟨(boundedTailEquiv r d).symm i.val,mem_filter.mpr ⟨mem_univ _,i.property⟩⟩
  invFun α := ⟨boundedTailEquiv r d α.val,(mem_filter.mp α.property).2⟩
  left_inv i := Subtype.ext ((boundedTailEquiv r d).apply_symm_apply i.val)
  right_inv α := Subtype.ext ((boundedTailEquiv r d).symm_apply_apply α.val)

private def logFactor (p : Fin (r+2) → ℂ) (ξ : ℂ) (f : Fin (r+2) → ℕ) : ℂ :=
  Complex.log (1-Complex.exp (ξ+∑ i, (f i:ℂ)*p i))

private theorem complexPressure_eq_atom_sum (d : ℕ) (p : Fin (r+2) → ℂ) (ξ : ℂ) :
    complexPositiveCountPressure d (fun i => Complex.exp (p i)) (Complex.exp ξ) =
      ∑ α ∈ positiveAtoms r d, -logFactor p ξ (part α) := by
  rw [← sum_attach]
  unfold complexPositiveCountPressure
  apply Fintype.sum_equiv (positiveEquiv r d)
  intro i
  change _ = -logFactor p ξ i.val.2.val
  simp only [logFactor,positiveWeight,Complex.exp_add,Complex.exp_sum,Complex.exp_nat_mul]

private theorem complexPressure_eq_old_atoms (hab : a ≤ b) (p : Fin (r+2) → ℂ) (ξ : ℂ) :
    complexPositiveCountPressure a (fun i => Complex.exp (p i)) (Complex.exp ξ) =
      ∑ α ∈ (positiveAtoms r b).filter (fun α => degree α ≤ a), -logFactor p ξ (part α) := by
  rw [complexPressure_eq_atom_sum]
  let liftAtom (α : Atom (r+2) a) :=
    Box.Rectangle.complete (d:=b) (part α) ((degree_le α).trans hab)
  refine sum_bij (fun α _ => liftAtom α) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro α hα
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hα).2⟩,degree_le α⟩
  · intro α _ β _ he
    exact part_injective (congrArg (fun β : Atom (r+2) b => part β) he)
  · intro α hα
    obtain ⟨hp,hA⟩ := mem_filter.mp hα
    let β := Box.Rectangle.complete (d:=a) (part α) hA
    exact ⟨β,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hp).2⟩,part_injective rfl⟩

def colorInsertion (a b : ℕ) (p : Fin (r+2) → ℂ) (ξ : ℂ) : ℂ :=
  complexPositiveCountPressure b (fun i => Complex.exp (p i)) (Complex.exp ξ) -
    complexPositiveCountPressure a (fun i => Complex.exp (p i)) (Complex.exp ξ)

private theorem colorInsertion_eq_added (hab : a ≤ b) (p : Fin (r+2) → ℂ) (ξ : ℂ) :
    colorInsertion a b p ξ =
      ∑ α ∈ (added (r+2) a b).filter (fun α => ∃ i : Fin (r+1), 0 < part α i.succ),
        -logFactor p ξ (part α) := by
  unfold colorInsertion
  rw [complexPressure_eq_old_atoms hab, complexPressure_eq_atom_sum]
  rw [← sum_filter_add_sum_filter_not (positiveAtoms r b) (fun α => degree α ≤ a),add_sub_cancel_left]
  simp only [positiveAtoms, added,filter_filter,not_le,and_comm]

private theorem atomPhase_diff_le (p : Fin (r+2) → ℂ) (φ : Fin (r+2) → ℝ) (ξ : ℂ)
    (α : Atom (r+2) b) (hsmall : exp (logAt α ξ.re (fun i => (p i).re)) ≤ 1/2) :
    ‖logFactor (move p φ) ξ (part α)-logFactor p ξ (part α)‖ ≤
      4*exp (logAt α ξ.re (fun i => (p i).re)) * (∑ i, (part α i:ℝ)*|φ i|) := by
  let x := ξ + ∑ i, (part α i:ℂ)*p i
  let y := ξ + ∑ i, (part α i:ℂ)*move p φ i
  let M := exp (logAt α ξ.re (fun i => (p i).re))
  have hx : ‖Complex.exp x‖ = M := by
    simp [x,M,Complex.norm_exp,logAt,Complex.re_sum,Complex.mul_re]
  have hy : ‖Complex.exp y‖ = M := by
    simp [y,M,Complex.norm_exp,logAt,Complex.re_sum,Complex.mul_re,move,phase]
  have hd : ‖y-x‖ ≤ ∑ i, (part α i:ℝ)*|φ i| := by
    have he : y-x = ∑ i, (part α i:ℂ)*(Complex.I*(φ i:ℂ)) := by
      simp only [x,y,move,phase,mul_add,sum_add_distrib]
      ring
    rw [he]
    refine (norm_sum_le _ _).trans_eq ?_
    simp only [norm_mul,Complex.norm_natCast,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,one_mul]
  have hl := log_one_sub_diff_le (hx.trans_le hsmall) (hy.trans_le hsmall)
  calc
    _ ≤ 2*(2*‖y-x‖*M) :=
      hl.trans (mul_le_mul_of_nonneg_left (LargeBox.exp_error hy.le hx.le) (by norm_num))
    _ ≤ 2*(2*(∑ i, (part α i:ℝ)*|φ i|)*M) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hd (by norm_num)) (exp_pos _).le) (by norm_num)
    _ = _ := by unfold M; ring

theorem colorInsertion_phase_le (hab : a ≤ b) (p : Fin (r+2) → ℂ)
    (φ : Fin (r+2) → ℝ) (ξ : ℂ)
    (hr : ∀ j : Fin (r+1), tailRatio (fun i => (p i).re) j < 1)
    (hhead : (p 0).re < 0)
    (hsmall : exp ξ.re*exp (p 0).re^(a+1) ≤ 1/2) :
    let v := fun i => (p i).re
    ‖colorInsertion a b (move p φ) ξ-colorInsertion a b p ξ‖ ≤
      4*shellGeomMass v a b ξ.re *
        ((b:ℝ)*|φ 0|+∑ j : Fin (r+1), tailRatio v j/(1-tailRatio v j)*|φ j.succ|) := by
  let v := fun i => (p i).re
  let S := (added (r+2) a b).filter (fun α => ∃ i : Fin (r+1), 0 < part α i.succ)
  have hb (α : Atom (r+2) b) (hα : α ∈ S) : exp (logAt α ξ.re v) ≤ 1/2 := by
    have hd : a+1 ≤ degree α := (mem_added α).mp (mem_filter.mp hα).1
    rw [logAt,exp_add]
    have hsp : (∑ i, (part α i:ℝ)*(p i).re) ≤ (degree α:ℝ)*(p 0).re := by
      unfold degree
      push_cast
      rw [sum_mul]
      apply sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      cases i using Fin.cases with
      | zero => exact le_rfl
      | succ j => apply exp_le_exp.mp; exact ((div_lt_one (exp_pos _)).mp (hr j)).le
    refine (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hsp) (exp_pos _).le).trans ?_
    rw [exp_nat_mul]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (exp_pos _).le
      (exp_le_one_iff.mpr hhead.le) hd) (exp_pos _).le).trans hsmall
  have hphase (α) (hα : α ∈ S) :
      ‖-logFactor (move p φ) ξ (part α) - -logFactor p ξ (part α)‖ ≤
        4*exp (logAt α ξ.re v)*(∑ i, (part α i:ℝ)*|φ i|) := by
    rw [show ∀ (x y : ℂ), -x- -y = -(x-y) from fun _ _ => by ring,norm_neg]
    exact atomPhase_diff_le p φ ξ α (hb α hα)
  rw [colorInsertion_eq_added hab,colorInsertion_eq_added hab,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum hphase).trans ?_)
  have hl : (∑ α ∈ S, 4*exp (logAt α ξ.re v)*(∑ i, (part α i:ℝ)*|φ i|)) ≤
      ∑ α ∈ added (r+2) a b, 4*exp (logAt α ξ.re v)*(∑ i, (part α i:ℝ)*|φ i|) :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun α _ _ =>
      mul_nonneg (by positivity) (sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)))
  refine hl.trans ?_
  simp only [mul_assoc (4:ℝ),← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  simp_rw [mul_sum]
  rw [sum_comm (s:=added (r+2) a b) (t:=univ),Fin.sum_univ_succ,mul_add,mul_sum]
  apply add_le_add
  · simp_rw [← mul_assoc,← sum_mul]
    exact (mul_le_mul_of_nonneg_right (shell_first_zero_geom_le hr a b) (abs_nonneg _))
  · apply sum_le_sum
    intro j _
    simp_rw [← mul_assoc,← sum_mul]
    exact (mul_le_mul_of_nonneg_right (shell_first_tail_geom_le hr a b j) (abs_nonneg _))

end
end Foulkes.FixedScale.Transition.EmptySign
