import Foulkes.Transition.CountTails

namespace Foulkes.FixedScale.Transition

open Finset Real Foulkes.Finite Foulkes.TailStability
open scoped BigOperators Classical
noncomputable section

def boundedTailEquiv (r d : ℕ) :
    InnerWeights (r+3) d ≃ FirstRowAlphabet (r+2) d where
  toFun α := by
    let k := ∑ i : Fin (r+2), α.val i.succ
    have h := (mem_piAntidiag.mp α.property).1
    rw [Fin.sum_univ_succ] at h
    exact ⟨⟨k,by dsimp [k]; omega⟩,⟨fun i => α.val i.succ,mem_piAntidiag.mpr ⟨rfl,by simp⟩⟩⟩
  invFun α := ⟨Fin.cons (d-α.1.val) α.2.val,by
    apply mem_piAntidiag.mpr
    refine ⟨?_,by simp⟩
    rw [Fin.sum_univ_succ,Fin.cons_zero]
    simp only [Fin.cons_succ]
    rw [(mem_piAntidiag.mp α.2.property).1]
    exact Nat.sub_add_cancel (Nat.le_of_lt_succ α.1.isLt)⟩
  left_inv α := by
    apply Subtype.ext
    funext i
    cases i using Fin.cases with
    | zero =>
        have h := (mem_piAntidiag.mp α.property).1
        rw [Fin.sum_univ_succ] at h
        change d-(∑ i : Fin (r+2), α.val i.succ) = α.val 0
        omega
    | succ i => rfl
  right_inv α := by
    obtain ⟨k,α⟩ := α
    have h := (mem_piAntidiag.mp α.property).1
    apply Sigma.ext
    · exact Fin.ext h
    · apply (Subtype.heq_iff_coe_eq (fun x => by
        change x ∈ univ.piAntidiag (∑ i, α.val i) ↔ x ∈ univ.piAntidiag k.val
        rw [h])).mpr
      rfl

/-- The full Euler pressure splits into the count-curve pressure and
the geometric progression of zero-color atoms. -/
theorem pressure_eq_counts {r : ℕ} (d : ℕ) (v : Fin (r+3) → ℝ) (hv : v 0 = 0) (ξ : ℝ) :
    discretePressure (exp ∘ v) d (exp ξ) =
      positiveCountPressure d (fun i => exp (v i.succ)) ξ +
        Color.mesh d 0 ξ (Color.tilt v) := by
  let F (i : FirstRowAlphabet (r+2) d) :=
    -log (1-exp ξ * ∏ k, exp (v k.succ)^i.2.val k)
  have htotal : discretePressure (exp ∘ v) d (exp ξ) = ∑ i, F i := by
    change discretePressure (fun j => exp (v j)) d (exp ξ) = _
    rw [discretePressure,LargeBox.sum_weight_eq (f:=fun z => -log (1-exp ξ*z))]
    apply Fintype.sum_equiv (boundedTailEquiv r d)
    intro α
    change -log (1-exp ξ*∏ i, exp (v i)^α.val i) =
      -log (1-exp ξ*∏ i : Fin (r+2), exp (v i.succ)^α.val i.succ)
    rw [Fin.prod_univ_succ,hv,exp_zero,one_pow,one_mul]
  rw [htotal,← Fintype.sum_subtype_add_sum_subtype CountCurve.positiveColor F]
  congr 1
  rw [Color.mesh,Fintype.sum_equiv (axisLetterEquiv r d) _
    (fun h => binaryPotential (ξ-Color.tilt v*(h.val:ℝ)))]
  · simpa only [Nat.sub_zero] using
      Fin.sum_univ_eq_sum_range (fun j : ℕ => binaryPotential (ξ-Color.tilt v*(j:ℝ))) (d+1)
  · intro i
    obtain ⟨h,rfl⟩ := (axisLetterEquiv r d).symm.surjective i
    have hweight :
        (∏ k, exp (v k.succ)^(((axisLetterEquiv r d).symm h).val.2.val k)) =
          exp (v (Fin.succ 0))^h.val := by
      rw [Fin.prod_univ_succ]
      change exp (v (Fin.succ 0))^h.val *
        (∏ k : Fin (r+1), exp (v k.succ.succ)^0) = _
      simp
    unfold F binaryPotential
    rw [hweight,Equiv.apply_symm_apply,← exp_nat_mul,← exp_add,Color.tilt,
      neg_mul,sub_neg_eq_add,mul_comm (h.val:ℝ)]

/-- The count contour exponent uses the positive-color shells
from exactly the same pressure as the active-count comparison. -/
theorem positiveCountPressure_increment {r a b : ℕ} (hab : a ≤ b)
    (v : Fin (r+3) → ℝ) (hv : v 0 = 0) (ξ : ℝ) :
    positiveCountPressure b (fun i => exp (v i.succ)) ξ -
      positiveCountPressure a (fun i => exp (v i.succ)) ξ =
    ∑ h ∈ Ico (a+1) (b+1),
      positiveColorShell (exp (v (Fin.succ 0))) (exp ξ) (colorRatios v) h := by
  have hm : Color.mesh b 0 ξ (Color.tilt v)-Color.mesh a 0 ξ (Color.tilt v) =
      ∑ h ∈ Ico (a+1) (b+1), axisShell (exp (v (Fin.succ 0))) (exp ξ) h := by
    simp only [Color.mesh,Nat.sub_zero,← sum_Ico_eq_sub _ (Nat.succ_le_succ hab)]
    apply sum_congr rfl
    intro i _
    rw [binaryPotential,axisShell,← exp_nat_mul,← exp_add,Color.tilt,
      neg_mul,sub_neg_eq_add,mul_comm (i:ℝ)]
  have h := pressure_degree_increment hab ξ v hv
  rw [pressure_eq_counts b v hv,pressure_eq_counts a v hv,sum_add_distrib,← hm] at h
  linarith only [h]

/-- Real insertion bound for the same two pressures that occur in the
count interpolation. -/
theorem actual_countInsertion_bound {r a b : ℕ} (hab : a ≤ b) (v : Fin (r+3) → ℝ)
    (hv : v 0 = 0) (hx : v (Fin.succ 0) < 0)
    (hq : ∀ i : Fin (r+1), v i.succ.succ < v (Fin.succ 0))
    {ξ s : ℝ} (hξ : ξ ≤ 0) (hs0 : 0 ≤ s) (hs : s < (a:ℝ)+1) :
    let w := v (Fin.succ 0)
    let x := exp w
    let z := exp ξ
    let q := colorRatios v
    (exp (w*((a:ℝ)-s+1))*(1-x^(b-a))/(1-x)) *
      (1-exp (w*s)-z*exp (w*s)*((∏ i, (1-q i)⁻¹)-1)/(1-z*x^(a+1))) ≤
    axisLogReal w a b s-axisLogReal w b a s -
      (positiveCountPressure b (fun i => exp (v i.succ)) ξ -
        positiveCountPressure a (fun i => exp (v i.succ)) ξ) := by
  dsimp only
  rw [positiveCountPressure_increment hab v hv]
  exact emptyCount_insertion_real_bound hx (exp_pos ξ).le (exp_le_one_iff.mpr hξ)
    (colorRatios v) (fun i => (exp_pos _).le) (fun i => exp_lt_one_iff.mpr (sub_neg.mpr (hq i))) hab hs0 hs

/-- Separation of the count and shell constants makes the actual
insertion strictly positive at the stationary real count. -/
theorem actual_countInsertion_pos {r a b : ℕ} (hab : a < b) (v : Fin (r+3) → ℝ)
    (hv : v 0 = 0) (hx : v (Fin.succ 0) < 0)
    (hq : ∀ i : Fin (r+1), v i.succ.succ < v (Fin.succ 0))
    {ξ s : ℝ} (hξ : ξ ≤ 0) (hs0 : 0 ≤ s) (hs : s < (a:ℝ)+1)
    (hsep : 1+exp ξ*((∏ i, (1-colorRatios v i)⁻¹)-1) /
        (1-exp ξ*exp (v (Fin.succ 0))^(a+1)) < exp (-(v (Fin.succ 0)*s))) :
    0 < axisLogReal (v (Fin.succ 0)) a b s-axisLogReal (v (Fin.succ 0)) b a s -
      (positiveCountPressure b (fun i => exp (v i.succ)) ξ -
        positiveCountPressure a (fun i => exp (v i.succ)) ξ) := by
  apply lt_of_lt_of_le _ (actual_countInsertion_bound hab.le v hv hx hq hξ hs0 hs)
  apply mul_pos
  · have hpow : exp (v (Fin.succ 0))^(b-a) < 1 :=
      pow_lt_one₀ (exp_pos _).le (exp_lt_one_iff.mpr hx) (by omega)
    exact div_pos (mul_pos (exp_pos _) (sub_pos.mpr hpow)) (sub_pos.mpr (exp_lt_one_iff.mpr hx))
  · have h := mul_lt_mul_of_pos_left hsep (exp_pos (v (Fin.succ 0)*s))
    rw [← exp_add,add_neg_cancel,exp_zero, mul_add,mul_one] at h
    rw [mul_div_assoc'] at h
    rw [mul_left_comm (exp (v (Fin.succ 0)*s)) (exp ξ), ← mul_assoc (exp ξ)] at h
    linarith only [h]

end
end Foulkes.FixedScale.Transition
