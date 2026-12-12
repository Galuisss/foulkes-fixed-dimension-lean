import Foulkes.FixedDimension
import Foulkes.Hermite

namespace Foulkes.Finite
noncomputable section
open MvPolynomial
open OAI.Problem346.FiniteCharacter

abbrev dropLast (r : ℕ) := killCompl (R:=ℤ) (Fin.castSucc_injective r)

private theorem last_not_in_range (r : ℕ) :
    Fin.last r ∉ Set.range (@Fin.castSucc r) := by
  rintro ⟨i,hi⟩
  exact Fin.castSucc_ne_last i hi

@[simp] theorem dropLast_X_last (r : ℕ) : dropLast r (X (Fin.last r)) = 0 := by
  simp [dropLast,killCompl]

@[simp] theorem dropLast_X_cast {r : ℕ} (i : Fin r) : dropLast r (X i.castSucc) = X i := by
  rw [← rename_X Fin.castSucc i]
  exact killCompl_rename_app (Fin.castSucc_injective r) _

theorem dropLast_hAdams (r i d : ℕ) :
    dropLast r (hAdams (r+1) (i+1) d) = hAdams r (i+1) d := by
  rw [hAdams_eq_completeWeight,hAdams_eq_completeWeight]
  change (dropLast r).toRingHom _ = _
  rw [completeWeight_map]
  unfold completeWeight completeSeries
  rw [Fin.prod_univ_castSucc]
  have h0 : weightGeom (0 : MvPolynomial (Fin r) ℤ) = 1 := by
    apply PowerSeries.ext
    intro n
    cases n <;> simp
  simp only [AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,map_pow,dropLast_X_cast,
    dropLast_X_last,zero_pow (Nat.succ_ne_zero _),h0,mul_one]

theorem dropLast_plethysmWeight (r d n : ℕ) :
    dropLast r (plethysmWeight (r+1) d n) = plethysmWeight r d n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp
    | succ n =>
      apply mul_left_cancel₀ (show (n : MvPolynomial (Fin r) ℤ)+1 ≠ 0 by
        exact_mod_cast n.succ_ne_zero)
      have h := congrArg (dropLast r) (plethysmWeight_newton (r+1) d n)
      simp only [map_mul,map_add,map_natCast,map_one,map_sum,dropLast_hAdams] at h
      rw [h,plethysmWeight_newton]
      exact Finset.sum_congr rfl fun i _ => congrArg (_ * ·) (ih (n-i) (by omega))

theorem dropLast_staircase (r : ℕ) :
    dropLast r (stripAlternant (weightStaircase (r+1))) =
      monomial (stripExponent (fun _ : Fin r => 1)) 1 * stripAlternant (weightStaircase r) := by
  let A := Matrix.of fun i j : Fin (r+1) =>
    (X j : MvPolynomial (Fin (r+1)) ℤ)^weightStaircase (r+1) i
  let B := Matrix.of fun i j : Fin r => (X j : MvPolynomial (Fin r) ℤ)^weightStaircase r i
  let T := (dropLast r).toRingHom.mapMatrix A
  have h0 (i : Fin r) : T i.castSucc (Fin.last r) = 0 := by
    change dropLast r ((X (Fin.last r))^(weightStaircase (r+1) i.castSucc)) = _
    rw [map_pow,dropLast_X_last,zero_pow]
    simp only [weightStaircase,Fin.val_castSucc]; omega
  have h1 : T (Fin.last r) (Fin.last r) = 1 := by
    change dropLast r (X (Fin.last r) ^ weightStaircase (r+1) (Fin.last r)) = _
    simp [weightStaircase]
  have hB : T.submatrix Fin.castSucc Fin.castSucc =
      Matrix.of fun i j : Fin r => X j * B i j := by
    ext i j : 1
    change dropLast r (X j.castSucc ^ weightStaircase (r+1) i.castSucc) =
      X j * X j ^ weightStaircase r i
    rw [map_pow,dropLast_X_cast,← pow_succ']
    congr 1
    simp only [weightStaircase,Fin.val_castSucc]; omega
  have hprod : (∏ i : Fin r, (X i : MvPolynomial (Fin r) ℤ)) =
      monomial (stripExponent (fun _ => 1)) 1 := by
    simp only [X,← monomial_sum_one]
    congr 2
    ext i
    simp [Finsupp.finsetSum_apply,Finsupp.single_apply]
  rw [stripAlternant_eq_det,stripAlternant_eq_det]
  change (dropLast r).toRingHom A.det = _ * B.det
  rw [RingHom.map_det]
  change T.det = _
  rw [Matrix.det_succ_column T (Fin.last r),Fin.sum_univ_castSucc]
  simp only [h0,mul_zero,zero_mul,Finset.sum_const_zero,zero_add,h1,Fin.succAbove_last,
    hB,Matrix.det_mul_row,hprod,Fin.val_last,← two_mul,pow_mul,neg_one_sq,one_pow,one_mul,mul_one]

/-- Appending a zero part leaves the actual Schur multiplicity unchanged. -/
theorem schur_drop_zero {r a b : ℕ} (l : Fin (r+1) → ℕ) (hl : l (Fin.last r) = 0) :
    schurMultiplicity a b l = schurMultiplicity a b (l ∘ Fin.castSucc) := by
  let v := stripExponent (fun i : Fin r => l i.castSucc + weightStaircase r i)
  let u := stripExponent (fun _ : Fin r => 1)
  have he : stripExponent (fun i => l i + weightStaircase (r+1) i) =
      Finsupp.mapDomain Fin.castSucc (u+v) := by
    ext i
    cases i using Fin.lastCases with
    | last =>
      rw [Finsupp.mapDomain_of_notMem_range _ _ (last_not_in_range r)]
      simp [hl,weightStaircase]
    | cast i =>
      rw [Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective r)]
      simp only [Finsupp.add_apply,u,v,stripExponent_apply,weightStaircase,Fin.val_castSucc]
      omega
  unfold schurMultiplicity alternantCoefficient
  rw [he,← coeff_killCompl (Fin.castSucc_injective r)]
  change (dropLast r (_ * _)).coeff (u+v) = _
  rw [map_mul,dropLast_plethysmWeight,dropLast_staircase, mul_left_comm, coeff_monomial_mul,one_mul]
  rfl

/-- Hermite reciprocity for a two-row partition in any ambient rank. -/
theorem schur_two_rows {r a b : ℕ} (l : Fin r → ℕ) (hr : 1 ≤ r)
    (hl : ∀ i : Fin r, 2 ≤ i.val → l i = 0) :
    schurMultiplicity a b l = schurMultiplicity b a l := by
  have two (v : Fin 2 → ℕ) : schurMultiplicity a b v = schurMultiplicity b a v := by
    unfold schurMultiplicity alternantCoefficient
    rw [hermite_reciprocity]
  induction r,hr using Nat.le_induction with
  | base =>
    have h := two (Fin.lastCases 0 l)
    rw [schur_drop_zero _ (Fin.lastCases_last),schur_drop_zero (a:=b) (b:=a) _ (Fin.lastCases_last)] at h
    simpa [Function.comp_def] using h
  | succ r hr ih =>
    rcases hr.eq_or_lt with he|he
    · subst r; exact two _
    rw [schur_drop_zero _ (hl _ he),schur_drop_zero (a:=b) (b:=a) _ (hl _ he)]
    exact ih _ (fun i hi => hl i.castSucc hi)

end
end Foulkes.Finite
