import Foulkes.FixedScale.BinaryHookSpecialization

open Foulkes.Finite MvPolynomial
open scoped BigOperators Real

namespace Foulkes.FixedScale

private theorem staircase_sum_eq_index_sum (s : ℕ) :
    (∑ i : Fin s, weightStaircase s i) = ∑ i : Fin s, i.val := by
  rw [← Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin s)) (weightStaircase s)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi := i.isLt
  simp only [Fin.revPerm_apply, weightStaircase, Fin.val_rev]
  omega

private theorem index_sum_succ (s : ℕ) :
    (∑ i : Fin (s+1), i.val) = (∑ i : Fin s, i.val)+s := by
  rw [Fin.sum_univ_castSucc]
  simp

private theorem strictMono_ge_index {s : ℕ} {l : Fin s → ℕ} (hl : StrictMono l) (i : Fin s) :
    i.val ≤ l i := by
  have hrev : StrictAnti (l ∘ Fin.rev) := fun _ _ hij ↦ hl (Fin.rev_strictAnti hij)
  have h := strictAnti_ge_weightStaircase hrev i.rev
  have hi := i.isLt
  simp only [Function.comp_apply, Fin.rev_rev, weightStaircase, Fin.val_rev] at h
  omega

private theorem alternantBranchPower_degree {s : ℕ} {l : Fin (s+1) → ℕ}
    (hl : StrictMono l) (k : ∀ i, Fin (alternantGap l i)) :
    alternantBranchPower l k +
      ((∑ i, alternantInterlace l k i) - ∑ i : Fin s, i.val) =
        (∑ i, l i) - ∑ i : Fin (s+1), i.val := by
  have hsum : (∑ i, (alternantGap l i - 1 - (k i).val)) +
      (∑ i, alternantInterlace l k i) + s = ∑ i : Fin s, l i.succ := by
    have hline (i : Fin s) :
        (alternantGap l i-1-(k i).val) + alternantInterlace l k i + 1 = l i.succ := by
      have h := (k i).isLt
      have hstep : l i.castSucc < l i.succ := hl Fin.castSucc_lt_succ
      unfold alternantGap at h
      unfold alternantGap alternantInterlace
      omega
    have h := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ ↦ hline i)
    simpa only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_id, mul_one] using h
  have hchild : (∑ i : Fin s, i.val) ≤ ∑ i, alternantInterlace l k i :=
    Finset.sum_le_sum fun i _ ↦ strictMono_ge_index (alternantInterlace_strictMono hl k) i
  rw [Fin.sum_univ_succ (fun i ↦ l i), index_sum_succ]
  unfold alternantBranchPower
  omega

theorem schurBranchValue_isHomogeneous {σ : Type*} {s D : ℕ} {l : Fin s → ℕ}
    (hl : StrictMono l) (w : Fin s → MvPolynomial σ ℤ) (hw : ∀ i, (w i).IsHomogeneous D) :
    (schurBranchValue s l w).IsHomogeneous (D*((∑ i, l i)-∑ i : Fin s, i.val)) := by
  induction s with
  | zero => simpa only [schurBranchValue, Finset.univ_eq_empty, Finset.sum_empty, Nat.sub_zero,
      mul_zero, map_one]
      using (isHomogeneous_C σ (1 : ℤ))
  | succ s ih =>
    rw [schurBranchValue]
    apply IsHomogeneous.sum
    intro k _
    have h := ((hw 0).pow (alternantBranchPower l k)).mul
      (ih (alternantInterlace_strictMono hl k) (Fin.tail w) (fun i ↦ hw i.succ))
    rw [← Nat.mul_add, alternantBranchPower_degree hl k] at h
    exact h

noncomputable def binaryColorHeadAlphabet (d v : ℕ) (i : Fin (d-v+1)) :
    MvPolynomial (Fin 2) ℤ :=
  X 0^(d-v-i.val)*X 1^i.val

theorem binaryColorHeadAlphabet_isHomogeneous (d v : ℕ) (i : Fin (d-v+1)) :
    (binaryColorHeadAlphabet d v i).IsHomogeneous (d-v) := by
  have hi : i.val ≤ d-v := Nat.le_of_lt_succ i.isLt
  have h := ((isHomogeneous_X ℤ (0 : Fin 2)).pow (d-v-i.val)).mul
    ((isHomogeneous_X ℤ (1 : Fin 2)).pow i.val)
  simpa only [binaryColorHeadAlphabet, one_mul,Nat.sub_add_cancel hi] using h

theorem eval_binaryColorHeadAlphabet {d v : ℕ} (x : Fin 2 → ℂ) (hx : x 0 ≠ 0)
    (i : Fin (d-v+1)) :
    (binaryColorHeadAlphabet d v i).eval₂ (Int.castRingHom ℂ) x =
      (x 0)^(d-v)*(x 1/x 0)^i.val := by
  have hi : i.val ≤ d-v := Nat.le_of_lt_succ i.isLt
  simp only [binaryColorHeadAlphabet, eval₂_mul, eval₂_pow, eval₂_X, div_pow]
  have hsum : (x 0)^(d-v) = (x 0)^(d-v-i.val)*(x 0)^i.val := by
    rw [← pow_add, Nat.sub_add_cancel hi]
  rw [hsum]
  field_simp

noncomputable def binaryGroupedHeadPolynomial {d : ℕ}
    (m : Fin (d+1) → ℕ) (l : binaryPositiveColorExponents d) :
    MvPolynomial (Fin 2) ℤ :=
  plethysmWeight 2 d (m 0) * ∏ v : Fin d,
    schurBranchValue (d-v.succ.val+1) (l v ∘ Fin.rev) (binaryColorHeadAlphabet d v.succ.val)

theorem eval_binaryGroupedHeadPolynomial {d : ℕ}
    (m : Fin (d+1) → ℕ) (l : binaryPositiveColorExponents d) (x : Fin 2 → ℂ) (hx : x 0 ≠ 0) :
    (binaryGroupedHeadPolynomial m l).eval₂ (Int.castRingHom ℂ) x =
      binaryGroupedHeadFactor x m l := by
  unfold binaryGroupedHeadPolynomial
  change MvPolynomial.eval₂Hom (Int.castRingHom ℂ) x (_*∏ _, _) = _
  rw [map_mul, map_prod]
  change (plethysmWeight 2 d (m 0)).eval₂ (Int.castRingHom ℂ) x * _ = _
  rw [eval_plethysmWeight_eq_complex_completeWeight]
  unfold binaryGroupedHeadFactor
  congr 1
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  rw [schurBranchValue_map]
  congr 1
  exact funext (eval_binaryColorHeadAlphabet x hx)

set_option maxHeartbeats 800000 in
theorem binaryGroupedHeadPolynomial_isHomogeneous {d n : ℕ}
    {m : Fin (d+1) → ℕ} (hm : m ∈ Finset.piAntidiag Finset.univ n)
    {l : binaryPositiveColorExponents d} (hl : l ∈ binaryCauchyShapes m) :
    (binaryGroupedHeadPolynomial m l).IsHomogeneous (d*n-∑ v, v.val*m v) := by
  unfold binaryGroupedHeadPolynomial
  have hp (v : Fin d) :
      (schurBranchValue (d-v.succ.val+1) (l v ∘ Fin.rev)
        (binaryColorHeadAlphabet d v.succ.val)).IsHomogeneous ((d-v.succ.val)*m v.succ) := by
    have hv := Fintype.mem_piFinset.mp hl v
    have hv' := Finset.mem_filter.mp hv
    have hsum := (Finset.mem_piAntidiag.mp hv'.1).1
    have hmono : StrictMono (l v ∘ Fin.rev) := fun _ _ hij ↦ hv'.2 (Fin.rev_strictAnti hij)
    have h := schurBranchValue_isHomogeneous hmono (binaryColorHeadAlphabet d v.succ.val)
      (binaryColorHeadAlphabet_isHomogeneous d v.succ.val)
    have hrev : (∑ i, (l v ∘ Fin.rev) i) = ∑ i, l v i :=
      Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin (d-v.succ.val+1))) (l v)
    rw [hrev, ← staircase_sum_eq_index_sum, hsum, Nat.add_sub_cancel] at h
    exact h
  have h := (plethysmWeight_isHomogeneous 2 d (m 0)).mul
    (IsHomogeneous.prod Finset.univ (fun v ↦ schurBranchValue (d-v.succ.val+1)
      (l v ∘ Fin.rev) (binaryColorHeadAlphabet d v.succ.val)) _ (fun v _ ↦ hp v))
  have hdeg : d*m 0+(∑ v : Fin d, (d-v.succ.val)*m v.succ) = d*n-∑ v, v.val*m v := by
    have hsum : ∑ v, m v = n := (Finset.mem_piAntidiag.mp hm).1
    have hterm (v : Fin (d+1)) : (d-v.val)*m v+v.val*m v = d*m v := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt_succ v.isLt)]
    have he := Finset.sum_congr (s₁ := Finset.univ) rfl (fun v _ ↦ hterm v)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum] at he
    rw [Fin.sum_univ_succ (fun v ↦ (d-v.val)*m v)] at he
    simp only [Fin.val_zero, Nat.sub_zero] at he
    omega
  rwa [hdeg] at h

private theorem binary_tail_empty_coefficient (x : Fin 2 → ℂ) (p : MvPolynomial (Fin 2) ℤ)
    (tail : Fin 0 →₀ ℕ) :
    (binaryTailSpecialize (r := 0) x p).coeff tail = p.eval₂ (Int.castRingHom ℂ) x := by
  let y : Fin 0 → ℂ := fun i ↦ Fin.elim0 i
  have hxy : binaryCoordinateJoin x y = x := by
    funext i
    fin_cases i <;> rfl
  have he := eval_binaryTailSpecialize x y p
  rw [hxy] at he
  have ht : tail = 0 := Subsingleton.elim _ _
  rw [ht, ← he, (binaryTailSpecialize (r := 0) x p).eq_C_of_isEmpty]
  simp

noncomputable def binaryGroupedWeylPolynomial {d : ℕ}
    (m : Fin (d+1) → ℕ) (l : binaryPositiveColorExponents d) :
    MvPolynomial (Fin 2) ℤ :=
  (X 0-X 1)*binaryGroupedHeadPolynomial m l

/-- Each genuine grouped contour integral is an integer coefficient of
its binary Weyl polynomial, establishing contour independence term by term. -/
theorem binaryGroupedContourIntegral_eq_coefficient {d n : ℕ}
    {m : Fin (d+1) → ℕ} (hm : m ∈ Finset.piAntidiag Finset.univ n)
    {l : binaryPositiveColorExponents d} (hl : l ∈ binaryCauchyShapes m)
    (A B : ℕ) (hAB : A+B = (d*n-∑ v, v.val*m v)+1) (β : ℝ) :
    binaryGroupedContourIntegral m l (((A : ℝ)-B)/2) β =
      ((binaryGroupedWeylPolynomial m l).coeff
        (stripExponent (Fin.cons A (fun _ : Fin 1 ↦ B))) : ℂ) := by
  let p := binaryGroupedWeylPolynomial m l
  let k := stripExponent (Fin.cons A (fun _ : Fin 1 ↦ B))
  have hp : p.IsHomogeneous ((d*n-∑ v, v.val*m v)+1) := by
    unfold p binaryGroupedWeylPolynomial
    rw [Nat.add_comm]
    exact ((isHomogeneous_X ℤ _).sub (isHomogeneous_X ℤ _)).mul (binaryGroupedHeadPolynomial_isHomogeneous hm hl)
  have hk : k.degree = (d*n-∑ v, v.val*m v)+1 := by
    simp only [k,Finsupp.degree_eq_sum,stripExponent_apply]
    change (∑ i : Fin 2, (Fin.cons A (fun _ : Fin 1 ↦ B)) i) = _
    rw [Fin.sum_univ_succ]
    simpa only [Fin.cons_zero, Fin.cons_succ, Fin.sum_univ_one] using hAB
  have hf : binaryHeadFrequency (r := 0) k = ((A : ℝ)-B)/2 := rfl
  have he := homogeneousCoeff_eq_binary_one_angle (r := 0) hp k hk β
  rw [hf] at he
  rw [he]
  unfold binaryGroupedContourIntegral binaryContourIntegral
  congr 1
  apply intervalIntegral.integral_congr
  intro θ _
  dsimp only [p]
  rw [binary_tail_empty_coefficient]
  unfold binaryGroupedContourIntegrand
  rw [binaryGroupedWeylPolynomial, eval₂_mul, eval₂_sub, eval₂_X, eval₂_X,
    eval_binaryGroupedHeadPolynomial m l _ (binaryHeadOnContour_ne_zero β θ 0)]
  rw [binaryHeadOnContour_eq_exp]
  let z := binaryVerticalPoint β θ
  change 2*Complex.sinh (z/2)*_ * _ = (Complex.exp (z/2)-Complex.exp (-z/2))*_ * _
  rw [show 2*Complex.sinh (z/2)=Complex.exp (z/2)-Complex.exp (-z/2) by
    unfold Complex.sinh; ring]

theorem binaryGroupedContourIntegral_independent_of_tilt {r d n : ℕ}
    (shape : Fin (r+2) → ℕ) (hsize : (∑ h, shape h) = d*n)
    {m : Fin (d+1) → ℕ} (hm : m ∈ Finset.piAntidiag Finset.univ n)
    {l : binaryPositiveColorExponents d} (hl : l ∈ binaryCauchyShapes m)
    (i j : ℕ) (hij : (∑ v, v.val*m v)+i+j = ∑ h : Fin r, shape h.succ.succ) (β γ : ℝ) :
    binaryGroupedContourIntegral m l (binaryShiftedFrequency (binarySchurFrequency shape) i j) β =
      binaryGroupedContourIntegral m l (binaryShiftedFrequency (binarySchurFrequency shape) i j) γ := by
  let A := shape 0+1+i
  let B := shape binarySecond+j
  have hAB : A+B = (d*n-∑ v, v.val*m v)+1 := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at hsize
    dsimp only [A,B,binarySecond]
    omega
  have hu : binaryShiftedFrequency (binarySchurFrequency shape) i j = ((A : ℝ)-B)/2 := by
    unfold binaryShiftedFrequency binarySchurFrequency
    push_cast [A,B]
    ring
  rw [hu,binaryGroupedContourIntegral_eq_coefficient hm hl A B hAB β,
    binaryGroupedContourIntegral_eq_coefficient hm hl A B hAB γ]

end Foulkes.FixedScale
