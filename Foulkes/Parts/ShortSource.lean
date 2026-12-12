import Foulkes.Parts.TargetShort

namespace Foulkes.FixedScale.Parts

open scoped BigOperators Classical
open Finset MvPolynomial Foulkes.Finite Foulkes.TailStability

noncomputable section

variable {t r : ℕ}

theorem minGrade_homogeneous {σ : Type*} {p : MvPolynomial σ ℤ} {d : ℕ}
    (h : p.IsHomogeneous d) : MinGrade Finsupp.degree d p :=
  fun _ he => h.coeff_eq_zero he.ne

theorem minGrade_X {σ : Type*} (i : σ) :
    MinGrade Finsupp.degree 1 (X i) := by
  change MinGrade Finsupp.degree 1 (monomial (Finsupp.single i 1) 1)
  simpa only [Finsupp.degree_single] using (MinGrade.monomial Finsupp.degree (Finsupp.single i 1) 1)

theorem plethysmWeight_one_outer (t n : ℕ) : plethysmWeight t n 1 = hAdams t 1 n := by
  have h := completeWeight_newton (innerWeight t n) 0
  simpa [plethysmWeight, completeWeight_zero, powerWeight_innerWeight] using h

private theorem ordinaryPartProduct_total_agree (t D N B : ℕ) (hN : D ≤ N) (hB : D ≤ B) :
    AgreeThrough Finsupp.degree D (ordinaryPartProduct t N B) (ordinaryPartProduct t D D) := by
  unfold ordinaryPartProduct
  have hc := geomProduct_size_agree (fun m => (monomial m 1 : P t)) hB
    (fun m hm => (MinGrade.monomial _ m 1).of_le (Nat.succ_le_of_lt hm)) N
  apply hc.trans
  apply AgreeThrough.prod
  intro m _
  exact (geomPrefix_agree_count _
    ((MinGrade.monomial Finsupp.degree m.val 1).of_le ((by decide : 1 ≤ 2).trans m.property.1))
    (le_rfl : D ≤ D) hN).symm

private theorem euler_firstRowPlethysm_agree (t D B d N : ℕ) (hd : 1 ≤ d)
    (hD : D ≤ d) (hN : D ≤ N) (hB : D ≤ B) :
    AgreeThrough Finsupp.degree D
      ((∏ i : Fin (t + 1), (1 - X i)) * firstRowPlethysm (t + 1) d N)
      (E (t + 1) B) := by
  rw [firstRowPlethysm_completePrefix]
  let W : P (t + 1) := ∏ i : Fin (t + 1), (1 - X i)
  let G : P (t + 1) := ∏ i : Fin (t + 1), geomPrefix N (X i)
  have hp := completePrefix_agree_geomProduct
    (fun m : PartIndex (t + 1) 1 d => (monomial m.val 1 : P (t + 1))) Finsupp.degree N
    (fun m => (MinGrade.monomial _ _ _).of_le m.property.1)
  have hsplit : (∏ m : PartIndex (t + 1) 1 d, geomPrefix N (monomial m.val 1)) =
      G * ordinaryPartProduct (t + 1) N d := by
    rw [← Equiv.prod_comp (separateSingletons (t := t + 1) hd) (fun m =>
      geomPrefix N (monomial m.val 1)), Fintype.prod_sum_type]
    rfl
  rw [hsplit] at hp
  have hc : AgreeThrough Finsupp.degree N (W * G) 1 := by
    have he := AgreeThrough.prod (univ : Finset (Fin (t + 1)))
      (fun i => (1 - X i) * geomPrefix N (X i)) (fun _ => 1)
      (fun i _ => geomPrefix_cancel N _ (minGrade_X i))
    simpa only [prod_mul_distrib, prod_const_one, W, G] using he
  have hr (p : P (t + 1)) : AgreeThrough Finsupp.degree N p p := fun _ _ => rfl
  have hh := (hr W).mul hp
  rw [← mul_assoc] at hh
  have hh' := hc.mul (hr (ordinaryPartProduct (t + 1) N d))
  rw [one_mul] at hh'
  exact ((hh.trans hh').mono hN).trans <|
    (ordinaryPartProduct_total_agree (t + 1) D N d hN hD).trans <|
    ((E_agree_ordinaryPartProduct (t + 1) B).mono hB |>.trans
      (ordinaryPartProduct_total_agree (t + 1) D B B hB hB)).symm

theorem radialRegrade_hAdams_one (t n : ℕ) :
    radialRegrade t (hAdams (t + 1) 1 n) =
      X 0 ^ n * completePrefix n (fun i : Fin t => X i.succ) := by
  rw [hAdams_eq_completeWeight]
  simp only [pow_one]
  change (radialRegrade t).toRingHom (completeWeight X n) = _
  rw [completeWeight_map]
  have hu : (fun i : Fin (t + 1) => (radialRegrade t).toRingHom (X i)) =
      fun i => X 0 * Fin.cons (α := fun _ => P (t + 1)) 1 (fun j : Fin t => X j.succ) i := by
    funext i
    cases i using Fin.cases <;> simp
  rw [hu, completeWeight_scale]
  congr 1
  unfold completePrefix
  conv_lhs => rw [completeWeight, completeSeries, Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  rw [mul_comm, PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [coeff_weightGeom, one_pow, mul_one, completeWeight, completeSeries]

/-- Only the first shell survives in the short-tail region, and its residual
polynomial can use the nonsingleton series without either finite cap. -/
theorem sourceShells_short_eq_first (x : Configuration r) (j : ℕ) (hj : x.a ≤ j)
    (hm : j < x.second) (hshort : 3 * (x.second - (j + 1) + x.tail) < x.a) :
    sourceShells x j = ((hAdams (r + 2) 1 (j + 1) * E (r + 2) x.tailSize *
      stripAlternant (weightStaircase (r + 2))).coeff
      (stripExponent (youngShifted (fun i => x.rows i.succ))) : ℤ) := by
  obtain ⟨hn, hD, hc, hd⟩ := smallTail_data x j hj hm hshort
  let n := j + 1
  let D := x.tailSize - n
  let δ := weightStaircase (r + 2)
  let e := stripExponent (youngShifted (fun i => x.rows i.succ))
  let W : P (r + 2) := ∏ i : Fin (r + 2), (1 - X i)
  let Δ := stripAlternant δ
  let H (i : ℕ) := plethysmWeight (r + 2) n (i + 1)
  let A (i : ℕ) := firstRowPlethysm (r + 2) j (x.a - (i + 1))
  change n ≤ x.tailSize at hn
  change D = _ at hD
  have he : e.degree = x.tailSize + ∑ i, δ i := by
    simp only [e, Finsupp.degree_eq_sum, stripExponent_apply, youngShifted, sum_add_distrib,
      Configuration.tailSize, δ]
  unfold sourceShells read
  apply congrArg (fun z : ℤ => (z : ℝ))
  change (W * (∑ i ∈ range x.a, H i * A i) * Δ).coeff e =
    (hAdams (r + 2) 1 n * E (r + 2) x.tailSize * Δ).coeff e
  rw [mul_sum, sum_mul, coeff_sum, sum_eq_single_of_mem 0 (mem_range.2
    (show 0 < x.a by have := x.a_ge_two; omega))]
  · have hzero : H 0 = hAdams (r + 2) 1 n := plethysmWeight_one_outer _ _
    rw [← hzero]
    have h₁ : W * (H 0 * A 0) * Δ = (W * A 0) * (H 0 * Δ) := by ring
    have h₂ : H 0 * E (r + 2) x.tailSize * Δ = E (r + 2) x.tailSize * (H 0 * Δ) := by ring
    rw [h₁, h₂]
    have hp : AgreeThrough Finsupp.degree D (W * A 0) (E (r + 2) x.tailSize) :=
      euler_firstRowPlethysm_agree (r + 1) D x.tailSize j (x.a - 1) (by omega)
        (by omega) (by omega) (Nat.sub_le _ _)
    have hh : MinGrade Finsupp.degree (n + ∑ i, δ i) (H 0 * Δ) := by
      have h := (minGrade_homogeneous (plethysmWeight_isHomogeneous (r + 2) n 1)).mul
        (minGrade_homogeneous (stripAlternant_isHomogeneous δ))
      simpa only [mul_one] using h
    exact (hp.mul_with_minGrade hh) (by rw [he]; omega)
  · intro i _ hi
    have hmin : MinGrade Finsupp.degree (n * (i + 1) + ∑ i, δ i)
        (W * (H i * A i) * Δ) := by
      have h := ((MinGrade.of_zero Finsupp.degree W).mul
        ((minGrade_homogeneous (plethysmWeight_isHomogeneous (r + 2) n (i + 1))).mul
          (MinGrade.of_zero Finsupp.degree (A i)))).mul
          (minGrade_homogeneous (stripAlternant_isHomogeneous δ))
      simpa only [zero_add, add_zero] using h
    apply hmin
    have hh := Nat.mul_le_mul_left n (show 2 ≤ i + 1 by omega)
    rw [mul_two] at hh
    rw [he]
    have hn' : x.a ≤ n := by dsimp [n]; omega
    have hsize : x.tailSize = n + D := by dsimp [D]; omega
    omega

theorem tailAlternant_homogeneous (t : ℕ) : (tailAlternant t).IsHomogeneous
    (∑ i : Fin t, weightStaircase t i) :=
  (IsHomogeneous.rename_isHomogeneous_iff (Fin.succ_injective t)).2
    (stripAlternant_isHomogeneous (weightStaircase t))

theorem radialRegrade_tailAlternant (t : ℕ) : radialRegrade t (tailAlternant t) =
    X 0 ^ (∑ i : Fin t, weightStaircase t i) * tailAlternant t := by
  have h : (firstOne t).comp (rename Fin.succ) = AlgHom.id ℤ (P t) := by
    apply algHom_ext
    intro i
    simp [firstOne]
  rw [radialRegrade_homogeneous (tailAlternant_homogeneous t)]
  congr 1
  apply congrArg (rename Fin.succ)
  change ((firstOne t).comp (rename Fin.succ)) _ = _
  rw [h]
  rfl

theorem coeff_mul_radial_pow (p : P (t + 1)) (m : Fin (t + 1) →₀ ℕ) (k : ℕ) :
    (p * X 0 ^ k).coeff (m + Finsupp.single 0 k) = p.coeff m := by
  change (p * ((monomial (Finsupp.single 0 1) 1 : P (t + 1)) ^ k)).coeff _ = _
  simp [monomial_pow, Finsupp.smul_single, coeff_mul_monomial]

theorem shiftTerm_regraded (x : Configuration r) (j : ℕ) (hm : j < x.second) :
    commonTerm x j = ((radialRegrade (r + 1) (E (r + 2) x.tailSize) *
      tailAlternant (r + 1)).coeff (shiftedReadExponent (j + 1) (fun i => x.rows i.succ)) : ℤ) := by
  let t := r + 1
  let ν : Fin t → ℕ := fun i => x.rows i.succ.succ
  let e := stripExponent (Fin.cons (x.second - (j + 1)) (youngShifted ν))
  let s := shiftedReadExponent (j + 1) (fun i => x.rows i.succ)
  let C := ∑ i : Fin t, weightStaircase t i
  have hshift : radialExponent t e = s + Finsupp.single 0 C := by
    have hsize : x.tailSize = x.second + x.tail := by
      rw [Configuration.tailSize, Fin.sum_univ_succ, Configuration.tail]
    ext i
    cases i using Fin.cases with
    | zero =>
      simp only [radialExponent_zero, Finsupp.degree_eq_sum]
      conv_lhs => rw [Fin.sum_univ_succ]
      rw [Finsupp.add_apply, Finsupp.single_eq_same]
      change x.second - (j + 1) + (∑ i : Fin t, youngShifted ν i) = x.tailSize - (j + 1) + C
      simp only [youngShifted, sum_add_distrib]
      change x.second - (j + 1) + (x.tail + C) = x.tailSize - (j + 1) + C
      omega
    | succ i =>
      simp only [radialExponent_succ, Finsupp.add_apply, Finsupp.single_eq_of_ne (Fin.succ_ne_zero i), add_zero]
      rfl
  unfold commonTerm shiftTerm
  apply congrArg (fun z : ℤ => (z : ℝ))
  change (E (t + 1) x.tailSize * tailAlternant t).coeff e = _
  rw [← coeff_radialRegrade, map_mul, radialRegrade_tailAlternant, hshift]
  change (_ * (X 0 ^ C * _)).coeff (s + Finsupp.single 0 C) = _
  rw [mul_comm (X 0 ^ C), ← mul_assoc, coeff_mul_radial_pow]

/-- In the short-tail region the source increment is exactly the common term. -/
theorem sourceShells_short_eq (x : Configuration r) (j : ℕ) (hj : x.a ≤ j)
    (hm : j < x.second) (hshort : 3 * (x.second - (j + 1) + x.tail) < x.a) :
    sourceShells x j = commonTerm x j := by
  rw [sourceShells_short_eq_first x j hj hm hshort, shiftTerm_regraded x j hm]
  apply congrArg (fun z : ℤ => (z : ℝ))
  let t := r + 1
  let n := j + 1
  let μ : Fin (t + 1) → ℕ := fun i => x.rows i.succ
  let A := ∑ i : Fin (t + 1), weightStaircase (t + 1) i
  let B := ∑ i : Fin t, weightStaircase t i
  let Q := radialRegrade t (E (t + 1) x.tailSize)
  let U := completePrefix n (fun i : Fin t => X i.succ)
  let s := shiftedReadExponent n μ
  obtain ⟨hn, _, hc, _⟩ := smallTail_data x j hj hm hshort
  change (hAdams (t + 1) 1 n * E (t + 1) x.tailSize * stripAlternant (weightStaircase (t + 1))).coeff
    (stripExponent (youngShifted μ)) = (Q * tailAlternant t).coeff s
  rw [← coeff_radialRegrade, map_mul, map_mul, radialRegrade_hAdams_one,
    radialRegrade_staircase, radialExponent_youngShifted μ hn]
  change ((X 0 ^ n * U) * Q * (X 0 ^ A * (tailEuler t * tailAlternant t))).coeff
    (s + Finsupp.single 0 (n + A)) = _
  rw [show (X 0 ^ n * U) * Q * (X 0 ^ A * (tailEuler t * tailAlternant t)) =
    (tailEuler t * U * (Q * tailAlternant t)) * X 0 ^ (n + A) by rw [pow_add]; ring,
    coeff_mul_radial_pow]
  have hU : AgreeThrough Finsupp.degree n (tailEuler t * U) 1 := by
    have hp := completePrefix_agree_geomProduct (fun i : Fin t => (X i.succ : P (t + 1)))
      Finsupp.degree n (fun i => minGrade_X i.succ)
    exact ((show AgreeThrough Finsupp.degree n (tailEuler t) (tailEuler t) from fun _ _ => rfl).mul hp).trans
      (tailEuler_cancel t n)
  have hmin : MinGrade Finsupp.degree B (Q * tailAlternant t) := by
    simpa only [zero_add] using (MinGrade.of_zero Finsupp.degree Q).mul
      (minGrade_homogeneous (tailAlternant_homogeneous t))
  have hs : s.degree ≤ n + B := by
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_succ]
    simp only [s, shiftedReadExponent, stripExponent_apply, Fin.cons_zero, Fin.cons_succ,
      youngShifted, sum_add_distrib]
    change (x.tailSize - n) + (x.tail + B) ≤ n + B
    rw [← add_assoc]
    exact Nat.add_le_add_right hc B
  simpa only [one_mul] using (hU.mul_with_minGrade hmin) hs

end
end Foulkes.FixedScale.Parts
