import Foulkes.FixedScale.CauchyAlternant
import Foulkes.FixedScale.BinaryQBinomial
import Foulkes.Finite.YoungOrthogonality

open Foulkes.Finite MvPolynomial

namespace Foulkes.FixedScale

noncomputable def cauchyPairPolynomial {R κ : Type*} [CommRing R] [Fintype κ] (r n : ℕ) (y : κ → R) :
    MvPolynomial (Fin r) R :=
  completeWeight (fun a : Fin r × κ ↦ X a.1 * C (y a.2)) n

private theorem completeWeight_scale_ring {R A : Type*} [CommRing R] [Fintype A] (w : A → R)
    (t : R) (n : ℕ) :
    completeWeight (fun i ↦ t * w i) n = t^n * completeWeight w n := by
  classical
  simp only [completeWeight_eq_sum_piAntidiag, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, (Finset.mem_piAntidiag.mp hm).1]

theorem cauchyPairPolynomial_eq_monomial_sum {R κ : Type*} [CommRing R] [Fintype κ] (r n : ℕ) (y : κ → R) :
    cauchyPairPolynomial r n y =
      ∑ m ∈ Finset.piAntidiag (Finset.univ : Finset (Fin r)) n,
        monomial (stripExponent m) (∏ i, completeWeight y (m i)) := by
  unfold cauchyPairPolynomial
  rw [← completeWeight_equiv (Equiv.sigmaEquivProd (Fin r) κ)]
  change completeWeight (fun a : Σ _ : Fin r, κ ↦ X a.1 * C (y a.2)) n = _
  rw [completeWeight_sigma]
  apply Finset.sum_congr rfl
  intro m _
  have he (i : Fin r) :
      completeWeight (fun a : κ ↦ (X i : MvPolynomial (Fin r) R) * C (y a)) (m i) =
        X i ^ m i * C (completeWeight y (m i)) := by
    rw [completeWeight_scale_ring, ← completeWeight_map]
  simp_rw [he]
  rw [Finset.prod_mul_distrib, ← map_prod, MvPolynomial.prod_X_pow]
  have h : Finsupp.indicator Finset.univ (fun i _ ↦ m i) = stripExponent m := by
    ext i
    simp
  rw [h, mul_comm, MvPolynomial.C_mul_monomial, mul_one]

theorem coeff_cauchyPairPolynomial {R κ : Type*} [CommRing R] [Fintype κ] {r : ℕ} (n : ℕ) (y : κ → R)
    (l : Fin r → ℕ) :
    (cauchyPairPolynomial r n y).coeff (stripExponent l) =
      if (∑ i, l i) = n then ∏ i, completeWeight y (l i) else 0 := by
  classical
  rw [cauchyPairPolynomial_eq_monomial_sum, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial, stripExponent_inj]
  by_cases h : (∑ i, l i) = n
  · have hm : l ∈ Finset.piAntidiag (Finset.univ : Finset (Fin r)) n := by simp [h]
    rw [ite_eq_left h, Finset.sum_eq_single_of_mem l hm]
    · simp
    · intro m _ hm'
      exact ite_eq_right hm'
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro m hm
    by_cases he : l = m
    · subst m
      exact (h (Finset.mem_piAntidiag.mp hm).1).elim
    · exact ite_eq_right (Ne.symm he)

theorem cauchyPairPolynomial_isSymmetric {κ : Type*} [Fintype κ] (r n : ℕ) (y : κ → ℂ) :
    (cauchyPairPolynomial r n y).IsSymmetric := by
  intro σ
  unfold cauchyPairPolynomial
  let w (a : Fin r × κ) : MvPolynomial (Fin r) ℂ := X a.1 * C (y a.2)
  change (MvPolynomial.rename σ).toRingHom (completeWeight w n) = completeWeight w n
  rw [completeWeight_map]
  have he (a : Fin r × κ) : (MvPolynomial.rename σ).toRingHom (w a) =
      w ((Equiv.prodCongr σ (Equiv.refl κ)) a) := by
    change MvPolynomial.rename σ (X a.1 * C (y a.2)) = X (σ a.1) * C (y a.2)
    rw [map_mul, rename_X, rename_C]
  simp_rw [he]
  exact completeWeight_equiv (Equiv.prodCongr σ (Equiv.refl κ)) w n

theorem cauchyPairPolynomial_homogeneous {κ : Type*} [Fintype κ] (r n : ℕ) (y : κ → ℂ) :
    (cauchyPairPolynomial r n y).IsHomogeneous n := by
  classical
  rw [cauchyPairPolynomial_eq_monomial_sum]
  apply IsHomogeneous.sum
  intro m hm
  apply isHomogeneous_monomial
  simpa [Finsupp.degree_eq_sum] using (Finset.mem_piAntidiag.mp hm).1

/-- Jacobi–Trudi in decreasing shifted coordinates. The conditional
encodes the complete function of negative degree as zero. -/
noncomputable def rectangularCauchyCoefficient {R κ : Type*} [CommRing R] [Fintype κ] {r : ℕ}
    (y : κ → R) (l : Fin r → ℕ) : R :=
  (Matrix.of fun j i : Fin r ↦ if weightStaircase r j ≤ l i then
    completeWeight y (l i - weightStaircase r j) else 0).det

theorem coeff_cauchyPairAlternant_rectangular_ring {R κ : Type*} [CommRing R]
    [Fintype κ] {r n : ℕ}
    (y : κ → R) (l : Fin r → ℕ) (hdeg : (∑ i, l i) = n + ∑ i, weightStaircase r i) :
    (cauchyPairPolynomial r n y * MvPolynomial.map (Int.castRingHom R)
      (stripAlternant (weightStaircase r))).coeff (stripExponent l) =
      rectangularCauchyCoefficient y l := by
  classical
  unfold stripAlternant rectangularCauchyCoefficient
  rw [Matrix.det_apply']
  simp only [map_sum, MvPolynomial.map_monomial, Finset.mul_sum, MvPolynomial.coeff_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [MvPolynomial.coeff_mul_monomial']
  have he :
      stripExponent (fun i => weightStaircase r (σ i)) ≤ stripExponent l ↔
        ∀ i, weightStaircase r (σ i) ≤ l i := by
    change (∀ i, stripExponent _ i ≤ stripExponent l i) ↔ _
    simp
  simp only [Matrix.of_apply]
  by_cases h : ∀ i, weightStaircase r (σ i) ≤ l i
  · rw [ite_eq_left (he.mpr h)]
    have he' : stripExponent l - stripExponent (fun i => weightStaircase r (σ i)) =
        stripExponent (fun i ↦ l i - weightStaircase r (σ i)) := by ext i; simp
    have hsum : (∑ i, (l i - weightStaircase r (σ i))) = n := by
      have he' (i : Fin r) : l i - weightStaircase r (σ i) + weightStaircase r (σ i) = l i :=
        Nat.sub_add_cancel (h i)
      have h := congrArg (fun f : Fin r → ℕ ↦ ∑ i, f i) (funext he')
      have hs : (∑ i, weightStaircase r (σ i)) = ∑ i, weightStaircase r i :=
        Equiv.sum_comp (σ : Fin r ≃ Fin r) (weightStaircase r)
      rw [Finset.sum_add_distrib, hs, hdeg] at h
      omega
    rw [he', coeff_cauchyPairPolynomial, ite_eq_left hsum]
    simp [h, mul_comm]
  · rw [ite_eq_right (fun hh ↦ h (he.mp hh))]
    have hex : ∃ i, ¬weightStaircase r (σ i) ≤ l i := not_forall.mp h
    obtain ⟨i,hi⟩ := hex
    have hz : (∏ j, if weightStaircase r (σ j) ≤ l j then
        completeWeight y (l j - weightStaircase r (σ j)) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
    rw [hz, mul_zero]

theorem coeff_cauchyPairAlternant_rectangular {κ : Type*} [Fintype κ] {r n : ℕ}
    (y : κ → ℂ) (l : Fin r → ℕ) (hdeg : (∑ i, l i) = n + ∑ i, weightStaircase r i) :
    (cauchyPairPolynomial r n y * complexAlternant (weightStaircase r)).coeff (stripExponent l) =
      rectangularCauchyCoefficient y l :=
  coeff_cauchyPairAlternant_rectangular_ring y l hdeg

/-- Rectangular Cauchy expansion with one Weyl denominator cleared. This
form works without equal alphabet sizes or noncoincident variables. -/
theorem cauchyPairAlternant_eq_sum {κ : Type*} [Fintype κ] (r n : ℕ) (y : κ → ℂ) :
    cauchyPairPolynomial r n y * complexAlternant (weightStaircase r) =
      ∑ l ∈ StrictExponents r (n + ∑ i, weightStaircase r i),
        C (rectangularCauchyCoefficient y l) * complexAlternant l := by
  have hh := (cauchyPairPolynomial_homogeneous r n y).mul
    ((stripAlternant_isHomogeneous (weightStaircase r)).map (Int.castRingHom ℂ))
  change (cauchyPairPolynomial r n y * complexAlternant (weightStaircase r)).IsHomogeneous _ at hh
  have hsym := cauchyPairPolynomial_isSymmetric r n y
  have ha (σ : Equiv.Perm (Fin r)) :
      rename σ (cauchyPairPolynomial r n y * complexAlternant (weightStaircase r)) =
        C ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          (cauchyPairPolynomial r n y * complexAlternant (weightStaircase r)) := by
    rw [map_mul, hsym σ, rename_complexAlternant]
    ring
  rw [homogeneous_alternant_expansion hh ha]
  apply Finset.sum_congr rfl
  intro l hl
  rw [coeff_cauchyPairAlternant_rectangular y l (Finset.mem_piAntidiag.mp (Finset.mem_filter.mp hl).1).1]

theorem eval_cauchyPairPolynomial {κ : Type*} [Fintype κ] {r n : ℕ}
    (x : Fin r → ℂ) (y : κ → ℂ) :
    (cauchyPairPolynomial r n y).eval x = completeWeight (fun p : Fin r × κ ↦ x p.1 * y p.2) n := by
  unfold cauchyPairPolynomial
  rw [completeWeight_map]
  congr 1
  funext p
  simp

theorem rectangularCauchy_completeWeight {κ : Type*} [Fintype κ] {r n : ℕ}
    (x : Fin r → ℂ) (y : κ → ℂ) (hx : (complexAlternant (weightStaircase r)).eval x ≠ 0) :
    completeWeight (fun p : Fin r × κ ↦ x p.1 * y p.2) n =
      ∑ l ∈ StrictExponents r (n + ∑ i, weightStaircase r i),
        rectangularCauchyCoefficient y l *
          ((complexAlternant l).eval x / (complexAlternant (weightStaircase r)).eval x) := by
  have h := congrArg (MvPolynomial.eval x) (cauchyPairAlternant_eq_sum r n y)
  simp only [map_mul, map_sum, eval_C, eval_cauchyPairPolynomial] at h
  simp_rw [← mul_div_assoc]
  rw [← Finset.sum_div]
  exact (eq_div_iff hx).2 h


/-- The bialternant numerator at a geometric progression is an ordinary
Vandermonde in the shifted exponents. -/
theorem eval_complexAlternant_geometric {r : ℕ} (l : Fin r → ℕ) (u q : ℂ) :
    (complexAlternant l).eval (fun i ↦ u * q^i.val) =
      u^(∑ i, l i) * ∏ i : Fin r, ∏ j ∈ Finset.Ioi i, (q^(l j) - q^(l i)) := by
  unfold complexAlternant
  rw [← MvPolynomial.eval₂_eq_eval_map, stripAlternant_eq_det]
  change MvPolynomial.eval₂Hom (Int.castRingHom ℂ) (fun (i : Fin r) ↦ u * q^i.val)
    (Matrix.det _) = _
  rw [RingHom.map_det]
  have hM : ((MvPolynomial.eval₂Hom (Int.castRingHom ℂ) (fun (i : Fin r) ↦ u * q^i.val)).mapMatrix
      (Matrix.of (fun k h ↦ (X h : MvPolynomial (Fin r) ℤ)^l k))) =
      Matrix.diagonal (fun i ↦ u^l i) * Matrix.vandermonde (fun i ↦ q^l i) := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, map_pow,
      MvPolynomial.eval₂Hom_X', Matrix.diagonal_mul, Matrix.vandermonde_apply, mul_pow]
    rw [← pow_mul, ← pow_mul, Nat.mul_comm j.val (l i)]
  rw [hM, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_vandermonde, Finset.prod_pow_eq_pow_sum]

/-- True color factors admit a rectangular Cauchy expansion in
Jacobi–Trudi coefficients on the tail alphabet. -/
theorem binaryColor_completeWeight_eq_rectangularCauchy {r d n : ℕ}
    (x : Fin 2 → ℂ) (y : Fin r → ℂ) (v : Fin (d+1)) (hx : x 0 ≠ 0)
    (hden : (complexAlternant (weightStaircase (d-v.val+1))).eval
      (fun i ↦ (x 0)^(d-v.val) * ((x 1)/(x 0))^i.val) ≠ 0) :
    completeWeight (binaryColorWeight x y v) n =
      ∑ l ∈ StrictExponents (d-v.val+1) (n+∑ i, weightStaircase (d-v.val+1) i),
        rectangularCauchyCoefficient (complexInnerWeight (d := v.val) y) l *
          ((complexAlternant l).eval (fun i ↦ (x 0)^(d-v.val) * ((x 1)/(x 0))^i.val) /
            (complexAlternant (weightStaircase (d-v.val+1))).eval
              (fun i ↦ (x 0)^(d-v.val) * ((x 1)/(x 0))^i.val)) := by
  rw [← completeWeight_equiv (Equiv.prodCongr (binaryDegreeEquiv (d-v.val)).symm (Equiv.refl _))]
  have he : (Fin.cons (x 0) (fun _ : Fin 1 ↦ x 1)) = x := by funext i; fin_cases i <;> rfl
  have h (p : Fin (d-v.val+1) × InnerWeights r v.val) :
      binaryColorWeight x y v
        ((Equiv.prodCongr (binaryDegreeEquiv (d-v.val)).symm (Equiv.refl _)) p) =
        ((x 0)^(d-v.val) * (x 1 / x 0)^p.1.val) * complexInnerWeight y p.2 := by
    change complexInnerWeight x ((binaryDegreeEquiv (d-v.val)).symm p.1) *
      complexInnerWeight y p.2 = _
    have hh := complexInnerWeight_binaryDegree (x := x 0) (y := x 1) hx (d-v.val) p.1
    rw [he] at hh
    rw [hh]
  simp_rw [h]
  exact rectangularCauchy_completeWeight (r := d-v.val+1) (n := n)
    (fun i ↦ (x 0)^(d-v.val) * (x 1 / x 0)^i.val)
    (complexInnerWeight (d := v.val) y) hden


/-- Padding a partition by a zero row does not change its tail
Jacobi–Trudi coefficient. -/
theorem rectangularCauchyCoefficient_snoc_zero {κ : Type*} [Fintype κ] {r : ℕ}
    (y : κ → ℂ) (l : Fin r → ℕ) :
    rectangularCauchyCoefficient y (Fin.snoc (fun i ↦ l i + 1) 0) =
      rectangularCauchyCoefficient y l := by
  classical
  let L : Fin (r+1) → ℕ := Fin.snoc (fun i ↦ l i + 1) 0
  let A : Matrix (Fin (r+1)) (Fin (r+1)) ℂ :=
    Matrix.of fun j i ↦ if weightStaircase (r+1) j ≤ L i then
      completeWeight y (L i - weightStaircase (r+1) j) else 0
  change A.det = _
  have he (i : Fin r) : weightStaircase (r+1) i.castSucc = weightStaircase r i + 1 := by
    simp only [weightStaircase, Fin.val_castSucc]
    have := i.isLt
    omega
  have hlast : A (Fin.last r) (Fin.last r) = 1 := by
    simp [A,L,weightStaircase]
  have hlast' (i : Fin (r+1)) (hi : i ≠ Fin.last r) : A i (Fin.last r) = 0 := by
    have hv : i.val < r := by
      have hi' := i.isLt
      have hnot : i.val ≠ r := fun h ↦ hi (Fin.ext h)
      omega
    have hd : 0 < weightStaircase (r+1) i := by unfold weightStaircase; omega
    simp [A,L,not_le_of_gt hd]
  have hcut : A.submatrix (Fin.last r).succAbove (Fin.last r).succAbove =
      Matrix.of (fun j i : Fin r ↦ if weightStaircase r j ≤ l i then
        completeWeight y (l i - weightStaircase r j) else 0) := by
    ext j i
    simp [A,L,Matrix.submatrix_apply,he]
  rw [Matrix.det_succ_column A (Fin.last r), Finset.sum_eq_single_of_mem (Fin.last r) (Finset.mem_univ _)]
  · rw [hlast,hcut]
    have hsign : (-1 : ℂ)^((Fin.last r).val + (Fin.last r).val) = 1 := by
      rw [← two_mul, pow_mul]
      norm_num
    rw [hsign, one_mul, one_mul, rectangularCauchyCoefficient]
  · intro i _ hi
    rw [hlast' i hi, mul_zero, zero_mul]

private theorem strictly_decreasing_ge_staircase {r : ℕ} (l : Fin r → ℕ) (hl : StrictAnti l) :
    ∀ i, weightStaircase r i ≤ l i := by
  induction r with
  | zero => intro i; exact Fin.elim0 i
  | succ r ih =>
    have hlast (j : Fin r) : 1 ≤ l j.castSucc := by
      have h := hl (show j.castSucc < Fin.last r from j.isLt)
      omega
    have hanti : StrictAnti (fun i : Fin r ↦ l i.castSucc - 1) := by
      intro i j h
      have hb := hl (show i.castSucc < j.castSucc from h)
      have hi := hlast i
      have hj := hlast j
      change l j.castSucc - 1 < l i.castSucc - 1
      omega
    intro i
    cases i using Fin.lastCases with
    | last => simp [weightStaircase]
    | cast j =>
      have hj := ih (fun i ↦ l i.castSucc - 1) hanti j
      have hl' := hlast j
      have hjr := j.isLt
      simp only [weightStaircase, Fin.val_castSucc] at *
      omega

theorem eval_complexAlternant_geometric_real_pos {r : ℕ} {u q : ℝ}
    (hu : 0 < u) (hq₀ : 0 < q) (hq₁ : q < 1) (l : Fin r → ℕ) (hl : StrictAnti l) :
    0 < ((complexAlternant l).eval (fun i ↦ (u : ℂ) * (q : ℂ)^i.val)).re := by
  rw [eval_complexAlternant_geometric]
  have hp : 0 < (u : ℝ)^(∑ i, l i) * ∏ i : Fin r, ∏ j ∈ Finset.Ioi i, (q^(l j) - q^(l i)) :=
    mul_pos (pow_pos hu _) (Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j hj ↦
      sub_pos.mpr (pow_lt_pow_right_of_lt_one₀ hq₀ hq₁ (hl (Finset.mem_Ioi.mp hj))))
  have hcast :
      (↑(u^(∑ i, l i) * ∏ i : Fin r, ∏ j ∈ Finset.Ioi i, (q^(l j) - q^(l i))) : ℂ) =
        (u : ℂ)^(∑ i, l i) * ∏ i : Fin r, ∏ j ∈ Finset.Ioi i, ((q : ℂ)^(l j) - (q : ℂ)^(l i)) := by
    push_cast
    rfl
  rw [← hcast, Complex.ofReal_re]
  exact hp

end Foulkes.FixedScale
