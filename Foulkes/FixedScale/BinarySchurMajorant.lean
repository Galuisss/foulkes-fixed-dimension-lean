import Foulkes.FixedScale.CauchyRectangular
import Foulkes.FixedScale.BinaryOuterArc

namespace Foulkes.FixedScale

open Foulkes.Finite

def alternantGap {r : ℕ} (l : Fin (r+1) → ℕ) (i : Fin r) : ℕ :=
  l i.succ - l i.castSucc

def alternantInterlace {r : ℕ} (l : Fin (r+1) → ℕ)
    (k : ∀ i, Fin (alternantGap l i)) (i : Fin r) : ℕ := l i.castSucc + (k i).val

def alternantBranchPower {r : ℕ} (l : Fin (r+1) → ℕ)
    (k : ∀ i, Fin (alternantGap l i)) : ℕ :=
  l 0 + ∑ i, (alternantGap l i - 1 - (k i).val)

theorem alternantInterlace_strictMono {r : ℕ} {l : Fin (r+1) → ℕ}
    (hl : StrictMono l) (k : ∀ i, Fin (alternantGap l i)) :
    StrictMono (alternantInterlace l k) := by
  intro i j hij
  have hik := (k i).isLt
  have hcross : i.succ ≤ j.castSucc := by
    change i.val+1 ≤ j.val
    exact hij
  have hsucc : l i.castSucc ≤ l i.succ := (hl Fin.castSucc_lt_succ).le
  change l i.castSucc + (k i).val < l j.castSucc + (k j).val
  have he := hl.monotone hcross
  unfold alternantGap at hik
  omega

noncomputable def alternantPowerMatrix {R : Type*} [CommRing R] {r : ℕ} (l : Fin r → ℕ)
    (x : Fin r → R) : Matrix (Fin r) (Fin r) R :=
  Matrix.of fun i j ↦ x j ^ l i

private theorem alternant_row_sub_eq {R : Type*} [CommRing R] {s t : ℕ} (hst : s ≤ t)
    (x y : R) :
    x^t - y^(t-s)*x^s = (x-y)*∑ j : Fin (t-s), x^(s+j.val)*y^(t-s-1-j.val) := by
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ x^(s+j)*y^(t-s-1-j))]
  simp_rw [pow_add x s, mul_assoc, ← Finset.mul_sum]
  rw [← mul_assoc, mul_comm (x-y) (x^s), mul_assoc, mul_comm (x-y), geom_sum₂_mul, mul_sub,
    ← pow_add, Nat.add_sub_of_le hst, mul_comm (x^s)]

private theorem alternant_minor_sum {R : Type*} [CommRing R] {r : ℕ}
    (l : Fin (r+1) → ℕ) (x : Fin r → R) (t : R) :
    (Matrix.of fun i j : Fin r ↦
      ∑ k : Fin (alternantGap l i), x j^(l i.castSucc+k.val)*t^(alternantGap l i-1-k.val)).det =
      ∑ k : ∀ i, Fin (alternantGap l i),
        t^(∑ i, (alternantGap l i-1-(k i).val)) * (alternantPowerMatrix (alternantInterlace l k) x).det := by
  classical
  let B (k : ∀ i, Fin (alternantGap l i)) :=
    Matrix.of (fun i j : Fin r ↦ x j^(l i.castSucc+(k i).val)*t^(alternantGap l i-1-(k i).val))
  have hdet (M : Matrix (Fin r) (Fin r) R) :
      M.det = ∑ σ : Equiv.Perm (Fin r), ((Equiv.Perm.sign σ : ℤ) : R) * ∏ i, M i (σ i) := by
    rw [← Matrix.det_transpose M, Matrix.det_apply']
    rfl
  have he : (Matrix.of fun i j : Fin r ↦
      ∑ k : Fin (alternantGap l i), x j^(l i.castSucc+k.val)*t^(alternantGap l i-1-k.val)).det =
      ∑ k, (B k).det := by
    simp_rw [hdet, B, Matrix.of_apply, Fintype.prod_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [he]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hm : B k = Matrix.of (fun i j : Fin r ↦
      t^(alternantGap l i-1-(k i).val) * (alternantPowerMatrix (alternantInterlace l k) x) i j) := by
    ext i j
    simp [B, alternantPowerMatrix, alternantInterlace, mul_comm]
  rw [hm, Matrix.det_mul_column, Finset.prod_pow_eq_pow_sum]

/-- Adjacent row elimination gives the branching expansion for the
power determinant over any commutative ring. -/
theorem alternantPowerMatrix_branch {R : Type*} [CommRing R] {r : ℕ}
    (l : Fin (r+1) → ℕ) (hl : StrictMono l) (x : Fin r → R) (t : R) :
    (alternantPowerMatrix l (Fin.cons t x)).det =
      (∏ j, (x j-t)) * ∑ k : ∀ i, Fin (alternantGap l i),
        t^(alternantBranchPower l k) * (alternantPowerMatrix (alternantInterlace l k) x).det := by
  classical
  let A := alternantPowerMatrix l (Fin.cons t x)
  let B : Matrix (Fin (r+1)) (Fin (r+1)) R :=
    Matrix.of fun i j ↦ Fin.cases (A 0 j)
      (fun k ↦ A k.succ j - t^(alternantGap l k)*A k.castSucc j) i
  have hdet : A.det = B.det := by
    apply Matrix.det_eq_of_forall_row_eq_smul_add_pred (fun i ↦ t^(alternantGap l i))
    · intro j; rfl
    · intro i j
      change A i.succ j = (A i.succ j - _*_) + _*_
      ring
  have h00 : B 0 0 = t^l 0 := rfl
  have hcol (i : Fin r) : B i.succ 0 = 0 := by
    change t^(l i.succ) - t^(alternantGap l i) * t^(l i.castSucc) = 0
    rw [← pow_add, alternantGap, Nat.sub_add_cancel (hl Fin.castSucc_lt_succ).le, sub_self]
  have hminor : B.submatrix (Fin.succ : Fin r → Fin (r+1)) Fin.succ =
      Matrix.of (fun i j : Fin r ↦ (x j-t) *
        ∑ k : Fin (alternantGap l i), x j^(l i.castSucc+k.val)*t^(alternantGap l i-1-k.val)) := by
    ext i j
    change x j^(l i.succ)-t^(alternantGap l i)*x j^(l i.castSucc) = _
    exact alternant_row_sub_eq (hl Fin.castSucc_lt_succ).le (x j) t
  change A.det = _
  rw [hdet, Matrix.det_succ_column_zero, Fin.sum_univ_succ, h00]
  simp only [Fin.succAbove_zero, Fin.val_zero, pow_zero, one_mul, hcol, mul_zero, zero_mul,
    Finset.sum_const_zero, add_zero]
  have hscale := Matrix.det_mul_row (fun j ↦ x j-t) (Matrix.of fun i j : Fin r ↦
    ∑ k : Fin (alternantGap l i), x j^(l i.castSucc+k.val)*t^(alternantGap l i-1-k.val))
  simp only [Matrix.of_apply] at hscale
  rw [hminor, hscale, alternant_minor_sum]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [alternantBranchPower, pow_add]
  ring

noncomputable def schurBranchValue {R : Type*} [CommRing R] :
    (r : ℕ) → (Fin r → ℕ) → (Fin r → R) → R
  | 0, _, _ => 1
  | r+1, l, x => ∑ k : ∀ i, Fin (alternantGap l i),
      (x 0)^(alternantBranchPower l k) *
        schurBranchValue r (alternantInterlace l k) (Fin.tail x)

theorem alternantPowerMatrix_eq_schurBranchValue_mul {R : Type*} [CommRing R] {r : ℕ}
    (l : Fin r → ℕ) (hl : StrictMono l) (x : Fin r → R) :
    (alternantPowerMatrix l x).det = (Matrix.vandermonde x).det * schurBranchValue r l x := by
  induction r with
  | zero => simp [schurBranchValue]
  | succ r ih =>
    have he :
        (Matrix.vandermonde x).det =
          (∏ j : Fin r, (Fin.tail x j - x 0)) * (Matrix.vandermonde (Fin.tail x)).det := by
      rw [Matrix.det_vandermonde, Matrix.det_vandermonde, Fin.prod_univ_succ, Fin.prod_Ioi_zero]
      simp only [Fin.prod_Ioi_succ, Fin.tail]
    have h := alternantPowerMatrix_branch l hl (Fin.tail x) (x 0)
    rw [Fin.cons_self_tail] at h
    rw [he, h, schurBranchValue]
    simp_rw [fun k ↦ ih (alternantInterlace l k) (alternantInterlace_strictMono hl k) (Fin.tail x),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring

theorem schurBranchValue_nonneg {r : ℕ} (l : Fin r → ℕ)
    (x : Fin r → ℝ) (hx : ∀ i, 0 ≤ x i) : 0 ≤ schurBranchValue r l x := by
  induction r with
  | zero => norm_num [schurBranchValue]
  | succ r ih =>
    rw [schurBranchValue]
    exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (pow_nonneg (hx 0) _)
      (ih (alternantInterlace l k) (Fin.tail x) (fun i ↦ hx i.succ))

/-- Positive real letters majorize the norm at all phases of the same
magnitudes, including the coincident-letter contours. -/
theorem schurBranchValue_norm_le {r : ℕ} (l : Fin r → ℕ) (x : Fin r → ℂ)
    (y : Fin r → ℝ) (hy : ∀ i, ‖x i‖ = y i) :
    ‖schurBranchValue r l x‖ ≤ schurBranchValue r l y := by
  induction r with
  | zero => simp [schurBranchValue]
  | succ r ih =>
    rw [schurBranchValue, schurBranchValue]
    apply (norm_sum_le _ _).trans
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [norm_mul, norm_pow, hy 0]
    exact mul_le_mul_of_nonneg_left (ih (alternantInterlace l k) (Fin.tail x) (Fin.tail y)
      (fun i ↦ hy i.succ)) (pow_nonneg (by rw [← hy 0]; exact norm_nonneg _) _)

theorem eval_complexAlternant_eq_powerDet {r : ℕ} (l : Fin r → ℕ) (x : Fin r → ℂ) :
    (complexAlternant l).eval x = (alternantPowerMatrix l x).det := by
  unfold complexAlternant
  rw [← MvPolynomial.eval₂_eq_eval_map, stripAlternant_eq_det]
  change MvPolynomial.eval₂Hom (Int.castRingHom ℂ) x (Matrix.det _) = _
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp [RingHom.mapMatrix_apply, alternantPowerMatrix]

private theorem weightStaircase_comp_rev {r : ℕ} :
    weightStaircase r ∘ Fin.rev = (fun i : Fin r ↦ i.val) := by
  funext i
  simp only [Function.comp_apply, weightStaircase, Fin.val_rev]
  have := i.isLt
  omega

theorem alternantPowerMatrix_eq_staircase_mul_branch {R : Type*} [CommRing R]
    {r : ℕ} (l : Fin r → ℕ) (hl : StrictAnti l) (x : Fin r → R) :
    (alternantPowerMatrix l x).det = (alternantPowerMatrix (weightStaircase r) x).det *
      schurBranchValue r (l ∘ Fin.rev) x := by
  let V := Matrix.vandermonde x
  let ε : R := (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin r)) : ℤ)
  have hε : IsUnit ε := by
    dsimp [ε]
    exact (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin r))).isUnit.map (Int.castRingHom R)
  have hperm (m : Fin r → ℕ) :
      (alternantPowerMatrix (m ∘ Fin.rev) x).det = ε*(alternantPowerMatrix m x).det := by
    change ((alternantPowerMatrix m x).submatrix Fin.revPerm id).det = _
    rw [Matrix.det_permute]
  have hV : V.det = ε*(alternantPowerMatrix (weightStaircase r) x).det := by
    rw [← hperm, weightStaircase_comp_rev, ← Matrix.det_transpose V]
    rfl
  have hlrev : StrictMono (l ∘ Fin.rev) := fun _ _ hij ↦ hl (Fin.rev_strictAnti hij)
  have hbranch := alternantPowerMatrix_eq_schurBranchValue_mul _ hlrev x
  rw [hperm, show (Matrix.vandermonde x).det = V.det from rfl, hV, mul_assoc] at hbranch
  exact hε.mul_left_cancel hbranch

/-- The branching value equals the rectangular Cauchy bialternant
specialization wherever the latter ratio has a nonzero denominator. -/
theorem complexAlternant_div_eq_schurBranchValue {r : ℕ} (l : Fin r → ℕ)
    (hl : StrictAnti l) (x : Fin r → ℂ)
    (hx : (complexAlternant (weightStaircase r)).eval x ≠ 0) :
    (complexAlternant l).eval x / (complexAlternant (weightStaircase r)).eval x =
      schurBranchValue r (l ∘ Fin.rev) x := by
  rw [eval_complexAlternant_eq_powerDet, eval_complexAlternant_eq_powerDet,
    alternantPowerMatrix_eq_staircase_mul_branch l hl, mul_comm, mul_div_cancel_right₀]
  simpa only [eval_complexAlternant_eq_powerDet] using hx

theorem schurBranchValue_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {r : ℕ} (l : Fin r → ℕ) (x : Fin r → R) :
    f (schurBranchValue r l x) = schurBranchValue r l (fun i ↦ f (x i)) := by
  induction r with
  | zero => simp [schurBranchValue]
  | succ r ih =>
    rw [schurBranchValue, schurBranchValue, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_mul, map_pow, ih]
    rfl

private theorem complexAlternant_eq_powerDet {r : ℕ} (l : Fin r → ℕ) :
    complexAlternant l = (alternantPowerMatrix l (MvPolynomial.X : Fin r → MvPolynomial (Fin r) ℂ)).det := by
  rw [complexAlternant, stripAlternant_eq_det, RingHom.map_det]
  congr 1
  ext i j
  simp [RingHom.mapMatrix_apply, alternantPowerMatrix]

theorem complexAlternant_eq_staircase_mul_branch {r : ℕ} (l : Fin r → ℕ) (hl : StrictAnti l) :
    complexAlternant l = complexAlternant (weightStaircase r) *
      schurBranchValue r (l ∘ Fin.rev) (MvPolynomial.X : Fin r → MvPolynomial (Fin r) ℂ) := by
  rw [complexAlternant_eq_powerDet, complexAlternant_eq_powerDet,
    alternantPowerMatrix_eq_staircase_mul_branch l hl]

/-- Rectangular Cauchy expansion in the polynomial branching values,
valid at repeated letter values as well as away from the Vandermonde zeros. -/
theorem rectangularCauchy_completeWeight_branch {κ : Type*} [Fintype κ] {r n : ℕ}
    (x : Fin r → ℂ) (y : κ → ℂ) :
    completeWeight (fun p : Fin r × κ ↦ x p.1*y p.2) n =
      ∑ l ∈ StrictExponents r (n+∑ i, weightStaircase r i),
        rectangularCauchyCoefficient y l * schurBranchValue r (l ∘ Fin.rev) x := by
  let S := StrictExponents r (n+∑ i, weightStaircase r i)
  let A := complexAlternant (weightStaircase r)
  have hA : A ≠ 0 := by
    intro he
    have hpos := eval_complexAlternant_geometric_real_pos
      (r := r) (u := 1) (q := 1/2) (by norm_num) (by norm_num) (by norm_num)
      (weightStaircase r) (weightStaircase_strictAnti r)
    change 0 < (A.eval _).re at hpos
    rw [he, map_zero, Complex.zero_re] at hpos
    exact (lt_irrefl 0 hpos)
  have hp : cauchyPairPolynomial r n y =
      ∑ l ∈ S, MvPolynomial.C (rectangularCauchyCoefficient y l) *
        schurBranchValue r (l ∘ Fin.rev) (MvPolynomial.X : Fin r → MvPolynomial (Fin r) ℂ) := by
    apply mul_right_cancel₀ hA
    rw [cauchyPairAlternant_eq_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [complexAlternant_eq_staircase_mul_branch l (Finset.mem_filter.mp hl).2]
    change _ * (A * _) = _ * _ * A
    ring
  have he := congrArg (MvPolynomial.eval x) hp
  simp only [eval_cauchyPairPolynomial, map_sum, map_mul, MvPolynomial.eval_C, schurBranchValue_map,
    MvPolynomial.eval_X] at he
  exact he

/-- The genuine color factor expressed as a sum of positive-character
specializations on its binary alphabet. -/
theorem binaryColor_completeWeight_eq_cauchyBranch {r d n : ℕ}
    (x : Fin 2 → ℂ) (y : Fin r → ℂ) (v : Fin (d+1)) (hx : x 0 ≠ 0) :
    completeWeight (binaryColorWeight x y v) n =
      ∑ l ∈ StrictExponents (d-v.val+1) (n+∑ i, weightStaircase (d-v.val+1) i),
        rectangularCauchyCoefficient (complexInnerWeight (d := v.val) y) l *
          schurBranchValue (d-v.val+1) (l ∘ Fin.rev)
            (fun i ↦ (x 0)^(d-v.val) * (x 1/x 0)^i.val) := by
  rw [← completeWeight_equiv (Equiv.prodCongr (binaryDegreeEquiv (d-v.val)).symm (Equiv.refl _))]
  have he : (Fin.cons (x 0) (fun _ : Fin 1 ↦ x 1)) = x := by funext i; fin_cases i <;> rfl
  have h (p : Fin (d-v.val+1) × InnerWeights r v.val) :
      binaryColorWeight x y v
        ((Equiv.prodCongr (binaryDegreeEquiv (d-v.val)).symm (Equiv.refl _)) p) =
        ((x 0)^(d-v.val) * (x 1/x 0)^p.1.val) * complexInnerWeight y p.2 := by
    change complexInnerWeight x ((binaryDegreeEquiv (d-v.val)).symm p.1) *
      complexInnerWeight y p.2 = _
    have hh := complexInnerWeight_binaryDegree (x := x 0) (y := x 1) hx (d-v.val) p.1
    rw [he] at hh
    rw [hh]
  simp_rw [h]
  exact rectangularCauchy_completeWeight_branch (fun i ↦ (x 0)^(d-v.val) * (x 1/x 0)^i.val)
    (complexInnerWeight (d := v.val) y)

noncomputable def binaryColorContourAlphabet (d v : ℕ) (β θ : ℝ) :
    Fin (d-v+1) → ℂ :=
  fun i ↦ (binaryHeadOnContour β θ 0)^(d-v) *
    (binaryHeadOnContour β θ 1 / binaryHeadOnContour β θ 0)^i.val

noncomputable def binaryColorSchurFactor (d v : ℕ) (l : Fin (d-v+1) → ℕ) (β θ : ℝ) : ℂ :=
  schurBranchValue (d-v+1) (l ∘ Fin.rev) (binaryColorContourAlphabet d v β θ)

private theorem norm_binaryHeadOnContour {β θ : ℝ} (i : Fin 2) :
    ‖binaryHeadOnContour β θ i‖ = ‖binaryHeadOnContour β 0 i‖ := by
  refine Fin.cases ?_ (fun i ↦ ?_) i
  · change ‖(Real.exp (β/2) : ℂ)*Complex.exp (((θ/2 : ℝ) : ℂ)*Complex.I)‖ =
      ‖(Real.exp (β/2) : ℂ)*Complex.exp (((0/2 : ℝ) : ℂ)*Complex.I)‖
    simp only [norm_mul, Complex.norm_exp_ofReal_mul_I]
  · change ‖(Real.exp (-β/2) : ℂ)*Complex.exp (((-θ/2 : ℝ) : ℂ)*Complex.I)‖ =
      ‖(Real.exp (-β/2) : ℂ)*Complex.exp (((-0/2 : ℝ) : ℂ)*Complex.I)‖
    simp only [norm_mul, Complex.norm_exp_ofReal_mul_I]

/-- Each actual higher-color Schur factor is bounded in modulus by its
real tilted value, uniformly at every angular point. -/
theorem binaryColorSchurFactor_norm_le (d v : ℕ) (l : Fin (d-v+1) → ℕ) (β θ : ℝ) :
    ‖binaryColorSchurFactor d v l β θ‖ ≤ ‖binaryColorSchurFactor d v l β 0‖ := by
  let y (i : Fin (d-v+1)) := (Real.exp (β/2))^(d-v) * (Real.exp (-β/2)/Real.exp (β/2))^i.val
  have hy (i : Fin (d-v+1)) : 0 ≤ y i := by dsimp [y]; positivity
  have hy' (i : Fin (d-v+1)) : binaryColorContourAlphabet d v β 0 i = (y i : ℂ) := by
    change ((Real.exp (β/2) : ℂ)*Complex.exp (((0/2 : ℝ) : ℂ)*Complex.I))^(d-v) *
      (((Real.exp (-β/2) : ℂ)*Complex.exp (((-0/2 : ℝ) : ℂ)*Complex.I))/
        ((Real.exp (β/2) : ℂ)*Complex.exp (((0/2 : ℝ) : ℂ)*Complex.I)))^i.val = _
    rw [show (0/2 : ℝ) = 0 by norm_num, show (-0/2 : ℝ) = 0 by norm_num]
    simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one, y,
      Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_div]
  have hnorm (i : Fin (d-v+1)) : ‖binaryColorContourAlphabet d v β θ i‖ = y i := by
    have he : ‖binaryColorContourAlphabet d v β θ i‖ =
        ‖binaryColorContourAlphabet d v β 0 i‖ := by
      simp only [binaryColorContourAlphabet, norm_mul, norm_pow, norm_div, norm_binaryHeadOnContour]
    rw [he, hy', Complex.norm_real, Real.norm_of_nonneg (hy i)]
  unfold binaryColorSchurFactor
  have he : schurBranchValue (d-v+1) (l ∘ Fin.rev) (binaryColorContourAlphabet d v β 0) =
      (↑(schurBranchValue (d-v+1) (l ∘ Fin.rev) y : ℝ) : ℂ) := by
    change _ = Complex.ofRealHom (schurBranchValue (d-v+1) (l ∘ Fin.rev) y)
    rw [schurBranchValue_map]
    exact congrArg _ (funext hy')
  rw [he, Complex.norm_real, Real.norm_of_nonneg (schurBranchValue_nonneg _ _ hy)]
  exact schurBranchValue_norm_le _ _ _ hnorm

/-- Multiplying the zero-color character by the actual Schur factors of
all positive colors preserves the uniform outer-arc saving. -/
theorem binaryGroupedSchur_outerArc {A B b δ : ℝ} (hA : 0 < A) (hB : 0 ≤ B)
    (hb : 0 < b) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    ∃ C k : ℝ, 0 < C ∧ 0 < k ∧
      ∀ {M β θ : ℝ} {d n : ℕ}, 4 ≤ M → 0 ≤ β → β*M ≤ B → |θ| ≤ Real.pi →
        0 < d → 0 < n → M ≤ (d+n : ℕ) →
        δ*((d+n : ℕ) : ℝ) ≤ (n : ℝ) → (n : ℝ) ≤ (1-δ)*((d+n : ℕ) : ℝ) →
        ((d+n : ℕ) ≤ A*M ∨ b ≤ β*M) →
        ∀ {ι : Type} [Fintype ι] (v : ι → ℕ) (l : ∀ i, Fin (d-v i+1) → ℕ),
        ‖completeWeight (complexInnerWeight (d := d) (binaryHeadOnContour β θ)) n *
          ∏ i, binaryColorSchurFactor d (v i) (l i) β θ‖ ≤
          C*Real.sqrt M * ‖completeWeight (complexInnerWeight (d := d) (binaryHeadOnContour β 0)) n *
            ∏ i, binaryColorSchurFactor d (v i) (l i) β 0‖ *
            Real.exp (-k*M*(min 1 (M*|θ|))^2) := by
  obtain ⟨C,k,hC,hk,h⟩ := binary_completeWeight_outerArc hA hB hb hδ hδ₁
  refine ⟨C,k,hC,hk,?_⟩
  intro M β θ d n hM hβ hβB hθ hd hn hMN hmean₀ hmean₁ hreg ι inst v l
  have hbin := h hM hβ hβB hθ hd hn hMN hmean₀ hmean₁ hreg
  have hprod : (∏ i, ‖binaryColorSchurFactor d (v i) (l i) β θ‖) ≤
      ∏ i, ‖binaryColorSchurFactor d (v i) (l i) β 0‖ :=
    Finset.prod_le_prod₀ (fun i _ ↦ norm_nonneg _) fun i _ ↦ binaryColorSchurFactor_norm_le _ _ _ _ _
  simp only [norm_mul, norm_prod]
  refine (mul_le_mul hbin hprod (Finset.prod_nonneg fun i _ ↦ norm_nonneg _) (by positivity)).trans_eq ?_
  ring

end Foulkes.FixedScale
