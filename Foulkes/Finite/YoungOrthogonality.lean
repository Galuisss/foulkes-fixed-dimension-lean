import Foulkes.Finite.YoungCauchyPower
import Foulkes.Finite.Weights

namespace Foulkes.Finite
noncomputable section
open scoped BigOperators Classical

abbrev YoungBivariate (n : ℕ) := MvPolynomial (Fin n) (MvPolynomial (Fin n) ℤ)

def youngPairWeight {n : ℕ} (i j : Fin n) : YoungBivariate n :=
  MvPolynomial.monomial (Finsupp.single i 1)
    (MvPolynomial.monomial (Finsupp.single j 1) 1)

@[simp] theorem youngPairWeight_eq {n : ℕ} (i j : Fin n) :
    youngPairWeight i j = (MvPolynomial.X i : YoungBivariate n) *
      MvPolynomial.C (MvPolynomial.X j) := by
  simp [youngPairWeight, MvPolynomial.X, mul_comm, MvPolynomial.C_mul_monomial]

theorem youngPairWeight_prod {n : ℕ} {A : Type*} [Fintype A]
    (r c : A → Fin n) (a : A → ℕ) :
    (∏ h, youngPairWeight (r h) (c h) ^ a h) =
      MvPolynomial.monomial (∑ h, Finsupp.single (r h) (a h))
        (MvPolynomial.monomial (∑ h, Finsupp.single (c h) (a h)) 1) := by
  simp only [youngPairWeight, MvPolynomial.monomial_pow, one_pow,
    Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [← MvPolynomial.monomial_sum_prod]
  simp only [← MvPolynomial.monomial_sum_one]

/-- Coefficients in the two independent sets of variables. -/
def youngBicoeff {n : ℕ} (p : YoungBivariate n) (l m : Fin n → ℕ) : ℤ :=
  (p.coeff (stripExponent l)).coeff (stripExponent m)

@[simp] theorem youngBicoeff_monomial {n : ℕ} (r c l m : Fin n → ℕ) :
    youngBicoeff
      (MvPolynomial.monomial (stripExponent r) (MvPolynomial.monomial (stripExponent c) 1)) l m =
        if r = l ∧ c = m then 1 else 0 := by
  unfold youngBicoeff
  simp only [MvPolynomial.coeff_monomial, stripExponent_inj]
  split_ifs <;> simp_all [MvPolynomial.coeff_monomial, stripExponent_inj]

/-- Matrix margins. -/
def youngRowSum {n : ℕ} (a : Fin n × Fin n → ℕ) (i : Fin n) : ℕ := ∑ j, a (i,j)
def youngColSum {n : ℕ} (a : Fin n × Fin n → ℕ) (j : Fin n) : ℕ := ∑ i, a (i,j)

theorem youngPairWeight_prod_margins {n : ℕ} (a : Fin n × Fin n → ℕ) :
    (∏ h : Fin n × Fin n, youngPairWeight h.1 h.2 ^ a h) =
      MvPolynomial.monomial (stripExponent (youngRowSum a))
        (MvPolynomial.monomial (stripExponent (youngColSum a)) 1) := by
  rw [youngPairWeight_prod]
  have hr : (∑ h : Fin n × Fin n, Finsupp.single h.1 (a h)) =
      stripExponent (youngRowSum a) := by
    ext i
    simp [Fintype.sum_prod_type, youngRowSum, Finsupp.single_apply]
  have hc : (∑ h : Fin n × Fin n, Finsupp.single h.2 (a h)) =
      stripExponent (youngColSum a) := by
    ext j
    simp [Fintype.sum_prod_type, youngColSum, Finsupp.single_apply]
  rw [hr, hc]

/-- A finite, explicit enumeration of contingency matrices with a prescribed total. -/
def youngContingencyCount (n N : ℕ) (r c : Fin n → ℕ) : ℤ :=
  ∑ a ∈ Finset.piAntidiag Finset.univ N,
    if youngRowSum a = r ∧ youngColSum a = c then 1 else 0

/-- The complete function on all pair monomials enumerates contingency matrices. -/
theorem youngContingencyCount_eq_bicoeff (n N : ℕ) (r c : Fin n → ℕ) :
    youngContingencyCount n N r c =
      youngBicoeff (completeWeight (fun p : Fin n × Fin n => youngPairWeight p.1 p.2) N) r c := by
  rw [completeWeight_eq_sum_piAntidiag]
  simp only [youngBicoeff, MvPolynomial.coeff_sum, youngPairWeight_prod_margins,
    MvPolynomial.coeff_monomial, stripExponent_inj]
  unfold youngContingencyCount
  apply Finset.sum_congr rfl
  intro a ha
  split_ifs <;> simp_all

theorem youngPairWeight_prod_matching {n : ℕ} (σ : Equiv.Perm (Fin n)) (a : Fin n → ℕ) :
    (∏ h, youngPairWeight (σ h) h ^ a h) =
      MvPolynomial.monomial (stripExponent (fun h => a (σ.symm h)))
        (MvPolynomial.monomial (stripExponent a) 1) := by
  rw [youngPairWeight_prod]
  have hr : (∑ h, Finsupp.single (σ h) (a h)) =
      stripExponent (fun h => a (σ.symm h)) := by
    ext i
    simp only [Finsupp.finsetSum_apply, Finsupp.single_apply, stripExponent_apply]
    rw [Finset.sum_eq_single (σ.symm i)]
    · simp
    · intro b hb hbi
      have hne : σ b ≠ i := by intro he; apply hbi; exact σ.injective (by simpa using he)
      simp [hne]
    · simp
  have hc : (∑ h, Finsupp.single h (a h)) = stripExponent a := by
    ext i
    simp [Finsupp.single_apply]
  rw [hr, hc]

theorem youngBicoeff_complete_matching {n D : ℕ} (σ : Equiv.Perm (Fin n))
    (l m : Fin n → ℕ) (hm : (∑ h, m h) = D) :
    youngBicoeff (completeWeight (fun h => youngPairWeight (σ h) h) D) l m =
      if (fun h => m (σ.symm h)) = l then 1 else 0 := by
  rw [completeWeight_eq_sum_piAntidiag]
  unfold youngBicoeff
  simp only [MvPolynomial.coeff_sum, youngPairWeight_prod_matching]
  have hmem : m ∈ Finset.piAntidiag (Finset.univ : Finset (Fin n)) D := by simp [hm]
  rw [Finset.sum_eq_single_of_mem m hmem]
  · simpa only [youngBicoeff, and_true, eq_self] using
      youngBicoeff_monomial (fun h => m (σ.symm h)) m l m
  · intro a ha ham
    by_cases he : (fun h => a (σ.symm h)) = l
    · simp [MvPolynomial.coeff_monomial, stripExponent_inj, he, ham]
    · simp [MvPolynomial.coeff_monomial, stripExponent_inj, he]

@[simp] theorem youngBicoeff_intCast_mul {n : ℕ} (z : ℤ) (p : YoungBivariate n) (l m : Fin n → ℕ) :
    youngBicoeff ((z : YoungBivariate n) * p) l m = z * youngBicoeff p l m := by
  have hz : (z : YoungBivariate n) = MvPolynomial.C (MvPolynomial.C z) := by simp
  simp only [youngBicoeff, hz, MvPolynomial.coeff_C_mul]

/-- The finite Cauchy determinant is orthonormal on decreasing shifted exponents. -/
theorem youngCauchy_bicoeff (n N : ℕ) (l m : Fin n → ℕ)
    (hl : StrictAnti l) (hm : StrictAnti m)
    (hdeg : (∑ h, m h) = N + youngVandermondeDegree n) :
    youngBicoeff
      (youngVandermonde n (fun i => (MvPolynomial.X i : YoungBivariate n)) *
        youngVandermonde n (fun j => (MvPolynomial.C (MvPolynomial.X j) : YoungBivariate n)) *
        completeWeight (fun p : Fin n × Fin n => youngPairWeight p.1 p.2) N) l m =
      if l = m then 1 else 0 := by
  have hc := youngCauchy_completeWeight n N
    (fun i => (MvPolynomial.X i : YoungBivariate n))
    (fun j => (MvPolynomial.C (MvPolynomial.X j) : YoungBivariate n))
  simp only [← youngPairWeight_eq] at hc
  rw [hc]
  unfold youngBicoeff
  simp only [MvPolynomial.coeff_sum]
  change (∑ σ : Equiv.Perm (Fin n),
    youngBicoeff (((Equiv.Perm.sign σ : ℤ) : YoungBivariate n) *
      completeWeight (fun h => youngPairWeight (σ h) h) (N + youngVandermondeDegree n)) l m) = _
  simp_rw [youngBicoeff_intCast_mul, youngBicoeff_complete_matching _ _ _ hdeg]
  have hs : (∑ σ : Equiv.Perm (Fin n),
      (Equiv.Perm.sign σ : ℤ) * (if (fun h => m (σ.symm h)) = l then 1 else 0)) =
      (stripAlternant m).coeff (stripExponent l) := by
    calc
      _ = ∑ σ : Equiv.Perm (Fin n),
          (Equiv.Perm.sign σ : ℤ) * (if (fun h => m (σ h)) = l then 1 else 0) := by
        apply Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin n)))
        intro σ
        change (Equiv.Perm.sign σ : ℤ) * (if (fun h => m (σ.symm h)) = l then 1 else 0) =
          (Equiv.Perm.sign σ⁻¹ : ℤ) * (if (fun h => m (σ⁻¹ h)) = l then 1 else 0)
        simp [Equiv.Perm.sign_inv]
      _ = _ := by
        simp [stripAlternant, MvPolynomial.coeff_monomial, stripExponent_inj]

  rw [hs, coeff_stripAlternant_strict m l hm hl]
  simp only [eq_comm]


/-- Vandermonde determinant with descending exponents. -/
def youngDescendingVandermonde {R : Type*} [CommRing R] (n : ℕ) (x : Fin n → R) : R :=
  (Matrix.of fun k h : Fin n => x h ^ weightStaircase n k).det

theorem youngDescendingVandermonde_eq_sign_mul {R : Type*} [CommRing R]
    (n : ℕ) (x : Fin n → R) :
    youngDescendingVandermonde n x =
      ((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin n)) : ℤ) : R) * youngVandermonde n x := by
  have he : (Matrix.of fun k h : Fin n => x h ^ weightStaircase n k) =
      (Matrix.vandermonde x).transpose.submatrix Fin.revPerm id := by
    ext k h
    simp only [Matrix.of_apply, Matrix.submatrix_apply, Matrix.transpose_apply,
      Matrix.vandermonde_apply, id_eq]
    congr 1
    change n - 1 - k.val = (Fin.rev k).val
    rw [Fin.val_rev]
    omega
  rw [youngDescendingVandermonde, he, Matrix.det_permute, Matrix.det_transpose,
    ← youngVandermonde_eq_det]

/-- The two reversal signs cancel in Cauchy's double alternant. -/
theorem youngVandermonde_product_desc {R : Type*} [CommRing R]
    (n : ℕ) (x y : Fin n → R) :
    youngVandermonde n x * youngVandermonde n y =
      youngDescendingVandermonde n x * youngDescendingVandermonde n y := by
  rw [youngDescendingVandermonde_eq_sign_mul, youngDescendingVandermonde_eq_sign_mul]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin n))) with h | h <;>
    simp [h]

theorem youngDescendingVandermonde_X (n : ℕ) :
    youngDescendingVandermonde n (fun i => (MvPolynomial.X i : YoungBivariate n)) =
      MvPolynomial.map MvPolynomial.C (stripAlternant (weightStaircase n)) := by
  unfold youngDescendingVandermonde
  rw [stripAlternant_eq_det, RingHom.map_det]
  congr 1
  ext k h
  simp

theorem youngDescendingVandermonde_C_X (n : ℕ) :
    youngDescendingVandermonde n
      (fun i => (MvPolynomial.C (MvPolynomial.X i) : YoungBivariate n)) =
      MvPolynomial.C (stripAlternant (weightStaircase n)) := by
  unfold youngDescendingVandermonde
  rw [stripAlternant_eq_det, RingHom.map_det]
  congr 1
  ext k h
  simp

/-- Multiplying by one bivariate monomial shifts the two margins. -/
theorem youngBicoeff_shift {n : ℕ} (a b l m : Fin n → ℕ) (c : ℤ) (p : YoungBivariate n) :
    youngBicoeff
      (MvPolynomial.monomial (stripExponent a) (MvPolynomial.monomial (stripExponent b) c) * p) l m =
      if (∀ h, a h ≤ l h) ∧ (∀ h, b h ≤ m h) then
        c * youngBicoeff p (fun h => l h - a h) (fun h => m h - b h) else 0 := by
  have ha : stripExponent a ≤ stripExponent l ↔ ∀ h, a h ≤ l h := by rfl
  have hb : stripExponent b ≤ stripExponent m ↔ ∀ h, b h ≤ m h := by rfl
  have hla : stripExponent l - stripExponent a = stripExponent (fun h => l h - a h) := by ext h; simp
  have hmb : stripExponent m - stripExponent b = stripExponent (fun h => m h - b h) := by ext h; simp
  unfold youngBicoeff
  rw [MvPolynomial.coeff_monomial_mul']
  by_cases hA : ∀ h, a h ≤ l h
  · rw [ite_eq_left (ha.mpr hA), hla, MvPolynomial.coeff_monomial_mul']
    by_cases hB : ∀ h, b h ≤ m h
    · rw [ite_eq_left (hb.mpr hB), hmb, ite_eq_left ⟨hA, hB⟩]
    · rw [ite_eq_right (fun hh => hB (hb.mp hh)), ite_eq_right (fun hh => hB hh.2)]
  · rw [ite_eq_right (fun hh => hA (ha.mp hh)), ite_eq_right (fun hh => hA hh.1)]
    rfl


/-- The double signed contingency sum in the Jacobi--Trudi scalar product. -/
def youngSignedContingency (n N : ℕ) (l m : Fin n → ℕ) : ℤ :=
  ∑ σ : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin n),
    if (∀ h, weightStaircase n (σ h) ≤ l h) ∧
      (∀ h, weightStaircase n (τ h) ≤ m h) then
      (Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign τ : ℤ) *
        youngContingencyCount n N
          (fun h => l h - weightStaircase n (σ h))
          (fun h => m h - weightStaircase n (τ h)) else 0

private theorem young_double_monomial {n : ℕ} (a b : Fin n → ℕ) (c d : ℤ) :
    MvPolynomial.map MvPolynomial.C (MvPolynomial.monomial (stripExponent a) c) *
      (MvPolynomial.C (MvPolynomial.monomial (stripExponent b) d) : YoungBivariate n) =
        MvPolynomial.monomial (stripExponent a)
          (MvPolynomial.monomial (stripExponent b) (c * d)) := by
  rw [MvPolynomial.map_monomial]
  rw [mul_comm _ (MvPolynomial.C _), MvPolynomial.C_mul_monomial]
  rw [mul_comm (MvPolynomial.monomial (stripExponent b) d) (MvPolynomial.C c),
    MvPolynomial.C_mul_monomial]

/-- Expanding both Weyl denominators gives the signed contingency sum exactly. -/
theorem youngSignedContingency_eq_bicoeff (n N : ℕ) (l m : Fin n → ℕ) :
    youngSignedContingency n N l m =
      youngBicoeff
        (MvPolynomial.map MvPolynomial.C (stripAlternant (weightStaircase n)) *
          MvPolynomial.C (stripAlternant (weightStaircase n)) *
          completeWeight (fun p : Fin n × Fin n => youngPairWeight p.1 p.2) N) l m := by
  unfold youngSignedContingency
  simp only [stripAlternant, map_sum, Finset.sum_mul, Finset.mul_sum]
  unfold youngBicoeff
  simp only [MvPolynomial.coeff_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ hσ
  apply Finset.sum_congr rfl
  intro τ hτ
  rw [young_double_monomial]
  change _ = youngBicoeff _ l m
  rw [youngBicoeff_shift]
  split_ifs
  · rw [← youngContingencyCount_eq_bicoeff]
  · rfl

/-- Orthogonality of the double signed Jacobi--Trudi contingency transform. -/
theorem youngSignedContingency_eq_delta (n N : ℕ) (l m : Fin n → ℕ)
    (hl : StrictAnti l) (hm : StrictAnti m)
    (hdeg : (∑ h, m h) = N + youngVandermondeDegree n) :
    youngSignedContingency n N l m = if l = m then 1 else 0 := by
  have h := youngCauchy_bicoeff n N l m hl hm hdeg
  rw [youngVandermonde_product_desc, youngDescendingVandermonde_X,
    youngDescendingVandermonde_C_X, ← youngSignedContingency_eq_bicoeff] at h
  exact h


/-- Ordinary partition coordinates shifted by the Weyl staircase. -/
def youngShifted {n : ℕ} (lam : Fin n → ℕ) (h : Fin n) : ℕ :=
  lam h + weightStaircase n h

theorem youngShifted_strictAnti {n : ℕ} (lam : Fin n → ℕ) (hlam : Antitone lam) :
    StrictAnti (youngShifted lam) := by
  intro a b hab
  have h1 := hlam hab.le
  have h2 := weightStaircase_strictAnti n hab
  unfold youngShifted
  omega

theorem youngShifted_inj {n : ℕ} (lam mu : Fin n → ℕ) :
    youngShifted lam = youngShifted mu ↔ lam = mu := by
  constructor
  · intro h
    funext i
    exact Nat.add_right_cancel (congrFun h i)
  · intro h; rw [h]

theorem youngVandermondeDegree_eq_staircase_sum (n : ℕ) :
    youngVandermondeDegree n = ∑ h, weightStaircase n h := by
  induction n with
  | zero => simp [youngVandermondeDegree]
  | succ n ih =>
    rw [youngVandermondeDegree, Fin.sum_univ_succ]
    have he : (fun h : Fin n => weightStaircase (n + 1) h.succ) = weightStaircase n := by
      funext h
      simp only [weightStaircase, Fin.val_succ]
      omega
    rw [he, ← ih]
    simp [weightStaircase]

/-- Integer content in one Jacobi--Trudi determinant term. -/
def youngJacobiTrudiContent {n : ℕ} (lam : Fin n → ℕ)
    (σ : Equiv.Perm (Fin n)) (h : Fin n) : ℤ :=
  (lam h : ℤ) - h.val + (σ h).val

theorem youngJacobiTrudiContent_nonneg {n : ℕ} (lam : Fin n → ℕ)
    (σ : Equiv.Perm (Fin n)) (h : Fin n) :
    0 ≤ youngJacobiTrudiContent lam σ h ↔
      weightStaircase n (σ h) ≤ youngShifted lam h := by
  have hh := h.isLt
  have hs := (σ h).isLt
  unfold youngJacobiTrudiContent youngShifted weightStaircase
  omega

theorem youngJacobiTrudiContent_toNat {n : ℕ} (lam : Fin n → ℕ)
    (σ : Equiv.Perm (Fin n)) (h : Fin n) :
    (youngJacobiTrudiContent lam σ h).toNat =
      youngShifted lam h - weightStaircase n (σ h) := by
  have hh := h.isLt
  have hs := (σ h).isLt
  unfold youngJacobiTrudiContent youngShifted weightStaircase
  omega

/-- The double signed contingency sum in the ordinary partition coordinates. -/
def youngJacobiTrudiContingency (n N : ℕ) (lam mu : Fin n → ℕ) : ℤ :=
  ∑ σ : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin n),
    if (∀ h, 0 ≤ youngJacobiTrudiContent lam σ h) ∧
      (∀ h, 0 ≤ youngJacobiTrudiContent mu τ h) then
      (Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign τ : ℤ) *
        youngContingencyCount n N
          (fun h => (youngJacobiTrudiContent lam σ h).toNat)
          (fun h => (youngJacobiTrudiContent mu τ h).toNat) else 0

/-- Jacobi--Trudi orthogonality as an explicit finite signed contingency identity. -/
theorem youngJacobiTrudiContingency_eq_delta (n N : ℕ) (lam mu : Fin n → ℕ)
    (hlam : Antitone lam) (hmu : Antitone mu) (hdeg : (∑ h, mu h) = N) :
    youngJacobiTrudiContingency n N lam mu = if lam = mu then 1 else 0 := by
  have hshift : (∑ h, youngShifted mu h) = N + youngVandermondeDegree n := by
    simp only [youngShifted, Finset.sum_add_distrib, hdeg,
      youngVandermondeDegree_eq_staircase_sum]
  have h := youngSignedContingency_eq_delta n N (youngShifted lam) (youngShifted mu)
    (youngShifted_strictAnti lam hlam) (youngShifted_strictAnti mu hmu) hshift
  have he : youngJacobiTrudiContingency n N lam mu =
      youngSignedContingency n N (youngShifted lam) (youngShifted mu) := by
    simp only [youngJacobiTrudiContingency, youngSignedContingency,
      youngJacobiTrudiContent_nonneg, youngJacobiTrudiContent_toNat]
  rw [he, h]
  simp only [youngShifted_inj]


end
end Foulkes.Finite
