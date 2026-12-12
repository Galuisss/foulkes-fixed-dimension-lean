import Foulkes.Finite.Newton
import Foulkes.Finite.Strip
import Foulkes.Upstream.Multiplication
import Foulkes.Upstream.Functoriality

namespace Foulkes.Finite

noncomputable section
open scoped BigOperators
open OAI.Problem346

/-- All coordinate monomials of a fixed homogeneous degree. -/
abbrev InnerWeights (n d : ℕ) :=
  ↥(Finset.piAntidiag (Finset.univ : Finset (Fin n)) d)

/-- The weight of a coordinate monomial. -/
def innerWeight (n d : ℕ) (α : InnerWeights n d) : MvPolynomial (Fin n) ℤ :=
  MvPolynomial.monomial (stripExponent α.val) 1

/-- The complete symmetric function on all degree-`d` coordinate monomials. -/
def plethysmWeight (n d j : ℕ) : MvPolynomial (Fin n) ℤ :=
  completeWeight (innerWeight n d) j

theorem powerWeight_innerWeight (n d i : ℕ) :
    powerWeight (innerWeight n d) i = hAdams n i d := by
  classical
  unfold powerWeight innerWeight hAdams
  calc
    _ = ∑ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin n)) d,
        (MvPolynomial.monomial (stripExponent α) (1 : ℤ)) ^ i :=
      Finset.sum_coe_sort _ _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro α hα
      rw [MvPolynomial.monomial_pow]
      have he : i • stripExponent α = stripExponent (fun h => i * α h) := by
        ext k
        simp
      rw [he]
      simp

/-- The Adams polynomial is mathlib's homogeneous complete function on powered variables. -/
theorem hAdams_eq_completeWeight (n i d : ℕ) :
    hAdams n i d = completeWeight (fun h => (MvPolynomial.X h : MvPolynomial (Fin n) ℤ) ^ i) d := by
  classical
  rw [completeWeight_eq_sum_piAntidiag]
  unfold hAdams
  apply Finset.sum_congr rfl
  intro α hα
  simp only [← pow_mul, MvPolynomial.prod_X_pow]
  have he : Finsupp.indicator Finset.univ (fun h _ => i * α h) =
      stripExponent (fun h => i * α h) := by
    ext h
    simp
  rw [he]

theorem hAdams_eq_hsymm (n i d : ℕ) :
    hAdams n i d =
      MvPolynomial.bind₁ (fun h => (MvPolynomial.X h : MvPolynomial (Fin n) ℤ) ^ i)
        (MvPolynomial.hsymm (Fin n) ℤ d) := by
  rw [hAdams_eq_completeWeight]
  exact completeWeight_eq_eval₂_hsymm MvPolynomial.C _ d

/-- Explicit plethysm substitution in the canonical complete homogeneous polynomial. -/
theorem plethysmWeight_eq_hsymm (n d j : ℕ) :
    plethysmWeight n d j =
      MvPolynomial.bind₁ (innerWeight n d) (MvPolynomial.hsymm (InnerWeights n d) ℤ j) := by
  classical
  exact completeWeight_eq_eval₂_hsymm MvPolynomial.C _ j

/-- Newton's recurrence on the actual alphabet used by the strip calculation. -/
theorem plethysmWeight_newton (n d j : ℕ) :
    (j + 1 : MvPolynomial (Fin n) ℤ) * plethysmWeight n d (j + 1) =
      ∑ i ∈ Finset.range (j + 1), hAdams n (i + 1) d * plethysmWeight n d (j - i) := by
  simpa [plethysmWeight, powerWeight_innerWeight] using
    completeWeight_newton (innerWeight n d) j

@[simp] theorem plethysmWeight_zero (n d : ℕ) : plethysmWeight n d 0 = 1 :=
  completeWeight_zero _

/-- A coordinate permutation permutes the complete inner alphabet. -/
def innerWeightsPerm {n d : ℕ} (σ : Equiv.Perm (Fin n)) :
    InnerWeights n d ≃ InnerWeights n d where
  toFun α := ⟨fun h => α.val (σ.symm h), by
    simpa only [Finset.mem_piAntidiag, Finset.mem_univ, implies_true, and_true,
      Equiv.sum_comp] using (Finset.mem_piAntidiag.mp α.property).1⟩
  invFun α := ⟨fun h => α.val (σ h), by
    simpa only [Finset.mem_piAntidiag, Finset.mem_univ, implies_true, and_true,
      Equiv.sum_comp] using (Finset.mem_piAntidiag.mp α.property).1⟩
  left_inv α := by apply Subtype.ext; funext h; simp
  right_inv α := by apply Subtype.ext; funext h; simp

theorem rename_innerWeight {n d : ℕ} (σ : Equiv.Perm (Fin n)) (α : InnerWeights n d) :
    MvPolynomial.rename σ (innerWeight n d α) =
      innerWeight n d (innerWeightsPerm σ α) := by
  unfold innerWeight
  rw [MvPolynomial.rename_monomial]
  have he : Finsupp.mapDomain σ (stripExponent α.val) =
      stripExponent (fun h => α.val (σ.symm h)) := by
    ext h
    simp [Finsupp.mapDomain_equiv_apply]
  rw [he]
  rfl

/-- The iterated symmetric-power weight polynomial is symmetric in its coordinates. -/
theorem plethysmWeight_isSymmetric (n d j : ℕ) :
    MvPolynomial.IsSymmetric (plethysmWeight n d j) := by
  intro σ
  unfold plethysmWeight
  change (MvPolynomial.rename σ).toRingHom (completeWeight (innerWeight n d) j) = _
  rw [completeWeight_map]
  change completeWeight (fun α => MvPolynomial.rename σ (innerWeight n d α)) j = _
  simp_rw [rename_innerWeight]
  exact completeWeight_equiv (innerWeightsPerm σ) (innerWeight n d) j

/-- Coordinate permutations act on an alternant by their sign. -/
theorem rename_stripAlternant {n : ℕ} (σ : Equiv.Perm (Fin n)) (u : Fin n → ℕ) :
    MvPolynomial.rename σ (stripAlternant u) =
      MvPolynomial.C (Equiv.Perm.sign σ : ℤ) * stripAlternant u := by
  rw [stripAlternant_eq_det, AlgHom.map_det]
  have he : (Matrix.map (Matrix.of fun k h => (MvPolynomial.X h : MvPolynomial (Fin n) ℤ) ^ u k)
        (MvPolynomial.rename σ)) =
      (Matrix.of fun k h => (MvPolynomial.X h : MvPolynomial (Fin n) ℤ) ^ u k).submatrix id σ := by
    ext k h
    simp
  change ((Matrix.of fun k h => (MvPolynomial.X h : MvPolynomial (Fin n) ℤ) ^ u k).map
    (MvPolynomial.rename σ)).det = _
  rw [he, Matrix.det_permute']
  rfl

/-- Alternating coefficients transform by the sign of a coordinate permutation. -/
theorem coeff_symmetric_mul_alternant_perm {n : ℕ} {p : MvPolynomial (Fin n) ℤ}
    (hp : p.IsSymmetric) (u l : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) :
    (p * stripAlternant u).coeff (stripExponent (fun h => l (σ h))) =
      (Equiv.Perm.sign σ : ℤ) * (p * stripAlternant u).coeff (stripExponent l) := by
  have he : Finsupp.mapDomain σ (stripExponent (fun h => l (σ h))) = stripExponent l := by
    ext h
    simp [Finsupp.mapDomain_equiv_apply]
  have h := MvPolynomial.coeff_rename_mapDomain σ σ.injective
    (p * stripAlternant u) (stripExponent (fun h => l (σ h)))
  rw [he, map_mul, hp σ, rename_stripAlternant, ← mul_assoc,
    mul_comm p (MvPolynomial.C _), mul_assoc, MvPolynomial.coeff_C_mul] at h
  exact h.symm

/-- Repeated exponents have zero alternating coefficient. -/
theorem coeff_symmetric_mul_alternant_repeat {n : ℕ} {p : MvPolynomial (Fin n) ℤ}
    (hp : p.IsSymmetric) (u l : Fin n → ℕ) {a b : Fin n}
    (hab : a ≠ b) (hl : l a = l b) :
    (p * stripAlternant u).coeff (stripExponent l) = 0 := by
  have he : (fun h => l (Equiv.swap a b h)) = l := by
    funext h
    by_cases ha : h = a
    · subst h; simp [hl]
    by_cases hb : h = b
    · subst h; simp [hl]
    simp [Equiv.swap_apply_of_ne_of_ne ha hb]
  have h := coeff_symmetric_mul_alternant_perm hp u l (Equiv.swap a b)
  rw [he, Equiv.Perm.sign_swap hab] at h
  simp only [Units.val_neg, Units.val_one, neg_mul, one_mul] at h
  omega

/-- Staircase exponent for the Weyl denominator. -/
def weightStaircase (n : ℕ) (h : Fin n) : ℕ := n - 1 - h.val

/-- The shifted alternating coefficient calculated by the finite comparison. -/
def alternantCoefficient (n d j : ℕ) (l : Fin n → ℕ) : ℤ :=
  (plethysmWeight n d j * stripAlternant (weightStaircase n)).coeff (stripExponent l)

theorem alternantCoefficient_perm (n d j : ℕ) (l : Fin n → ℕ)
    (σ : Equiv.Perm (Fin n)) :
    alternantCoefficient n d j (fun h => l (σ h)) =
      (Equiv.Perm.sign σ : ℤ) * alternantCoefficient n d j l :=
  coeff_symmetric_mul_alternant_perm (plethysmWeight_isSymmetric n d j) _ _ _

theorem alternantCoefficient_repeat (n d j : ℕ) (l : Fin n → ℕ)
    {a b : Fin n} (hab : a ≠ b) (hl : l a = l b) :
    alternantCoefficient n d j l = 0 :=
  coeff_symmetric_mul_alternant_repeat (plethysmWeight_isSymmetric n d j) _ _ hab hl


/-- The Adams step is a finite sum of all admissible exponent removals. -/
theorem coeff_hAdams_mul {n : ℕ} (i d : ℕ) (p : MvPolynomial (Fin n) ℤ)
    (l : Fin n → ℕ) :
    (hAdams n i d * p).coeff (stripExponent l) =
      ∑ α ∈ Finset.piAntidiag Finset.univ d,
        if ∀ h, i * α h ≤ l h then
          p.coeff (stripExponent (fun h => l h - i * α h)) else 0 := by
  classical
  simp only [hAdams, Finset.sum_mul, MvPolynomial.coeff_sum,
    MvPolynomial.coeff_monomial_mul', one_mul]
  apply Finset.sum_congr rfl
  intro α hα
  have he : stripExponent (fun h => i * α h) ≤ stripExponent l ↔
      ∀ h, i * α h ≤ l h := by
    change (∀ h, stripExponent (fun h => i * α h) h ≤ stripExponent l h) ↔ _
    simp
  have hd : stripExponent l - stripExponent (fun h => i * α h) =
      stripExponent (fun h => l h - i * α h) := by
    ext h
    simp
  simp only [he, hd]

/-- Newton's identity after extracting a shifted alternating coefficient. -/
theorem alternantCoefficient_newton (n d j : ℕ) (l : Fin n → ℕ) :
    (j + 1 : ℤ) * alternantCoefficient n d (j + 1) l =
      ∑ i ∈ Finset.range (j + 1),
        (hAdams n (i + 1) d *
          (plethysmWeight n d (j - i) * stripAlternant (weightStaircase n))).coeff
            (stripExponent l) := by
  classical
  have h := congrArg (fun p : MvPolynomial (Fin n) ℤ =>
    (p * stripAlternant (weightStaircase n)).coeff (stripExponent l))
      (plethysmWeight_newton n d j)
  have hc : (j + 1 : MvPolynomial (Fin n) ℤ) = MvPolynomial.C (j + 1 : ℤ) := by simp
  rw [mul_assoc, hc, MvPolynomial.coeff_C_mul] at h
  simpa only [alternantCoefficient, Finset.sum_mul, MvPolynomial.coeff_sum, mul_assoc,
    Nat.cast_add, Nat.cast_one] using h

/-- The semantic Newton equation in the unoptimized finite allocation form. -/
theorem alternantCoefficient_newton_allocations (n d j : ℕ) (l : Fin n → ℕ) :
    (j + 1 : ℤ) * alternantCoefficient n d (j + 1) l =
      ∑ i ∈ Finset.range (j + 1),
        ∑ α ∈ Finset.piAntidiag Finset.univ d,
          if ∀ h, (i + 1) * α h ≤ l h then
            alternantCoefficient n d (j - i) (fun h => l h - (i + 1) * α h) else 0 := by
  rw [alternantCoefficient_newton]
  apply Finset.sum_congr rfl
  intro i hi
  exact coeff_hAdams_mul (i + 1) d _ l


/-- A complete homogeneous alphabet has the expected total coordinate degree. -/
theorem plethysmWeight_isHomogeneous (n d j : ℕ) :
    (plethysmWeight n d j).IsHomogeneous (d * j) := by
  classical
  have hα (α : InnerWeights n d) : (innerWeight n d α).IsHomogeneous d := by
    apply MvPolynomial.isHomogeneous_monomial
    simpa [Finsupp.degree_eq_sum] using (Finset.mem_piAntidiag.mp α.property).1
  unfold plethysmWeight
  rw [completeWeight_eq_sum_piAntidiag]
  apply MvPolynomial.IsHomogeneous.sum
  intro m hm
  have hsum := (Finset.mem_piAntidiag.mp hm).1
  have hp := MvPolynomial.IsHomogeneous.prod Finset.univ
    (fun α : InnerWeights n d => innerWeight n d α ^ m α) (fun α => d * m α)
      (fun α _ => (hα α).pow (m α))
  simpa only [← Finset.mul_sum, hsum] using hp

theorem stripAlternant_isHomogeneous {n : ℕ} (u : Fin n → ℕ) :
    (stripAlternant u).IsHomogeneous (∑ h, u h) := by
  classical
  apply MvPolynomial.IsHomogeneous.sum
  intro σ hσ
  apply MvPolynomial.isHomogeneous_monomial
  simp [Finsupp.degree_eq_sum, Equiv.sum_comp]

/-- Shifted coefficients outside the prescribed total degree vanish. -/
theorem alternantCoefficient_wrong_degree (n d j : ℕ) (l : Fin n → ℕ)
    (hl : (∑ h, l h) ≠ d * j + ∑ h, weightStaircase n h) :
    alternantCoefficient n d j l = 0 := by
  apply ((plethysmWeight_isHomogeneous n d j).mul
    (stripAlternant_isHomogeneous (weightStaircase n))).coeff_eq_zero
  simpa [Finsupp.degree_eq_sum] using hl

/-- Distinct decreasing exponents normalize the alternant basis. -/
theorem coeff_stripAlternant_strict {n : ℕ} (u l : Fin n → ℕ)
    (hu : StrictAnti u) (hl : StrictAnti l) :
    (stripAlternant u).coeff (stripExponent l) = if u = l then 1 else 0 := by
  classical
  unfold stripAlternant
  rw [MvPolynomial.coeff_sum, Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
  · simp [MvPolynomial.coeff_monomial, stripExponent_inj]
  · intro σ hσ hne
    rw [MvPolynomial.coeff_monomial]
    split_ifs with he
    · have htuple := stripExponent_inj.mp he
      have hmono : StrictMono σ := by
        intro a b hab
        apply hu.lt_iff_gt.mp
        rw [congrFun htuple b, congrFun htuple a]
        exact hl hab
      have hid := hmono.eq_id
      exact (hne (Equiv.ext (fun a => congrFun hid a))).elim
    · rfl
  · simp

theorem weightStaircase_strictAnti (n : ℕ) : StrictAnti (weightStaircase n) := by
  intro a b hab
  have ha := a.isLt
  have hb := b.isLt
  change a.val < b.val at hab
  simp only [weightStaircase]
  omega

/-- The zero layer is the normalized Weyl denominator. -/
theorem alternantCoefficient_zero_of_strictAnti (n d : ℕ) (l : Fin n → ℕ)
    (hl : StrictAnti l) :
    alternantCoefficient n d 0 l = if l = weightStaircase n then 1 else 0 := by
  simpa [alternantCoefficient, plethysmWeight_zero, eq_comm] using
    coeff_stripAlternant_strict (weightStaircase n) l (weightStaircase_strictAnti n) hl


/-- Finite Newton certificates determine every shifted coefficient uniquely. -/
theorem alternantCoefficient_eq_of_newton (n d top : ℕ)
    (F : ℕ → (Fin n → ℕ) → ℤ)
    (hzero : ∀ l, F 0 l = alternantCoefficient n d 0 l)
    (hstep : ∀ j < top, ∀ l,
      (j + 1 : ℤ) * F (j + 1) l =
        ∑ i ∈ Finset.range (j + 1), ∑ α ∈ Finset.piAntidiag Finset.univ d,
          if ∀ h, (i + 1) * α h ≤ l h then
            F (j - i) (fun h => l h - (i + 1) * α h) else 0)
    (j : ℕ) (hj : j ≤ top) (l : Fin n → ℕ) :
    F j l = alternantCoefficient n d j l := by
  classical
  induction j using Nat.strong_induction_on generalizing l with
  | h j ih =>
    cases j with
    | zero => exact hzero l
    | succ j =>
      have hpos : (j + 1 : ℤ) ≠ 0 := by omega
      apply mul_left_cancel₀ hpos
      rw [hstep j (by omega), alternantCoefficient_newton_allocations]
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro α hα
      split_ifs
      · apply ih (j - i) (by omega) (by omega)
      · rfl


section SymmetricPowerModel
variable {A V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The upstream symmetric-power submodule is the power of its degree-one piece. -/
theorem symPowSubmodule_eq_pow (n : ℕ) :
    symPowSubmodule n V = symPowSubmodule 1 V ^ n := by
  induction n with
  | zero =>
    have hr : Set.range (symMonomialRaw 0 V) = {1} := by
      ext x
      simp [symMonomialRaw, eq_comm]
    simp [symPowSubmodule, hr, Submodule.one_eq_span]
  | succ n ih =>
    rw [← symPowSubmodule_mul n 1, ih, pow_succ]

/-- Under polynomial coordinates, the upstream model is exactly the homogeneous piece. -/
theorem map_symPowSubmodule (b : Module.Basis A ℂ V) (n : ℕ) :
    (symPowSubmodule n V).map (SymmetricAlgebra.equivMvPolynomial b).toLinearMap =
      MvPolynomial.homogeneousSubmodule A ℂ n := by
  have h1 : (symPowSubmodule 1 V).map
      (SymmetricAlgebra.equivMvPolynomial b).toLinearMap =
      MvPolynomial.homogeneousSubmodule A ℂ 1 := by
    have hr : Set.range (symMonomialRaw 1 V) =
        Set.range (SymmetricAlgebra.ι ℂ V) := by
      ext x
      constructor
      · rintro ⟨v, rfl⟩
        exact ⟨v 0, by simp [symMonomialRaw]⟩
      · rintro ⟨v, rfl⟩
        exact ⟨fun _ => v, by simp [symMonomialRaw]⟩
    have hm : (SymmetricAlgebra.equivMvPolynomial b).toLinearMap.comp
        (SymmetricAlgebra.ι ℂ V) = b.constr ℂ MvPolynomial.X := by
      apply b.ext
      intro a
      simp
    rw [symPowSubmodule, hr, Submodule.map_span, ← Set.range_comp]
    change Submodule.span ℂ (Set.range ((SymmetricAlgebra.equivMvPolynomial b).toLinearMap.comp
      (SymmetricAlgebra.ι ℂ V))) = _
    rw [hm]
    rw [← LinearMap.coe_range, Submodule.span_eq, b.constr_range,
      MvPolynomial.homogeneousSubmodule_one_eq_span_X]
  change (symPowSubmodule 1 V).map
    (SymmetricAlgebra.equivMvPolynomial b).toAlgHom.toLinearMap = _ at h1
  change (symPowSubmodule n V).map
    (SymmetricAlgebra.equivMvPolynomial b).toAlgHom.toLinearMap = _
  rw [symPowSubmodule_eq_pow, Submodule.map_pow, h1,
    MvPolynomial.homogeneousSubmodule_one_pow]

/-- Polynomial coordinates for the upstream homogeneous symmetric-power model. -/
def symPowPolynomialEquiv (b : Module.Basis A ℂ V) (n : ℕ) :
    SymPow n V ≃ₗ[ℂ] MvPolynomial.homogeneousSubmodule A ℂ n :=
  ((SymmetricAlgebra.equivMvPolynomial b).toLinearEquiv.submoduleMap
    (symPowSubmodule n V)).trans
      (LinearEquiv.ofEq _ _ (map_symPowSubmodule b n))

@[simp] theorem symPowPolynomialEquiv_coe (b : Module.Basis A ℂ V) (n : ℕ)
    (x : SymPow n V) :
    (symPowPolynomialEquiv b n x : MvPolynomial A ℂ) =
      SymmetricAlgebra.equivMvPolynomial b x := rfl

/-- Exponents indexing a homogeneous monomial basis. -/
abbrev DegreeExponent (A : Type*) (n : ℕ) := {m : A →₀ ℕ // m.degree = n}

instance degreeExponentFintype [Finite A] (n : ℕ) : Fintype (DegreeExponent A n) :=
  (Finsupp.finite_of_degree_eq n).fintype

/-- Monomial coordinates on a homogeneous polynomial piece. -/
def homogeneousBasis (A : Type*) (n : ℕ) :
    Module.Basis (DegreeExponent A n) ℂ (MvPolynomial.homogeneousSubmodule A ℂ n) :=
  (MvPolynomial.basisRestrictSupport ℂ {m : A →₀ ℕ | m.degree = n}).map
    (LinearEquiv.ofEq _ _
      (MvPolynomial.homogeneousSubmodule_eq_finsupp_supported A ℂ n).symm)

@[simp] theorem homogeneousBasis_coe (n : ℕ) (m : DegreeExponent A n) :
    (homogeneousBasis A n m : MvPolynomial A ℂ) = MvPolynomial.monomial m.val 1 := by
  classical
  change AddMonoidAlgebra.ofCoeff
    ((Finsupp.supportedEquivFinsupp {m : A →₀ ℕ | m.degree = n}).symm
      (Finsupp.single m 1)).val = _
  simp only [Finsupp.supportedEquivFinsupp_symm_single]
  rfl

/-- A homogeneous monomial basis of the actual upstream symmetric power. -/
def symPowBasis (b : Module.Basis A ℂ V) (n : ℕ) :
    Module.Basis (DegreeExponent A n) ℂ (SymPow n V) :=
  (homogeneousBasis A n).map (symPowPolynomialEquiv b n).symm

@[simp] theorem symPowBasis_polynomial (b : Module.Basis A ℂ V) (n : ℕ)
    (m : DegreeExponent A n) :
    SymmetricAlgebra.equivMvPolynomial b (symPowBasis b n m : SymmetricAlgebra ℂ V) =
      MvPolynomial.monomial m.val 1 := by
  change (symPowPolynomialEquiv b n (symPowBasis b n m) : MvPolynomial A ℂ) = _
  simp [symPowBasis]

/-- Eigenvalues on monomials are the products of the eigenvalues on their factors. -/
theorem symPowBasis_eigen (b : Module.Basis A ℂ V) (f : V →ₗ[ℂ] V) (w : A → ℂ)
    (hf : ∀ a, f (b a) = w a • b a) (n : ℕ) (m : DegreeExponent A n) :
    symPowMap n f (symPowBasis b n m) =
      (m.val.prod fun a k => w a ^ k) • symPowBasis b n m := by
  apply Subtype.ext
  apply (SymmetricAlgebra.equivMvPolynomial b).injective
  simp only [symPowMap_coe, Submodule.coe_smul, map_smul, symPowBasis_polynomial]
  have hm : (symPowBasis b n m : SymmetricAlgebra ℂ V) =
      (SymmetricAlgebra.equivMvPolynomial b).symm (MvPolynomial.monomial m.val 1) := by
    apply (SymmetricAlgebra.equivMvPolynomial b).injective
    simp
  rw [hm, MvPolynomial.monomial_eq]
  simp only [map_one, one_mul, map_finsuppProd, map_pow,
    SymmetricAlgebra.equivMvPolynomial_symm_X, symAlgMap_ι, hf, map_smul,
    SymmetricAlgebra.equivMvPolynomial_ι_apply]
  simp only [smul_pow, Finsupp.prod, Finset.prod_smul]

/-- The product generating series enumerates all homogeneous exponent vectors once. -/
theorem completeWeight_eq_sum_degreeExponent {R : Type*} [CommRing R]
    [Fintype A] (w : A → R) (n : ℕ) :
    completeWeight w n = ∑ m : DegreeExponent A n, m.val.prod (fun a k => w a ^ k) := by
  classical
  let e : ↥(Finset.finsuppAntidiag (Finset.univ : Finset A) n) ≃ DegreeExponent A n :=
    { toFun := fun m => ⟨m.val, by
        simpa [Finsupp.degree_eq_sum] using (Finset.mem_finsuppAntidiag.mp m.property).1⟩
      invFun := fun m => ⟨m.val, by
        simpa [Finset.mem_finsuppAntidiag, ← Finsupp.degree_eq_sum] using m.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  unfold completeWeight completeSeries
  rw [PowerSeries.coeff_prod]
  simp only [coeff_weightGeom]
  rw [← Finset.sum_coe_sort]
  exact Fintype.sum_equiv e _ _ (fun m => by simp [e, Finsupp.prod_fintype])

/-- Trace of a diagonal action on the actual symmetric-power model. -/
theorem trace_symPowMap (b : Module.Basis A ℂ V) [Fintype A]
    (f : V →ₗ[ℂ] V) (w : A → ℂ) (hf : ∀ a, f (b a) = w a • b a) (n : ℕ) :
    LinearMap.trace ℂ (SymPow n V) (symPowMap n f) = completeWeight w n := by
  classical
  rw [LinearMap.trace_eq_matrix_trace ℂ (symPowBasis b n),
    completeWeight_eq_sum_degreeExponent]
  simp [Matrix.trace, LinearMap.toMatrix_apply, symPowBasis_eigen b f w hf]

end SymmetricPowerModel


/-- Identify degree exponents with the finite alphabet enumerated by the executable. -/
def innerExponentEquiv (n d : ℕ) : DegreeExponent (Fin n) d ≃ InnerWeights n d where
  toFun m := ⟨m.val, by simp [Finset.mem_piAntidiag, ← Finsupp.degree_eq_sum, m.property]⟩
  invFun m := ⟨stripExponent m.val, by
    simpa [Finsupp.degree_eq_sum] using (Finset.mem_piAntidiag.mp m.property).1⟩
  left_inv m := by apply Subtype.ext; ext a; simp
  right_inv m := rfl

/-- Evaluate an integer weight polynomial on a complex diagonal. -/
def weightEval {n : ℕ} (z : Fin n → ℂ) : MvPolynomial (Fin n) ℤ →+* ℂ :=
  MvPolynomial.eval₂Hom (Int.castRingHom ℂ) z

/-- The polynomial used in the finite comparison is the diagonal character of the
actual iterated symmetric-power module. -/
theorem trace_plethysmWeight {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (b : Module.Basis (Fin n) ℂ V) (f : V →ₗ[ℂ] V) (z : Fin n → ℂ)
    (hf : ∀ a, f (b a) = z a • b a) (d j : ℕ) :
    LinearMap.trace ℂ (SymPow j (SymPow d V)) (symPowMap j (symPowMap d f)) =
      weightEval z (plethysmWeight n d j) := by
  classical
  let B := (symPowBasis b d).reindex (innerExponentEquiv n d)
  have he (α : InnerWeights n d) :
      weightEval z (innerWeight n d α) =
        (((innerExponentEquiv n d).symm α).val.prod fun a k => z a ^ k) := by
    change weightEval z (innerWeight n d α) =
      (stripExponent α.val).prod (fun a k => z a ^ k)
    simp [weightEval, innerWeight, MvPolynomial.eval₂_monomial]
  have hB : ∀ α, symPowMap d f (B α) =
      weightEval z (innerWeight n d α) • B α := by
    intro α
    rw [he]
    simpa only [B, Module.Basis.reindex_apply] using
      symPowBasis_eigen b f z hf d ((innerExponentEquiv n d).symm α)
  rw [trace_symPowMap B _ _ hB j]
  exact (completeWeight_map (weightEval z) (innerWeight n d) j).symm


end
end Foulkes.Finite
