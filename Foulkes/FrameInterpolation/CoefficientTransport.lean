module

public import Foulkes.FrameInterpolation.StandardFrame
public import Mathlib.Algebra.MvPolynomial.Equiv

@[expose] public noncomputable section

open MvPolynomial

namespace Foulkes.FrameInterpolation

variable {R A B : Type*} [CommSemiring R]

theorem coeff_commAlgEquiv (P : MvPolynomial A (MvPolynomial B R))
    (d : A →₀ ℕ) (e : B →₀ ℕ) :
    ((commAlgEquiv R A B P).coeff e).coeff d = (P.coeff d).coeff e := by
  classical
  induction P using MvPolynomial.induction_on' with
  | add P Q hP hQ =>
    simp [hP, hQ]
  | monomial f Q =>
    induction Q using MvPolynomial.induction_on' with
    | add Q S hQ hS =>
      rw [map_add, map_add]
      simp [hQ, hS]
    | monomial g r =>
      have h : commAlgEquiv R A B (monomial f (monomial g r)) = monomial g (monomial f r) :=
        AddMonoidAlgebra.commAlgEquiv_single_single (R := R) f g r
      rw [h]
      by_cases hf : f = d <;> by_cases hg : g = e <;>
        simp [MvPolynomial.coeff_monomial, hf, hg]

theorem coeff_sumAlgEquiv (P : MvPolynomial (A ⊕ B) R) (d : A →₀ ℕ) (e : B →₀ ℕ) :
    ((sumAlgEquiv R A B P).coeff d).coeff e = P.coeff (d.sumElim e) := by
  classical
  induction P using MvPolynomial.induction_on' with
  | add P Q hP hQ =>
    simp [hP, hQ]
  | monomial f r =>
    obtain ⟨⟨fl, fr⟩, rfl⟩ := (Finsupp.sumFinsuppAddEquivProdFinsupp
      (M := ℕ) (α := A) (β := B)).symm.surjective f
    change ((sumAlgEquiv R A B (monomial (fl.sumElim fr) r)).coeff d).coeff e =
      (monomial (fl.sumElim fr) r).coeff (d.sumElim e)
    have h : sumAlgEquiv R A B (monomial (fl.sumElim fr) r) = monomial fl (monomial fr r) := by
      change AddMonoidAlgebra.curryAlgEquiv R
        (AddMonoidAlgebra.domCongr R R Finsupp.sumFinsuppAddEquivProdFinsupp
          (AddMonoidAlgebra.single (Finsupp.sumFinsuppAddEquivProdFinsupp.symm (fl, fr)) r)) =
        AddMonoidAlgebra.single fl (AddMonoidAlgebra.single fr r)
      rw [AddMonoidAlgebra.domCongr_single, AddEquiv.apply_symm_apply,
        AddMonoidAlgebra.curryAlgEquiv_single]
    rw [h]
    have hiff : fl.sumElim fr = d.sumElim e ↔ fl = d ∧ fr = e := by
      change Finsupp.sumFinsuppAddEquivProdFinsupp.symm (fl, fr) =
        Finsupp.sumFinsuppAddEquivProdFinsupp.symm (d, e) ↔ _
      rw [AddEquiv.apply_eq_iff_eq, Prod.mk.injEq]
    rw [MvPolynomial.coeff_monomial (d.sumElim e) (fl.sumElim fr)]
    simp only [hiff]
    by_cases hall : fl = d <;> by_cases harr : fr = e <;>
      simp [MvPolynomial.coeff_monomial, hall, harr]

section Tagging

variable {T : Type*}

/-- Attach a monomial tag to every occurrence of a visible variable. -/
def tagVariables (ν : B → T →₀ ℕ) :
    MvPolynomial B (MvPolynomial T R) →+* MvPolynomial B (MvPolynomial T R) :=
  eval₂Hom C fun k => C (monomial (ν k) 1) * X k

def tagExponent (ν : B → T →₀ ℕ) (d : B →₀ ℕ) : T →₀ ℕ :=
  d.sum fun k n => n • ν k

theorem tagVariables_monomial (ν : B → T →₀ ℕ) (d : B →₀ ℕ) (r : MvPolynomial T R) :
    tagVariables ν (monomial d r) = monomial d (r * monomial (tagExponent ν d) 1) := by
  simp only [tagVariables, coe_eval₂Hom, eval₂_monomial, Finsupp.prod, mul_pow,
    ← map_pow, monomial_pow, one_pow]
  rw [Finset.prod_mul_distrib, ← map_prod, ← monomial_sum_one]
  change C r * (C (monomial (tagExponent ν d) 1) * (d.prod fun k n => X k ^ n)) = _
  rw [← monic_monomial_eq, ← mul_assoc, ← map_mul, C_mul_monomial, mul_one]

theorem coeff_tagVariables (ν : B → T →₀ ℕ) (P : MvPolynomial B (MvPolynomial T R))
    (d : B →₀ ℕ) :
    (tagVariables ν P).coeff d = P.coeff d * monomial (tagExponent ν d) 1 := by
  classical
  induction P using MvPolynomial.induction_on' with
  | add P Q hP hQ => simp [hP, hQ, add_mul]
  | monomial f r =>
    rw [tagVariables_monomial, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    split_ifs with h
    · subst f
      rfl
    · simp

/-- After reordering the coefficient rings, the effect of the tags is to shift
the auxiliary exponent by the tags of the visible monomial. -/
theorem coeff_taggedPolynomial (ν : B → T →₀ ℕ) (f : A → T)
    (P : MvPolynomial B (MvPolynomial A R)) (d : B →₀ ℕ) (t : T →₀ ℕ) :
    ((commAlgEquiv R B T (tagVariables ν (MvPolynomial.map (rename f : MvPolynomial A R →ₐ[R] MvPolynomial T R).toRingHom P))).coeff t).coeff d =
      (rename f (P.coeff d) * monomial (tagExponent ν d) 1).coeff t := by
  rw [coeff_commAlgEquiv, coeff_tagVariables, MvPolynomial.coeff_map]
  rfl

end Tagging

end Foulkes.FrameInterpolation
