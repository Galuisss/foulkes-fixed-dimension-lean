import Foulkes.MarkedBinary.JetResidues
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.MvPolynomial.Division

namespace Foulkes.MarkedBinary

open Finset MvPolynomial
open scoped BigOperators Classical
noncomputable section

private theorem product_prime_powers_dvd {R E : Type*} [CommRing R] [IsDomain R]
    (p : E → R) (m : ℕ) (hp : ∀ e, Prime (p e))
    (hpair : ∀ e f, e ≠ f → ¬p e ∣ p f) {P : R} (hP : ∀ e, p e ^ m ∣ P)
    (S : Finset E) : (∏ e ∈ S, p e ^ m) ∣ P := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert e S he ih =>
    obtain ⟨q,hq⟩ := ih
    have hnot : ¬p e ∣ ∏ f ∈ S, p f ^ m := by
      apply (hp e).not_dvd_finsetProd
      intro f hf h
      exact hpair e f (fun h => he (h ▸ hf)) ((hp e).dvd_of_dvd_pow h)
    have hm : p e ^ m ∣ q :=
      (hp e).pow_dvd_of_dvd_mul_left m hnot (hq ▸ hP e)
    rw [Finset.prod_insert he, hq, mul_comm (p e ^ m)]
    exact mul_dvd_mul_left _ hm

/-- A weighted sum with zero total residue has no pole at prime powers supported
on pairs whose weights agree modulo those powers. -/
theorem residue_numerator_dvd {R ι E : Type*} [CommRing R] [IsDomain R] [Fintype ι] [Fintype E]
    (u v : E → ι) (p : E → R) (m : ℕ) (g t : ι → R)
    (hprime : ∀ e, Prime (p e))
    (hcoprime : ∀ e f, e ≠ f → ¬p e ∣ p f)
    (ht : (∑ i, t i) = 0)
    (hpair : ∀ e, p e ^ m ∣ g (u e) - g (v e))
    (hsupport : ∀ e i, i ≠ u e → i ≠ v e → p e ^ m ∣ t i) :
    (∏ e, p e ^ m) ∣ ∑ i, g i * t i := by
  apply product_prime_powers_dvd p m hprime hcoprime _ univ
  intro e
  have he : (∑ i, g i * t i) = ∑ i, (g i-g (v e))*t i := by
    simp only [sub_mul, sum_sub_distrib, ← mul_sum, ht, mul_zero, sub_zero]
  rw [he]
  apply Finset.dvd_sum
  intro i _
  by_cases hu : i = u e
  · exact dvd_mul_of_dvd_left (hu ▸ hpair e) _
  by_cases hv : i = v e
  · simp [hv]
  exact dvd_mul_of_dvd_right (hsupport e i hu hv) _

private def shearRoots {K V : Type*} [CommRing K] (i j : V) (s : K) :
    MvPolynomial V K →ₐ[K] MvPolynomial V K :=
  aeval (fun k => if k = i then X k + C s * X j else X k)

private theorem shearRoots_cancel {K V : Type*} [CommRing K] {i j : V} (hij : i ≠ j) (s : K) :
    (shearRoots i j s).comp (shearRoots i j (-s)) = AlgHom.id K _ := by
  ext k
  by_cases hk : k = i
  · subst k
    simp [shearRoots, hij.symm]
  · simp [shearRoots, hk]

private def shearRootsEquiv {K V : Type*} [CommRing K] {i j : V} (hij : i ≠ j) (s : K) :
    MvPolynomial V K ≃ₐ[K] MvPolynomial V K :=
  AlgEquiv.ofAlgHom (shearRoots i j s) (shearRoots i j (-s))
    (shearRoots_cancel hij s) (by simpa only [neg_neg] using shearRoots_cancel hij (-s))

theorem rootDifference_prime {K V : Type*} [Field K] {i j : V} (hij : i ≠ j) :
    Prime (X i-X j : MvPolynomial V K) := by
  let e := shearRootsEquiv hij (-1 : K)
  have h : e (X i) = X i-X j := by
    change shearRoots i j (-1) (X i) = _
    simp [shearRoots, sub_eq_add_neg]
  rw [← h]
  exact (MulEquiv.prime_iff e.toMulEquiv).mpr (X_prime (i:=i))

private def collideRoots {K V : Type*} [CommRing K] (i j : V) :
    MvPolynomial V K →ₐ[K] MvPolynomial V K :=
  aeval (fun k => if k=i then X j else X k)

theorem rootDifference_not_dvd_of_increasing {K V : Type*} [Field K] [LinearOrder V]
    {i j k l : V} (hij : i < j) (hkl : k < l) (h : (i,j) ≠ (k,l)) :
    ¬ (X i-X j : MvPolynomial V K) ∣ X k-X l := by
  rintro ⟨q,hq⟩
  let f : MvPolynomial V K →ₐ[K] MvPolynomial V K := collideRoots i j
  have hzero : f (X i-X j) = 0 := by simp [f, collideRoots, hij.ne']
  have he : f (X k-X l) = 0 := by rw [hq,map_mul,hzero,zero_mul]
  have hh : (if k=i then j else k) = (if l=i then j else l) := by
    rw [show f (X k-X l) =
      (X (if k=i then j else k)-X (if l=i then j else l) : MvPolynomial V K) by
        by_cases hk : k = i <;> by_cases hl : l = i <;> simp [f, collideRoots, hk, hl]] at he
    exact X_injective (sub_eq_zero.mp he)
  by_cases hk : k = i
  · subst k
    have hjl : j = l := by simpa [hkl.ne'] using hh
    exact h (by simp [hjl])
  · by_cases hl : l = i
    · subst l
      have hkj : k = j := by simpa [hk] using hh
      exact (not_lt_of_ge hij.le) (hkj ▸ hkl)
    · exact hkl.ne (by simpa [hk, hl] using hh)

/-- Cubic root differences indexed by increasing pairs are pairwise relatively
prime. The same statement holds for arbitrary powers. -/
theorem pairwise_rootDifference_pow {K V : Type*} [Field K] [LinearOrder V] (n : ℕ) :
    Pairwise (fun p q : {p : V × V // p.1 < p.2} => IsRelPrime
      ((X p.val.1-X p.val.2 : MvPolynomial V K)^n)
      ((X q.val.1-X q.val.2 : MvPolynomial V K)^n)) := by
  intro p q h
  have hd : p.val ≠ q.val := fun he => h (Subtype.ext he)
  exact ((rootDifference_prime (K:=K) p.property.ne).irreducible.isRelPrime_iff_not_dvd.mpr
    (rootDifference_not_dvd_of_increasing p.property q.property hd)).pow

end
end Foulkes.MarkedBinary
