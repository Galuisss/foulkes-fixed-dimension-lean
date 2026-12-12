import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic

namespace Foulkes.MarkedBinary

open MvPolynomial Finset
open scoped Classical BigOperators
noncomputable section

variable {R : Type*} [CommRing R] {n : ℕ}

/-- Setting the distinguished homogeneous coordinate to one. -/
def dehomogenize : MvPolynomial (Fin (n+1)) R →ₐ[R] MvPolynomial (Fin n) R :=
  aeval (Fin.cons 1 MvPolynomial.X)

@[simp] theorem dehomogenize_X_zero :
    (dehomogenize (R:=R) (n:=n)) (X 0) = 1 := by
  simp [dehomogenize]

@[simp] theorem dehomogenize_rename (p : MvPolynomial (Fin n) R) :
    (dehomogenize (R:=R)) (rename Fin.succ p) = p := by
  have h : (dehomogenize (R:=R) (n:=n)).comp (rename Fin.succ) = AlgHom.id _ _ := by
    ext i
    simp [dehomogenize]
  exact DFunLike.congr_fun h p

theorem dehomogenize_eq_eval (p : MvPolynomial (Fin (n+1)) R) :
    dehomogenize p = (finSuccEquiv R n p).eval 1 := by
  have h : (dehomogenize (R:=R) (n:=n)).toRingHom =
      (Polynomial.evalRingHom 1).comp (finSuccEquiv R n).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [dehomogenize,finSuccEquiv_apply]
    · intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · simp [finSuccEquiv_X_zero]
      · simp [dehomogenize,finSuccEquiv_X_succ]
  exact DFunLike.congr_fun h p

/-- Homogenization to a specified degree in one new variable. -/
def homogeneousExtension (d : ℕ) (p : MvPolynomial (Fin n) R) : MvPolynomial (Fin (n+1)) R :=
  ∑ k ∈ range (d+1), X 0^(d-k) * rename Fin.succ (homogeneousComponent k p)

theorem homogeneousExtension_isHomogeneous (d : ℕ) (p : MvPolynomial (Fin n) R) :
    (homogeneousExtension d p).IsHomogeneous d := by
  apply IsHomogeneous.sum
  intro k hk
  have hk' : k ≤ d := by simpa using mem_range.mp hk
  have he := (isHomogeneous_X_pow (0 : Fin (n+1)) (d-k)).mul
    ((homogeneousComponent_isHomogeneous k p).rename_isHomogeneous (f:=Fin.succ))
  simpa [Nat.sub_add_cancel hk'] using he

theorem dehomogenize_homogeneousExtension {d : ℕ} (p : MvPolynomial (Fin n) R)
    (hp : p.totalDegree ≤ d) : dehomogenize (homogeneousExtension d p) = p := by
  simp only [homogeneousExtension,map_sum,map_mul,map_pow,dehomogenize_X_zero,one_pow,one_mul,
    dehomogenize_rename]
  refine Eq.trans ?_ (sum_homogeneousComponent p)
  symm
  apply sum_subset (range_mono (Nat.succ_le_succ hp))
  intro k hk hn
  exact homogeneousComponent_eq_zero k p (by simp only [mem_range,not_lt] at hk hn; omega)

/-- A fixed homogeneous degree injects into the affine chart at the
distinguished coefficient. -/
theorem eq_zero_of_dehomogenize_eq_zero {d : ℕ} (p : MvPolynomial (Fin (n+1)) R)
    (hp : p.IsHomogeneous d) (hz : dehomogenize p = 0) : p = 0 := by
  by_contra h₀
  let q := finSuccEquiv R n p
  have hq : q.natDegree ≤ d := by
    rw [natDegree_finSuccEquiv,← hp.totalDegree h₀]
    exact degreeOf_le_totalDegree _ _
  have he : (∑ i ∈ range (d+1), q.coeff i) = 0 := by
    rw [dehomogenize_eq_eval] at hz
    have hs := Polynomial.eval_eq_sum_range' (p:=q) (x:=1) (n:=d+1) (by omega : q.natDegree<d+1)
    simpa [q,hz] using hs.symm
  apply h₀
  apply (finSuccEquiv R n).injective
  rw [map_zero]
  apply Polynomial.ext
  intro i
  by_cases hi : i ≤ d
  · have hi' : d-i+i = d := Nat.sub_add_cancel hi
    have hci : (q.coeff i).IsHomogeneous (d-i) :=
      hp.finSuccEquiv_coeff_isHomogeneous i (d-i) (by omega)
    have hs := congrArg (homogeneousComponent (R:=R) (σ:=Fin n) (d-i)) he
    rw [map_sum,map_zero,Finset.sum_eq_single i] at hs
    · change homogeneousComponent (d-i) (q.coeff i) = 0 at hs
      have hh : homogeneousComponent (d-i) (q.coeff i) = q.coeff i := by
        ext m
        rw [coeff_homogeneousComponent]
        by_cases hd : m.degree = d-i
        · simp [hd]
        · simp [hd,hci.coeff_eq_zero hd]
      simpa only [hh,Polynomial.coeff_zero] using hs
    · intro j hj hji
      have hj' : j ≤ d := by simpa using mem_range.mp hj
      have hcj : (q.coeff j).IsHomogeneous (d-j) :=
        hp.finSuccEquiv_coeff_isHomogeneous j (d-j) (by omega)
      apply homogeneousComponent_eq_zero'
      intro m hm heq
      have hdeg : m.degree = d-j := by
        by_contra hn
        exact mem_support_iff.mp hm (hcj.coeff_eq_zero hn)
      omega
    · intro h
      exact False.elim (h (mem_range.mpr (by omega)))
  · rw [Polynomial.coeff_zero]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < i)

end
end Foulkes.MarkedBinary
