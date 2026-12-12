import Mathlib

namespace Foulkes.Finite

noncomputable section
open scoped BigOperators

variable {A R : Type*} [CommRing R]

/-- The geometric series with ratio `w`. -/
def weightGeom (w : R) : PowerSeries R := PowerSeries.mk fun k => w ^ k

@[simp] theorem coeff_weightGeom (w : R) (k : ℕ) :
    PowerSeries.coeff k (weightGeom w) = w ^ k := by
  simp [weightGeom]

theorem weightGeom_mul (w : R) :
    weightGeom w * (1 - PowerSeries.C w * PowerSeries.X) = 1 := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => simp [weightGeom]
  | succ n =>
    rw [mul_sub, mul_one, ← mul_assoc, mul_comm (weightGeom w) (PowerSeries.C w),
      mul_assoc, map_sub, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_mul_X, coeff_weightGeom, coeff_weightGeom]
    simp [pow_succ, mul_comm]

theorem derivative_weightGeom (w : R) :
    PowerSeries.derivative (weightGeom w) =
      weightGeom w * (PowerSeries.C w * weightGeom w) := by
  have h := PowerSeries.derivative.leibniz_of_mul_eq_one (weightGeom_mul w)
  simpa [Derivation.leibniz, smul_eq_mul, pow_two, mul_assoc, mul_comm, mul_left_comm] using h

/-- Complete symmetric functions of a finite alphabet, in generating-series form. -/
def completeSeries [Fintype A] (w : A → R) : PowerSeries R :=
  ∏ a, weightGeom (w a)

def completeWeight [Fintype A] (w : A → R) (j : ℕ) : R :=
  PowerSeries.coeff j (completeSeries w)

def powerWeight [Fintype A] (w : A → R) (i : ℕ) : R := ∑ a, w a ^ i

@[simp] theorem completeWeight_zero [Fintype A] (w : A → R) :
    completeWeight w 0 = 1 := by
  simp [completeWeight, completeSeries, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]

theorem derivative_completeSeries [Fintype A] (w : A → R) :
    PowerSeries.derivative (completeSeries w) =
      completeSeries w * ∑ a, PowerSeries.C (w a) * weightGeom (w a) := by
  classical
  unfold completeSeries
  generalize (Finset.univ : Finset A) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Derivation.leibniz,
      derivative_weightGeom, ih]
    simp only [smul_eq_mul]
    ring

theorem completeWeight_map [Fintype A] {S : Type*} [CommRing S]
    (f : R →+* S) (w : A → R) (j : ℕ) :
    f (completeWeight w j) = completeWeight (fun a => f (w a)) j := by
  have hg (r : R) : PowerSeries.map f (weightGeom r) = weightGeom (f r) := by
    ext k
    simp [PowerSeries.coeff_map]
  unfold completeWeight completeSeries
  rw [← PowerSeries.coeff_map]
  simp only [map_prod, hg]

theorem completeWeight_equiv [Fintype A] {B : Type*} [Fintype B]
    (e : A ≃ B) (w : B → R) (j : ℕ) :
    completeWeight (fun a => w (e a)) j = completeWeight w j := by
  unfold completeWeight completeSeries
  exact congrArg (PowerSeries.coeff j) (e.prod_comp (fun a => weightGeom (w a)))

theorem completeWeight_eq_sum_piAntidiag [Fintype A] [DecidableEq A] (w : A → R) (j : ℕ) :
    completeWeight w j =
      ∑ m ∈ Finset.piAntidiag Finset.univ j, ∏ a, w a ^ m a := by
  classical
  unfold completeWeight completeSeries
  rw [PowerSeries.coeff_prod]
  simp only [coeff_weightGeom, Finset.finsuppAntidiag, Finset.sum_map]
  change (∑ x ∈ (Finset.piAntidiag (Finset.univ : Finset A) j).attach,
    ∏ a, w a ^ x.val a) = _
  exact Finset.sum_attach _ (fun m : A → ℕ => ∏ a, w a ^ m a)

/-- Our finite-alphabet complete function is mathlib's complete homogeneous function. -/
theorem completeWeight_eq_eval_hsymm [Fintype A] [DecidableEq A] (w : A → R) (j : ℕ) :
    completeWeight w j = MvPolynomial.eval w (MvPolynomial.hsymm A R j) := by
  classical
  rw [completeWeight_eq_sum_piAntidiag, ← Finset.map_sym_eq_piAntidiag,
    Finset.sym_univ, Finset.sum_map]
  simp only [MvPolynomial.hsymm, map_sum]
  apply Finset.sum_congr rfl
  intro m hm
  simp only [← Multiset.prod_hom', MvPolynomial.eval_X]
  rw [Finset.prod_multiset_map_count]
  change (∏ a, w a ^ (m : Multiset A).count a) =
    ∏ a ∈ (m : Multiset A).toFinset, w a ^ (m : Multiset A).count a
  exact (Finset.prod_subset (Finset.subset_univ _) (by
    intro a ha hnot
    have hn : a ∉ (m : Multiset A) := by simpa using hnot
    simp [Multiset.count_eq_zero.mpr hn])).symm

theorem completeWeight_eq_eval₂_hsymm [Fintype A] [DecidableEq A]
    {S : Type*} [CommRing S] (f : S →+* R) (w : A → R) (j : ℕ) :
    completeWeight w j = MvPolynomial.eval₂ f w (MvPolynomial.hsymm A S j) := by
  rw [completeWeight_eq_eval_hsymm, ← MvPolynomial.map_hsymm A S j f,
    MvPolynomial.eval_map]

/-- Newton's recurrence for the complete symmetric functions of any finite alphabet. -/
theorem completeWeight_newton [Fintype A] (w : A → R) (j : ℕ) :
    (j + 1 : R) * completeWeight w (j + 1) =
      ∑ i ∈ Finset.range (j + 1),
        powerWeight w (i + 1) * completeWeight w (j - i) := by
  classical
  have h := congrArg (PowerSeries.coeff j) (derivative_completeSeries w)
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  simp only [map_sum, PowerSeries.coeff_C_mul, coeff_weightGeom] at h
  rw [← Finset.sum_range_reflect] at h
  calc
    (j + 1 : R) * completeWeight w (j + 1) =
        ∑ i ∈ Finset.range (j + 1),
          PowerSeries.coeff (j - i) (completeSeries w) *
            ∑ a, w a * w a ^ (j - (j - i)) := by
      simpa [completeWeight, mul_comm] using h
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      have hi' : i ≤ j := by simpa using Finset.mem_range.mp hi
      rw [Nat.sub_sub_self hi']
      simp [powerWeight, completeWeight, pow_succ, mul_comm]

end
end Foulkes.Finite
