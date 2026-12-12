import Foulkes.Transition.AxisPolynomial
import Foulkes.Transition.BinomialDerivative

namespace Foulkes.FixedScale.CountCurve

open Finset Polynomial MvPolynomial Foulkes.Finite
open scoped BigOperators Classical
noncomputable section

/-- Spatial Weyl extraction kills an axis power beyond the total
number of boxes off the first row. -/
theorem extract_mul_axisPow_zero {r : ℕ} (x : Configuration r) (P : R r) (N : ℕ)
    (hN : x.tailSize < N) :
    extract x ((MvPolynomial.X 0 : R r)^N*P) = 0 := by
  let D : R r := realMap r (∏ i : Fin (r+2), (1-MvPolynomial.X i))
  let δ := weightStaircase (r+2)
  let V : R r := realMap r (stripAlternant δ)
  let m := stripExponent (fun i => x.rows i.succ+δ i)
  let E : R r := D*P
  have hV : V.IsHomogeneous (∑ i, δ i) :=
    (stripAlternant_isHomogeneous δ).map (Int.castRingHom ℝ)
  have hm : m.degree = x.tailSize+∑ i, δ i := by
    simp only [m,Finsupp.degree_eq_sum,stripExponent_apply,sum_add_distrib,Configuration.tailSize]
  change (D*((MvPolynomial.X 0)^N*P)*V).coeff m = 0
  rw [show D*((MvPolynomial.X 0)^N*P)*V = ((MvPolynomial.X 0)^N*E)*V by unfold E; ring,
    MvPolynomial.coeff_mul]
  apply sum_eq_zero
  intro ij hij
  by_cases h : ij.2.degree = ∑ i, δ i
  · have hd := congrArg Finsupp.degree (mem_antidiagonal.mp hij)
    rw [map_add,hm] at hd
    have hi : ij.1.degree = x.tailSize := by omega
    rw [MvPolynomial.X_pow_eq_monomial,MvPolynomial.coeff_monomial_mul']
    have hh : ¬ (Finsupp.single 0 N : Fin (r+2) →₀ ℕ) ≤ ij.1 := by
      intro hh
      have he := congrArg Finsupp.degree (tsub_add_cancel_of_le hh)
      rw [map_add,Finsupp.degree_single,hi] at he
      omega
    simp only [ite_eq_right hh,zero_mul]
  · rw [hV.coeff_eq_zero h,mul_zero]

/-- Only the retained spatial degrees of an axis polynomial affect the
actual count-curve extraction. -/
theorem extract_aeval_axis_eq_of_coeff {r : ℕ} (x : Configuration r) (P : R r)
    (A B : ℝ[X]) (h : ∀ i ≤ x.tailSize, A.coeff i = B.coeff i) :
    extract x (Polynomial.aeval (MvPolynomial.X (0:Fin (r+2))) A*P) =
      extract x (Polynomial.aeval (MvPolynomial.X (0:Fin (r+2))) B*P) := by
  have hdiv : (Polynomial.X:ℝ[X])^(x.tailSize+1) ∣ A-B := by
    rw [Polynomial.X_pow_dvd_iff]
    intro i hi
    rw [Polynomial.coeff_sub, h i (Nat.lt_succ_iff.mp hi),sub_self]
  obtain ⟨C,hC⟩ := hdiv
  let E : ℝ[X] →ₐ[ℝ] R r := Polynomial.aeval (MvPolynomial.X (0:Fin (r+2)) : R r)
  have he : E A*P-E B*P = (MvPolynomial.X 0)^(x.tailSize+1)*(E C*P) := by
    rw [← sub_mul,← map_sub,hC,map_mul,map_pow,Polynomial.aeval_X,mul_assoc]
  have hz := extract_mul_axisPow_zero x (E C*P) (x.tailSize+1) (Nat.lt_succ_self _)
  rw [← he] at hz
  unfold extract at hz ⊢
  simpa only [show E=Polynomial.aeval (MvPolynomial.X (0:Fin (r+2))) from rfl,mul_sub,sub_mul,
    MvPolynomial.coeff_sub,sub_eq_zero] using hz

private theorem map_fractional {A B : Type*} [CommRing A] [CommRing B]
    [Algebra ℝ A] [Algebra ℝ B] (f : A →ₐ[ℝ] B) (P : A) (N : ℕ) (t : ℝ) :
    f (fractional P N t) = fractional (f P) N t := by
  simp only [fractional,map_add,map_mul,map_one,map_sub,map_sum,map_pow,AlgHom.commutes]

/-- The exact zero-color polynomial in real coefficients. -/
def realAxisPolynomial (d n : ℕ) : ℝ[X] :=
  (Transition.axisPolynomial d n).map (Int.castRingHom ℝ)

private theorem realAxisPolynomial_aeval (r d n : ℕ) :
    Polynomial.aeval (MvPolynomial.X (0:Fin (r+2)) : R r) (realAxisPolynomial d n) =
      PowerSeries.coeff n (axis r d) := by
  rw [Polynomial.aeval_def,realAxisPolynomial,Polynomial.eval₂_map]
  exact Transition.axisPolynomial_eval_spatial r d n

theorem realAxisPolynomial_constant (d n : ℕ) :
    ((realAxisPolynomial d n : ℝ[X]) : PowerSeries ℝ).constantCoeff = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,Polynomial.coeff_coe,realAxisPolynomial,
    Polynomial.coeff_zero_eq_eval_zero,Polynomial.eval_zero_map,Transition.axisPolynomial_eval_zero,map_one]

/-- The fractional zero-color factor of a mixed summand can be
interpreted by its formal spatial series, truncated only at extraction. -/
theorem mixedTerm_extract_eq_axisTrunc {r : ℕ} (x : Configuration r) (t : ℝ) (j : ℕ) :
    let P : PowerSeries ℝ := realAxisPolynomial x.a (x.b-j)
    let Q : PowerSeries ℝ := realAxisPolynomial x.b (x.a-j)
    let P₀ := (PowerSeries.binomialSeries ℝ (1-t)).subst (P-1)
    let Q₀ := (PowerSeries.binomialSeries ℝ t).subst (Q-1)
    let K := PowerSeries.coeff j (fractional (colors r x.a) j (1-t)*fractional (colors r x.b) j t)
    extract x (mixedTerm x t j) =
      extract x (Polynomial.aeval (MvPolynomial.X (0:Fin (r+2)))
        (PowerSeries.trunc (x.tailSize+1) (P₀*Q₀))*K) := by
  dsimp only
  let A := realAxisPolynomial x.a (x.b-j)
  let B := realAxisPolynomial x.b (x.a-j)
  rw [mixedTerm,← realAxisPolynomial_aeval,← realAxisPolynomial_aeval,← map_fractional,
    ← map_fractional,← map_mul,mul_comm]
  apply extract_aeval_axis_eq_of_coeff
  intro i hi
  rw [PowerSeries.coeff_trunc,ite_eq_left (Nat.lt_succ_of_le hi),Polynomial.coeff_mul,PowerSeries.coeff_mul]
  apply sum_congr rfl
  intro k hk
  have hk₀ := (HasAntidiagonal.antidiagonal.fst_le hk).trans (hi.trans (Nat.le_succ _))
  have hk₁ := (HasAntidiagonal.antidiagonal.snd_le hk).trans (hi.trans (Nat.le_succ _))
  have hA := coeff_fractional_eq_subst (A:PowerSeries ℝ) (realAxisPolynomial_constant x.a (x.b-j)) (1-t) hk₀
  have hB := coeff_fractional_eq_subst (B:PowerSeries ℝ) (realAxisPolynomial_constant x.b (x.a-j)) t hk₁
  rw [← hA,← hB]
  change _ = PowerSeries.coeff k.1
    (fractional ((Polynomial.coeToPowerSeries.algHom ℝ) A) x.tailSize (1-t)) *
    PowerSeries.coeff k.2 (fractional ((Polynomial.coeToPowerSeries.algHom ℝ) B) x.tailSize t)
  rw [← map_fractional (Polynomial.coeToPowerSeries.algHom ℝ),
    ← map_fractional (Polynomial.coeToPowerSeries.algHom ℝ)]
  simp [Polynomial.coeToPowerSeries.algHom_apply,Polynomial.coeff_coe,A,B]

end
end Foulkes.FixedScale.CountCurve
