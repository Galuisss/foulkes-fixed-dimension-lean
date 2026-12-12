import Foulkes.FixedScale.Increments
import Foulkes.FixedScale.Interpolation

namespace Foulkes.FixedScale.CountCurve
open Finset Foulkes.Finite TailStability MvPolynomial
open scoped Classical
noncomputable section
variable {r : ℕ}

abbrev R (r : ℕ) := MvPolynomial (Fin (r+2)) ℝ

def realMap (r : ℕ) : MvPolynomial (Fin (r+2)) ℤ →+* R r :=
  MvPolynomial.map (Int.castRingHom ℝ)

def positiveColor {r d : ℕ} (i : FirstRowAlphabet (r+2) d) : Prop :=
  ∃ k : Fin (r+1), 0 < i.2.val k.succ

def colors (r d : ℕ) : PowerSeries (R r) :=
  ∏ i : {i : FirstRowAlphabet (r+2) d // positiveColor i},
    weightGeom (realMap r (innerWeight _ _ i.val.2))

def axis (r d : ℕ) : PowerSeries (R r) :=
  ∏ i : {i : FirstRowAlphabet (r+2) d // ¬positiveColor i},
    weightGeom (realMap r (innerWeight _ _ i.val.2))

theorem product_eq (r n d : ℕ) :
    PowerSeries.coeff n (colors r d * axis r d) = realMap r (firstRowPlethysm (r+2) d n) := by
  rw [firstRowPlethysm,completeWeight_map,completeWeight,completeSeries,colors,axis,
    Fintype.prod_subtype_mul_prod_subtype (positiveColor (r:=r) (d:=d))
      (fun i => weightGeom (realMap r (innerWeight _ _ i.2)))]

def extract (x : Configuration r) (P : R r) : ℝ :=
  let D : MvPolynomial (Fin (r+2)) ℤ := ∏ i, (1 - X i)
  let δ := weightStaircase (r+2)
  (realMap r D * P * realMap r (stripAlternant δ)).coeff
    (stripExponent (fun i => x.rows i.succ + δ i))

theorem extract_eq (x : Configuration r) {n d : ℕ} (h : n*d=x.a*x.b) :
    extract x (PowerSeries.coeff n (colors r d * axis r d)) = x.M n d := by
  rw [product_eq,Configuration.M,Configuration.trimmed_eq _ h,
    schurMultiplicity_firstRow x.rows (x.size.trans h.symm)]
  unfold extract
  simp only [← map_mul]
  rw [realMap,coeff_map]
  rfl

def term (r n d j : ℕ) : R r :=
  PowerSeries.coeff j (colors r d) * PowerSeries.coeff (n-j) (axis r d)

/-- The first-row character grouped by the count using a positive color. -/
theorem sum_term (r n d : ℕ) :
    ∑ j ∈ range (n+1), term r n d j = PowerSeries.coeff n (colors r d * axis r d) := by
  rw [PowerSeries.coeff_mul,Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rfl

/-- Binomial expansion of P^t to degree N+1 in P-1. -/
def fractional {A : Type*} [CommRing A] [Algebra ℝ A] (P : A) (N : ℕ) (t : ℝ) : A :=
  1 + algebraMap ℝ A t * (P-1) +
    ∑ k ∈ range N, algebraMap ℝ A
      ((∏ i ∈ range (k+2), (t-i)) / (k+2).factorial) * (P-1)^(k+2)

@[simp] theorem fractional_zero {A : Type*} [CommRing A] [Algebra ℝ A] (P : A) (N : ℕ) :
    fractional P N 0 = 1 := by
  have h (k : ℕ) : (∏ i ∈ range (k+2), ((0:ℝ)-i)) = 0 :=
    prod_eq_zero (mem_range.mpr (show 0 < k+2 by omega)) (by simp)
  simp only [fractional,h,zero_div,map_zero,zero_mul,add_zero,sum_const_zero]

@[simp] theorem fractional_one {A : Type*} [CommRing A] [Algebra ℝ A] (P : A) (N : ℕ) :
    fractional P N 1 = P := by
  have h (k : ℕ) : (∏ i ∈ range (k+2), ((1:ℝ)-i)) = 0 :=
    prod_eq_zero (mem_range.mpr (show 1 < k+2 by omega)) (by simp)
  simp only [fractional,h,zero_div,map_one,map_zero,one_mul,zero_mul,add_zero,sum_const_zero]
  ring

def mixedTerm (x : Configuration r) (θ : ℝ) (j : ℕ) : R r :=
  let A := fractional (PowerSeries.coeff (x.b-j) (axis r x.a)) x.tailSize (1-θ)
  let B := fractional (PowerSeries.coeff (x.a-j) (axis r x.b)) x.tailSize θ
  let P := fractional (colors r x.a) j (1-θ) * fractional (colors r x.b) j θ
  PowerSeries.coeff j P * (A * B)

/-- The interpolated, first-row Weyl extraction truncated to at most J
parts using a positive color. -/
def curve (x : Configuration r) (J : ℕ) (θ : ℝ) :=
  extract x (∑ j ∈ range (J+1), mixedTerm x θ j)

def remainder (x : Configuration r) (n d J : ℕ) :=
  extract x (∑ j ∈ Ico (J+1) (n+1), term r n d j)

theorem end_sum (x : Configuration r) {n d J : ℕ} (h : n*d=x.a*x.b) (hJ : J ≤ n) :
    x.M n d - extract x (∑ j ∈ range (J+1), term r n d j) = remainder x n d J := by
  rw [← extract_eq x h, ← sum_term,remainder, sum_Ico_eq_sub _ (Nat.succ_le_succ hJ)]
  simp only [extract,mul_sub,sub_mul,coeff_sub]

theorem curve_left (x : Configuration r) {J : ℕ} (hJ : J ≤ x.a) :
    x.targetMultiplicity - curve x J 0 = remainder x x.b x.a J := by
  simpa [curve,mixedTerm,term,x.M_target] using
    end_sum x (Nat.mul_comm x.b x.a) (hJ.trans x.a_le_b)

theorem curve_right (x : Configuration r) {J : ℕ} (hJ : J ≤ x.a) :
    x.sourceMultiplicity - curve x J 1 = remainder x x.a x.b J := by
  simpa [curve,mixedTerm,term,x.M_source] using end_sum x (d:=x.b) rfl hJ

end
end Foulkes.FixedScale.CountCurve
