import Foulkes.FixedScale.BinaryGrouping
import Foulkes.FixedScale.BinaryDifference

open Foulkes.Finite

namespace Foulkes.FixedScale

noncomputable def qFactorial (q : ℂ) (n : ℕ) : ℂ :=
  ∏ j ∈ Finset.range n, (1 - q^(j+1))

noncomputable def qBinomial (q : ℂ) (d n : ℕ) : ℂ :=
  qFactorial q (d+n) / (qFactorial q d * qFactorial q n)

noncomputable def geometricComplete (q : ℂ) (d n : ℕ) : ℂ :=
  completeWeight (fun i : Fin (d+1) ↦ q^i.val) n

@[simp]
theorem qFactorial_zero (q : ℂ) : qFactorial q 0 = 1 := by simp [qFactorial]

theorem qFactorial_succ (q : ℂ) (n : ℕ) :
    qFactorial q (n+1) = qFactorial q n * (1 - q^(n+1)) :=
  Finset.prod_range_succ _ _

theorem qFactorial_ne_zero {q : ℂ} (hq : ∀ j : ℕ, q^(j+1) ≠ 1) (n : ℕ) :
    qFactorial q n ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun j _ ↦ sub_ne_zero.mpr (hq j).symm

theorem qBinomial_eq_prod {q : ℂ} (hq : ∀ j : ℕ, q^(j+1) ≠ 1) (d n : ℕ) :
    qBinomial q d n = ∏ j ∈ Finset.range n, (1 - q^(d+j+1)) / (1 - q^(j+1)) := by
  unfold qBinomial
  rw [Finset.prod_div_distrib]
  have he : qFactorial q (d+n) =
      qFactorial q d * ∏ j ∈ Finset.range n, (1 - q^(d+j+1)) := by
    unfold qFactorial
    rw [Finset.prod_range_add]
  rw [he]
  change _ = (_ : ℂ) / qFactorial q n
  field_simp [qFactorial_ne_zero hq d, qFactorial_ne_zero hq n]

theorem qBinomial_succ_succ {q : ℂ} (hq : ∀ j : ℕ, q^(j+1) ≠ 1) (d n : ℕ) :
    qBinomial q (d+1) (n+1) = qBinomial q d (n+1) + q^(d+1) * qBinomial q (d+1) n := by
  unfold qBinomial
  rw [show d + 1 + (n + 1) = (d+n+1)+1 by omega, qFactorial_succ q (d+n+1),
    show d + 1 + n = d+n+1 by omega, show d+(n+1) = d+n+1 by omega]
  rw [qFactorial_succ q d, qFactorial_succ q n]
  field_simp [qFactorial_ne_zero hq d, qFactorial_ne_zero hq n,
    sub_ne_zero.mpr (hq d).symm, sub_ne_zero.mpr (hq n).symm]
  rw [show d+n+1+1 = (d+1)+(n+1) by omega, pow_add]
  ring

theorem geometricComplete_succ_succ (q : ℂ) (d n : ℕ) :
    geometricComplete q (d+1) (n+1) =
      geometricComplete q d (n+1) + q^(d+1) * geometricComplete q (d+1) n := by
  let A := completeSeries (fun i : Fin (d+1) ↦ q^i.val)
  let B := completeSeries (fun i : Fin (d+2) ↦ q^i.val)
  have hAB : B = A * weightGeom (q^(d+1)) := by
    unfold A B completeSeries
    rw [Fin.prod_univ_castSucc]
    rfl
  have hB : B * (1 - PowerSeries.C (q^(d+1)) * PowerSeries.X) = A := by
    rw [hAB, mul_assoc, weightGeom_mul, mul_one]
  have hc := congrArg (PowerSeries.coeff (n+1)) hB
  have he : PowerSeries.coeff (n+1) (B * (PowerSeries.C (q^(d+1)) * PowerSeries.X)) =
      q^(d+1) * PowerSeries.coeff n B := by
    rw [mul_left_comm, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_mul_X]
  simp only [mul_sub, mul_one, map_sub, he] at hc
  exact sub_eq_iff_eq_add.mp hc

theorem geometricComplete_eq_qBinomial {q : ℂ} (hq : ∀ j : ℕ, q^(j+1) ≠ 1) (d n : ℕ) :
    geometricComplete q d n = qBinomial q d n := by
  induction d generalizing n with
  | zero =>
    unfold geometricComplete qBinomial completeWeight completeSeries
    rw [Fin.prod_univ_one]
    simp [qFactorial_ne_zero hq n]
  | succ d hd =>
    induction n with
    | zero => simp [geometricComplete, qBinomial, qFactorial_ne_zero hq (d+1)]
    | succ n hn =>
      rw [geometricComplete_succ_succ, qBinomial_succ_succ hq, hd, hn]

def binaryDegreeEquiv (d : ℕ) : InnerWeights 2 d ≃ Fin (d+1) where
  toFun a := ⟨a.val 1, by
    have h := (Finset.mem_piAntidiag.mp a.property).1
    rw [Fin.sum_univ_two] at h
    omega⟩
  invFun j := ⟨Fin.cons (d-j.val) (fun _ : Fin 1 ↦ j.val), by
    have hj := j.isLt
    simp only [Finset.mem_piAntidiag, Finset.mem_univ, implies_true, and_true,
      Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    simp
    omega⟩
  left_inv a := by
    have h := (Finset.mem_piAntidiag.mp a.property).1
    rw [Fin.sum_univ_two] at h
    apply Subtype.ext
    funext i
    fin_cases i
    · change d - a.val 1 = a.val 0
      omega
    · rfl
  right_inv i := rfl

private theorem completeWeight_geometricScale {ι : Type*} [Fintype ι] (w : ι → ℂ)
    (u : ℂ) (n : ℕ) :
    completeWeight (fun i ↦ u * w i) n = u^n * completeWeight w n :=
  completeWeight_scale w u n

theorem complexInnerWeight_binaryDegree {x y : ℂ} (hx : x ≠ 0) (d : ℕ)
    (j : Fin (d+1)) :
    complexInnerWeight (Fin.cons x (fun _ : Fin 1 ↦ y)) ((binaryDegreeEquiv d).symm j) =
      x^d * (y/x)^j.val := by
  have hj : j.val ≤ d := Nat.lt_succ_iff.mp j.isLt
  change (∏ i : Fin 2, ((Fin.cons x (fun _ : Fin 1 ↦ y) : Fin 2 → ℂ) i) ^
    ((Fin.cons (d - j.val) (fun _ : Fin 1 ↦ j.val) : Fin 2 → ℕ) i)) = _
  rw [Fin.prod_univ_two]
  change x^(d-j.val) * y^j.val = x^d * (y/x)^j.val
  have hxpow : x^d = x^(d-j.val) * x^j.val := by rw [← pow_add, Nat.sub_add_cancel hj]
  rw [div_pow, hxpow]
  field_simp [hx]

theorem binary_completeWeight_eq_qBinomial {x y : ℂ} (hx : x ≠ 0)
    (hq : ∀ j : ℕ, (y/x)^(j+1) ≠ 1) (d n : ℕ) :
    completeWeight (complexInnerWeight (d := d) (Fin.cons x (fun _ : Fin 1 ↦ y))) n =
      x^(d*n) * qBinomial (y/x) d n := by
  let q := y/x
  rw [← completeWeight_equiv (binaryDegreeEquiv d).symm]
  simp_rw [complexInnerWeight_binaryDegree hx]
  rw [completeWeight_geometricScale, ← pow_mul]
  exact congrArg (fun z : ℂ ↦ x^(d*n) * z) (geometricComplete_eq_qBinomial hq d n)

/-- The zero-color binary alphabet is the Gaussian product on a positive
real contour. -/
theorem binary_completeWeight_eq_gaussianFactor {β : ℝ} (hβ : 0 < β) (d n : ℕ) :
    completeWeight (complexInnerWeight (d := d)
      (Fin.cons (Real.exp (β/2) : ℂ) (fun _ : Fin 1 ↦ (Real.exp (-β/2) : ℂ)))) n =
      (gaussianFactor β d n : ℂ) := by
  let x : ℂ := Real.exp (β/2)
  let y : ℂ := Real.exp (-β/2)
  let q : ℂ := Real.exp (-β)
  have hxy : y/x = q := by
    dsimp [x,y,q]
    rw [← Complex.ofReal_div, ← Real.exp_sub]
    congr 2
    ring
  have hq (j : ℕ) : q^(j+1) ≠ 1 := by
    rw [show q = (Real.exp (-β) : ℂ) from rfl, ← Complex.ofReal_pow, ← Real.exp_nat_mul]
    intro h
    have hp : Real.exp ((↑(j+1) : ℝ) * -β) = 1 := by exact_mod_cast h
    have hl : (↑(j+1) : ℝ) * -β < 0 := mul_neg_of_pos_of_neg (by positivity) (neg_neg_of_pos hβ)
    exact (Real.exp_lt_one_iff.mpr hl).ne hp
  change completeWeight (complexInnerWeight (d := d) (Fin.cons x (fun _ : Fin 1 ↦ y))) n = _
  rw [binary_completeWeight_eq_qBinomial (show x ≠ 0 by dsimp [x]; exact_mod_cast Real.exp_ne_zero (β/2))
    (by rw [hxy]; exact hq), hxy, qBinomial_eq_prod hq]
  unfold gaussianFactor
  push_cast
  have he (j : ℕ) :
      ((binaryQuantum β ((d : ℝ)+j+1) / binaryQuantum β ((j : ℝ)+1) : ℝ) : ℂ) =
        x^d * ((1 - q^(d+j+1)) / (1 - q^(j+1))) := by
    have hβ₀ : β ≠ 0 := hβ.ne'
    have hden : 1 - Real.exp (-β * ((j : ℝ)+1)) ≠ 0 := by
      apply sub_ne_zero.mpr
      exact (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hβ) (by positivity))).ne'
    have hqExp (k : ℕ) : q^k = (Real.exp ((k : ℝ) * -β) : ℂ) := by
      rw [Real.exp_nat_mul, Complex.ofReal_pow]
    have hxExp : x^d = (Real.exp ((d : ℝ) * (β / 2)) : ℂ) := by
      rw [Real.exp_nat_mul, Complex.ofReal_pow]
    have hA : ((d+j+1 : ℕ) : ℝ) * -β = -β * ((d : ℝ)+j+1) := by push_cast; ring
    have hB : ((j+1 : ℕ) : ℝ) * -β = -β * ((j : ℝ)+1) := by push_cast; ring
    have hExp : Real.exp (β * ((d : ℝ)+j+1)/2) =
        Real.exp ((d : ℝ) * (β / 2)) * Real.exp (β * ((j : ℝ)+1)/2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hr :
        binaryQuantum β ((d : ℝ)+j+1) / binaryQuantum β ((j : ℝ)+1) =
          Real.exp ((d : ℝ) * (β / 2)) *
            ((1 - Real.exp (-β * ((d : ℝ)+j+1))) / (1 - Real.exp (-β * ((j : ℝ)+1)))) := by
      simp only [binaryQuantum, thetaShape, ite_eq_right hβ₀]
      rw [hExp]
      field_simp [hβ₀, hden, Real.exp_ne_zero]
    rw [hqExp, hqExp, hxExp, hA, hB]
    exact_mod_cast hr

  calc
    _ = ∏ j ∈ Finset.range n, x^d * ((1 - q^(d+j+1)) / (1 - q^(j+1))) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, pow_mul]
    _ = _ := Finset.prod_congr rfl fun j _ ↦ by simpa using (he j).symm

end Foulkes.FixedScale
