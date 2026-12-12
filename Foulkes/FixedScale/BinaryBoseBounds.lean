import Foulkes.FixedScale.BinaryVariance
import Mathlib.Algebra.Order.Field.GeomSum

open scoped BigOperators

namespace Foulkes.FixedScale

private theorem exp_sub_one_eq_two_sinh {x : ℝ} :
    Real.exp x-1=2*Real.sinh (x/2)*Real.exp (x/2) := by
  rw [Real.sinh_eq]
  rw [show 2*((Real.exp (x/2)-Real.exp (-(x/2)))/2)=
    Real.exp (x/2)-Real.exp (-(x/2)) by ring,sub_mul,← Real.exp_add,← Real.exp_add]
  rw [show x/2+x/2=x by ring,neg_add_cancel,Real.exp_zero]

private theorem le_sinh {x : ℝ} (hx : 0 ≤ x) : x ≤ Real.sinh x := by
  have h := Real.sinh_sub_id_strictMono.monotone hx
  simpa only [Real.sinh_zero,sub_self,sub_nonneg] using h

/-- Each Bose factor admits an exponential majorant uniform in the
number of Gaussian slots. -/
theorem binaryBose_le_exp {β t : ℝ} (hβ : 0 < β) (ht : 0 < t) :
    binaryBose β t ≤ β⁻¹*Real.exp (-(β*t)/2) := by
  let x := β*t
  have hX : 0 < x := mul_pos hβ ht
  have hs : x*Real.exp (x/2) ≤ Real.exp x-1 := by
    rw [exp_sub_one_eq_two_sinh]
    exact mul_le_mul_of_nonneg_right (by linarith only [le_sinh (show 0 ≤ x/2 by positivity)])
      (Real.exp_pos _).le
  unfold binaryBose
  change t/(Real.exp x-1) ≤ _
  calc
    _ ≤ t/(x*Real.exp (x/2)) := div_le_div_of_nonneg_left ht.le (by positivity) hs
    _ = _ := by
      rw [show -(β*t)/2 = -(x/2) by dsimp [x]; ring,Real.exp_neg]
      dsimp [x]
      field_simp

/-- The positive-tilt Gaussian variance kernel has an exponentially
summable bound on positive integer slots. -/
theorem binaryJ_le_exp {β t : ℝ} (hβ : 0 < β) (ht : 0 < t) :
    binaryJ β t ≤ 4/β^2*Real.exp (-(β*t)/2) := by
  let x := β*t
  have hX : 0 < x := mul_pos hβ ht
  have hcosh : Real.exp (x/4)/2 ≤ Real.cosh (x/4) := by
    rw [Real.cosh_eq]
    linarith only [Real.exp_pos (-(x/4))]
  have hs : (x/2)*Real.exp (x/4) ≤ 2*Real.sinh (x/2) := by
    calc
      _ = 4*(x/4*(Real.exp (x/4)/2)) := by ring
      _ ≤ 4*(Real.sinh (x/4)*Real.cosh (x/4)) := by
        have h := mul_le_mul (le_sinh (show 0 ≤ x/4 by positivity)) hcosh
          (by positivity) ((show 0 ≤ x/4 by positivity).trans (le_sinh (by positivity)))
        exact mul_le_mul_of_nonneg_left h (by norm_num)
      _ = _ := by rw [show x/2 = x/4+x/4 by ring,Real.sinh_add]; ring
  have hE : (x/2)*Real.exp (3*x/4) ≤ Real.exp x-1 := by
    rw [exp_sub_one_eq_two_sinh,show 3*x/4=x/4+x/2 by ring,Real.exp_add,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hs (Real.exp_pos _).le
  have hx : 0 < (x/2)*Real.exp (3*x/4) := by positivity
  have h2 : ((x/2)*Real.exp (3*x/4))^2 ≤ (Real.exp x-1)^2 :=
    pow_le_pow_left₀ hx.le hE 2
  unfold binaryJ
  change t^2*Real.exp x/(Real.exp x-1)^2 ≤ _
  calc
    _ ≤ t^2*Real.exp x/((x/2)*Real.exp (3*x/4))^2 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) h2
    _ = _ := by
      rw [mul_pow,pow_two (Real.exp (3*x/4)),← Real.exp_add,
        show 3*x/4+3*x/4=x+x/2 by ring,Real.exp_add,
        show -(β*t)/2= -(x/2) by dsimp [x]; ring,Real.exp_neg]
      dsimp [x]
      field_simp
      ring

private theorem binary_exp_sum_upper {β : ℝ} (hβ : 0 < β) (n : ℕ) :
    (∑ j ∈ Finset.range n, Real.exp (-β*((j : ℝ)+1)/2)) ≤ 2/β := by
  let q := Real.exp (-β/2)
  have hq : q < 1 := Real.exp_lt_one_iff.mpr (by linarith only [hβ])
  have hq₀ : 0 < q := Real.exp_pos _
  have he (j : ℕ) : Real.exp (-β*((j : ℝ)+1)/2) = q*q^j := by
    unfold q
    rw [← Real.exp_nat_mul,← Real.exp_add]
    congr 1
    ring
  simp_rw [he,← Finset.mul_sum]
  rw [eq_div_of_mul_eq (sub_pos.mpr hq).ne' (geom_sum_mul_neg q n)]
  have hE : 0 < Real.exp (β/2)-1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
  have hh : q*(1-q^n)/(1-q) ≤ 1/(Real.exp (β/2)-1) := by
    have hqE : q/(1-q) = 1/(Real.exp (β/2)-1) := by
      apply (div_eq_div_iff (sub_pos.mpr hq).ne' hE.ne').2
      unfold q
      rw [mul_sub,← Real.exp_add]
      simp only [mul_one]
      rw [show -β/2+β/2=0 by ring,Real.exp_zero,one_mul]
    rw [← hqE]
    apply div_le_div_of_nonneg_right _ (sub_pos.mpr hq).le
    rw [mul_sub,mul_one]
    exact sub_le_self _ (by positivity)
  rw [← mul_div_assoc]
  refine hh.trans ?_
  have h1 : β/2 ≤ Real.exp (β/2)-1 := by linarith only [Real.add_one_le_exp (β/2)]
  have h2 := one_div_le_one_div_of_le (by positivity : 0 < β/2) h1
  exact h2.trans_eq (by field_simp)

/-- The Gaussian logarithmic slope stays within order β⁻² of its
highest exponent. -/
theorem binaryGaussianDeficit_upper {β : ℝ} (hβ : 0 < β) (d n : ℕ) :
    (d : ℝ)*n/2-binaryGaussianSlope β d n ≤ 2/β^2 := by
  unfold binaryGaussianSlope
  rw [sub_sub_cancel]
  calc
    _ ≤ ∑ j ∈ Finset.range n, β⁻¹*Real.exp (-β*((j : ℝ)+1)/2) := by
      apply Finset.sum_le_sum
      intro j _
      have hp : 0 ≤ binaryBose β ((d : ℝ)+j+1) := by
        unfold binaryBose
        exact div_nonneg (by positivity) (sub_nonneg.mpr
          (Real.one_le_exp_iff.mpr (by positivity)))
      exact (sub_le_self _ hp).trans (by
        simpa only [neg_mul] using binaryBose_le_exp hβ (show 0 < (j : ℝ)+1 by positivity))
    _ = β⁻¹*(∑ j ∈ Finset.range n, Real.exp (-β*((j : ℝ)+1)/2)) := by rw [Finset.mul_sum]
    _ ≤ β⁻¹*(2/β) := mul_le_mul_of_nonneg_left (binary_exp_sum_upper hβ n) (by positivity)
    _ = _ := by ring

/-- The Gaussian logarithmic variance is bounded above by 8/β³. -/
theorem binaryGaussianVariance_upper {β : ℝ} (hβ : 0 < β) (d n : ℕ) :
    binaryGaussianVariance β d n ≤ 8/β^3 := by
  unfold binaryGaussianVariance
  calc
    _ ≤ ∑ j ∈ Finset.range n, (4/β^2)*Real.exp (-β*((j : ℝ)+1)/2) := by
      apply Finset.sum_le_sum
      intro j _
      have hp : 0 ≤ binaryJ β ((d : ℝ)+j+1) := by unfold binaryJ; positivity
      exact (sub_le_self _ hp).trans (by
        simpa only [neg_mul] using binaryJ_le_exp hβ (show 0 < (j : ℝ)+1 by positivity))
    _ = (4/β^2)*(∑ j ∈ Finset.range n, Real.exp (-β*((j : ℝ)+1)/2)) := by rw [Finset.mul_sum]
    _ ≤ (4/β^2)*(2/β) := mul_le_mul_of_nonneg_left (binary_exp_sum_upper hβ n) (by positivity)
    _ = _ := by ring

theorem binaryBose_antitoneOn {β : ℝ} (hβ : 0 < β) : AntitoneOn (binaryBose β) (Set.Ioi 0) := by
  have hD (t : ℝ) (ht : 0 < t) : HasDerivAt (binaryBose β)
      ((Real.exp (β*t)-1-t*(Real.exp (β*t)*β))/(Real.exp (β*t)-1)^2) t := by
    have hp := sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hβ ht))
    have h := (hasDerivAt_id t).div (((hasDerivAt_id t).const_mul β).exp.sub_const 1) hp.ne'
    change HasDerivAt (fun x : ℝ ↦ x/(Real.exp (β*x)-1)) _ t at h
    change HasDerivAt (fun x : ℝ ↦ x/(Real.exp (β*x)-1)) _ t
    simpa only [id_eq,one_mul,mul_one] using h
  refine antitoneOn_of_deriv_nonpos (convex_Ioi _)
    (fun t ht ↦ (hD t ht).continuousAt.continuousWithinAt) ?_ ?_
  · rw [interior_Ioi]
    exact fun t ht ↦ (hD t ht).differentiableAt.differentiableWithinAt
  rw [interior_Ioi]
  intro t ht
  have ht' : 0 < t := ht
  rw [(hD t ht').deriv]
  apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
  have h := Real.add_one_le_exp (-(β*t))
  have hh := mul_le_mul_of_nonneg_right h (Real.exp_pos (β*t)).le
  rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at hh
  nlinarith only [hh]

/-- Slots within one inverse tilt contribute a uniform amount to the
Bose deficit from the top exponent. -/
theorem binaryBose_lower_compact {β t : ℝ} (hβ : 0 < β) (ht : 0 < t) (hβt : β*t ≤ 1) :
    Real.exp (-1)/β ≤ binaryBose β t := by
  let x := β*t
  have hX : 0 < x := mul_pos hβ ht
  have hE := Real.add_one_le_exp (-x)
  have hh := mul_le_mul_of_nonneg_right hE (Real.exp_pos x).le
  rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at hh
  have hden : Real.exp x-1 ≤ x*Real.exp x := by nlinarith only [hh]
  have hp : 0 < Real.exp x-1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hX)
  unfold binaryBose
  change Real.exp (-1)/β ≤ t/(Real.exp x-1)
  calc
    _ ≤ Real.exp (-x)/β := div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hβt)) hβ.le
    _ = t/(x*Real.exp x) := by rw [Real.exp_neg]; dsimp [x]; field_simp
    _ ≤ _ := div_le_div_of_nonneg_left ht.le hp hden

/-- When the top offset already exceeds a fixed number of inverse
tilts, the low-index Gaussian slots alone give a deficit of order L/β. -/
theorem binaryGaussianDeficit_lower_cutoff {β : ℝ} (hβ : 0 < β) {d n L : ℕ}
    (hLn : L ≤ n) (hL : β*(L : ℝ) ≤ 1) (hd : 4 ≤ β*(d : ℝ)) :
    (L : ℝ)*Real.exp (-1)/(2*β) ≤ (d : ℝ)*n/2-binaryGaussianSlope β d n := by
  unfold binaryGaussianSlope
  rw [sub_sub_cancel]
  let f (j : ℕ) := binaryBose β ((j : ℝ)+1)-binaryBose β ((d : ℝ)+j+1)
  have h₁ (j : ℕ) (hj : j ∈ Finset.range L) : Real.exp (-1)/(2*β) ≤ f j := by
    have hj' : (j : ℝ)+1 ≤ L := by exact_mod_cast Finset.mem_range.mp hj
    have hU := binaryBose_lower_compact hβ (by positivity : 0 < (j : ℝ)+1)
      ((mul_le_mul_of_nonneg_left hj' hβ.le).trans hL)
    have hD₀ := binaryBose_le_exp hβ (by positivity : 0 < (d : ℝ)+j+1)
    have hD₁ : Real.exp (-(β*((d : ℝ)+j+1))/2) ≤ Real.exp (-(2 : ℝ)) := by
      apply Real.exp_le_exp.mpr
      nlinarith only [hd,mul_nonneg hβ.le (show (0 : ℝ) ≤ j by positivity),hβ.le]
    have h2 : Real.exp (-(2 : ℝ)) ≤ Real.exp (-1)/2 := by
      calc
        _ = Real.exp (-1)*Real.exp (-1) := by rw [← Real.exp_add]; norm_num
        _ ≤ _ := by
          rw [← mul_one_div]
          apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
          rw [Real.exp_neg,inv_eq_one_div]
          exact one_div_le_one_div_of_le (by norm_num) (by linarith only [Real.add_one_le_exp 1])
    have hD := hD₀.trans (mul_le_mul_of_nonneg_left (hD₁.trans h2) (by positivity))
    unfold f
    have he : β⁻¹*(Real.exp (-1)/2) = Real.exp (-1)/(2*β) := by ring
    rw [he] at hD
    have he' : Real.exp (-1)/β = 2*(Real.exp (-1)/(2*β)) := by ring
    rw [he'] at hU
    linarith only [hD,hU]
  have hn (j : ℕ) : 0 ≤ f j := by
    apply sub_nonneg.mpr
    exact binaryBose_antitoneOn hβ (show (j : ℝ)+1 ∈ Set.Ioi 0 by exact Set.mem_Ioi.mpr (by positivity))
      (show (d : ℝ)+j+1 ∈ Set.Ioi 0 by exact Set.mem_Ioi.mpr (by positivity))
      (by linarith only [show (0 : ℝ) ≤ d by positivity])
  calc
    _ = ∑ _ ∈ Finset.range L, Real.exp (-1)/(2*β) := by
      rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_div_assoc]
    _ ≤ ∑ j ∈ Finset.range L, f j := Finset.sum_le_sum h₁
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hLn) (fun j _ _ ↦ hn j)

end Foulkes.FixedScale
