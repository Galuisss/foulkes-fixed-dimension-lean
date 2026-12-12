import Foulkes.Transition.AxisSeries
import Foulkes.Transition.RealCount
import Foulkes.FixedScale.FarSource

namespace Foulkes.FixedScale.Transition

open Finset Real Foulkes.Finite Foulkes.TailStability
open scoped BigOperators Classical
noncomputable section

/-- The actual finite positive-color alphabet in the count curve. -/
abbrev PositiveAlphabet (r d : ℕ) :=
  {i : FirstRowAlphabet (r+2) d // CountCurve.positiveColor i}

/-- The weight of a positive-color atom after specializing the first letter. -/
def positiveWeight {R : Type*} [CommRing R] {r d : ℕ} (u : Fin (r+2) → R)
    (i : PositiveAlphabet r d) : R :=
  ∏ k, u k ^ i.val.2.val k

theorem eval_positiveWeight {r d : ℕ} (z : Fin (r+2) → ℂ)
    (i : PositiveAlphabet r d) :
    (MvPolynomial.eval₂Hom Complex.ofRealHom z)
      (CountCurve.realMap r (innerWeight _ _ i.val.2)) = positiveWeight z i := by
  rw [innerWeight,CountCurve.realMap,MvPolynomial.map_monomial,map_one]
  change MvPolynomial.eval₂ _ _ _ = _
  simp [MvPolynomial.eval₂_monomial,positiveWeight,Finsupp.prod_pow,stripExponent_apply]

theorem colors_coefficient_eval (r d j : ℕ) (z : Fin (r+2) → ℂ) :
    (MvPolynomial.eval₂Hom Complex.ofRealHom z) (PowerSeries.coeff j (CountCurve.colors r d)) =
      completeWeight (positiveWeight (d:=d) z) j := by
  change (MvPolynomial.eval₂Hom Complex.ofRealHom z)
    (completeWeight (fun i : PositiveAlphabet r d => CountCurve.realMap r
      (innerWeight _ _ i.val.2)) j) = _
  rw [completeWeight_map]
  congr 1
  funext i
  exact eval_positiveWeight z i

private theorem completeWeight_norm_le {ι : Type*} [Fintype ι] (w : ι → ℂ) (j : ℕ) :
    ‖completeWeight w j‖ ≤ completeWeight (fun i => ‖w i‖) j := by
  simp only [completeWeight_eq_sum_piAntidiag]
  exact (norm_sum_le _ _).trans (by simp only [norm_prod,norm_pow]; exact le_rfl)

private theorem positiveWeight_norm {r d : ℕ} (z : Fin (r+2) → ℂ)
    (i : PositiveAlphabet r d) :
    ‖positiveWeight z i‖ = positiveWeight (fun j => ‖z j‖) i := by
  simp only [positiveWeight,norm_prod,norm_pow]

theorem geometricComplete_norm_le {v : ℝ} (hv : v < 0) (d n : ℕ) {z : ℂ}
    (hz : ‖z‖ = exp v) : ‖geometricComplete z d n‖ ≤ exp (axisLog (exp v) d n) := by
  have h := completeWeight_norm_le (fun i : Fin (d+1) => z^i.val) n
  simp only [norm_pow,hz] at h
  have hnonneg : 0 ≤ completeWeight (fun i : Fin (d+1) => exp v^i.val) n := by
    rw [completeWeight_eq_sum_piAntidiag]
    exact sum_nonneg fun _ _ => by positivity
  have he := congrArg norm
    (geometricComplete_eq_exp_axisLog (exp_pos v) (exp_lt_one_iff.mpr hv) d n)
  unfold geometricComplete at he
  rw [← show ((completeWeight (fun i : Fin (d+1) => exp v^i.val) n : ℝ) : ℂ) =
      completeWeight (fun i : Fin (d+1) => ((exp v : ℝ) : ℂ)^i.val) n by
    change Complex.ofRealHom _ = _
    rw [completeWeight_map]
    simp] at he
  simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hnonneg,abs_of_pos (exp_pos _)] at he
  exact h.trans_eq he

/-- Logarithmic normalizer of the positive-color count at the given radii. -/
def positiveCountPressure {r : ℕ} (d : ℕ) (u : Fin (r+2) → ℝ) (ξ : ℝ) : ℝ :=
  ∑ i : PositiveAlphabet r d, -log (1-exp ξ * positiveWeight u i)

private theorem exp_positiveCountPressure {r d : ℕ} (u : Fin (r+2) → ℝ) (ξ : ℝ)
    (h : ∀ i : PositiveAlphabet r d, exp ξ * positiveWeight u i < 1) :
    exp (positiveCountPressure d u ξ) =
      ∏ i : PositiveAlphabet r d, (1-exp ξ * positiveWeight u i)⁻¹ := by
  simp only [positiveCountPressure,exp_sum,exp_neg,exp_log (sub_pos.mpr (h _))]

private theorem positiveCount_coefficient_le {r d : ℕ} (z : Fin (r+2) → ℂ) (ξ : ℝ)
    (h : ∀ i : PositiveAlphabet r d, exp ξ * positiveWeight (fun k => ‖z k‖) i < 1) (j : ℕ) :
    exp (ξ*j) *
        ‖(MvPolynomial.eval₂Hom Complex.ofRealHom z) (PowerSeries.coeff j (CountCurve.colors r d))‖ ≤
      exp (positiveCountPressure d (fun k => ‖z k‖) ξ) := by
  rw [colors_coefficient_eval,exp_positiveCountPressure _ _ h,mul_comm ξ,exp_nat_mul]
  refine (mul_le_mul_of_nonneg_left ((completeWeight_norm_le _ _).trans_eq ?_) (by positivity)).trans
    (completeWeight_mul_pow_le_prod (exp_pos ξ).le (fun i => by unfold positiveWeight; positivity) h j)
  congr 1
  funext i
  exact positiveWeight_norm z i

/-- A one-sided count tilt bounds the actual omitted terms on the spatial
contour. The only pressure cost is the tilted positive-color partition function. -/
theorem countTail_eval_bound {r n d J : ℕ} (z : Fin (r+2) → ℂ) {v s τ : ℝ}
    (hv : v < 0) (hz : ‖z 0‖ = exp v) (hs : s < (n:ℝ)+1) (hτ : 0 ≤ τ)
    (hconv : ∀ i : PositiveAlphabet r d,
      exp (axisCountDeriv v d n s + τ) * positiveWeight (fun k => ‖z k‖) i < 1) :
    ‖(MvPolynomial.eval₂Hom Complex.ofRealHom z)
        (∑ j ∈ Ico (J+1) (n+1), CountCurve.term r n d j)‖ ≤
      (n-J:ℕ) * exp (axisLogReal v d n s - s*axisCountDeriv v d n s +
        positiveCountPressure d (fun k => ‖z k‖) (axisCountDeriv v d n s + τ) - τ*(J+1)) := by
  let ξ := axisCountDeriv v d n s
  let B := exp (axisLogReal v d n s - s*ξ +
      positiveCountPressure d (fun k => ‖z k‖) (ξ+τ) - τ*(J+1))
  rw [map_sum]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _j ∈ Ico (J+1) (n+1), B := by
      apply sum_le_sum
      intro j hj
      have hJj := (mem_Ico.mp hj).1
      have hjn : j ≤ n := by have := (mem_Ico.mp hj).2; omega
      let C := (MvPolynomial.eval₂Hom Complex.ofRealHom z)
        (PowerSeries.coeff j (CountCurve.colors r d))
      have hC := positiveCount_coefficient_le z (ξ+τ) hconv j
      have hC' : ‖C‖ ≤
          exp (positiveCountPressure d (fun k => ‖z k‖) (ξ+τ) - (ξ+τ)*j) := by
        rw [exp_sub,le_div_iff₀ (exp_pos _),mul_comm]
        exact hC
      have ht := axisLogReal_tilt_le hv d n hs (show (j:ℝ) < (n:ℝ)+1 by
        have : (j:ℝ) ≤ n := by exact_mod_cast hjn
        linarith)
      have hp : τ * (J+1) ≤ τ*j := mul_le_mul_of_nonneg_left (by exact_mod_cast hJj) hτ
      rw [CountCurve.term,map_mul,norm_mul,axis_coefficient_eval]
      calc
        _ ≤ exp (positiveCountPressure d (fun k => ‖z k‖) (ξ+τ) - (ξ+τ)*j) *
            exp (axisLog (exp v) d (n-j)) :=
          mul_le_mul hC' (geometricComplete_norm_le hv d (n-j) hz) (by positivity) (by positivity)
        _ ≤ B := by
          rw [← exp_add, ← axisLogReal_nat v d n j hjn]
          apply exp_le_exp.mpr
          dsimp [B, ξ] at *
          linarith only [ht,hp]
    _ = _ := by simp [B,ξ,Nat.card_Ico]

end
end Foulkes.FixedScale.Transition
