import Foulkes.Transition.AxisGap
import Foulkes.FixedScale.CountCurve
import Foulkes.FixedScale.BinaryQBinomial

namespace Foulkes.FixedScale.Transition
open Finset Foulkes.Finite Foulkes.TailStability MvPolynomial
open scoped Classical BigOperators
noncomputable section

private def axisWeight (r d : ℕ) (h : Fin (d+1)) : InnerWeights (r+2) h.val :=
  ⟨Fin.cons h.val (fun _ : Fin (r+1) => 0),by simp [mem_piAntidiag,Fin.sum_univ_succ]⟩

/-- A zero-color part is determined by its size in the second coordinate. -/
def axisLetterEquiv (r d : ℕ) :
    {i : FirstRowAlphabet (r+2) d // ¬ CountCurve.positiveColor i} ≃ Fin (d+1) where
  toFun i := i.val.1
  invFun h := ⟨⟨h,axisWeight r d h⟩,by
      rintro ⟨k,hk⟩
      simp [axisWeight] at hk⟩
  left_inv i := by
    rcases i with ⟨⟨h,β⟩,hp⟩
    apply Subtype.ext
    change (⟨h,axisWeight r d h⟩ : FirstRowAlphabet (r+2) d) = ⟨h,β⟩
    apply congrArg (fun γ : InnerWeights (r+2) h.val => (⟨h,γ⟩ : FirstRowAlphabet (r+2) d))
    apply Subtype.ext
    have hsum := (mem_piAntidiag.mp β.property).1
    have hs : ∀ k : Fin (r+1), β.val k.succ = 0 := by
      intro k
      by_contra hk
      exact hp ⟨k,Nat.pos_of_ne_zero hk⟩
    rw [Fin.sum_univ_succ] at hsum
    simp only [hs,sum_const_zero,add_zero] at hsum
    funext j
    refine Fin.cases ?_ (fun k => ?_) j
    · exact hsum.symm
    · exact (hs k).symm
  right_inv _ := rfl

private theorem axisLetterEquiv_weight (r d : ℕ) (h : Fin (d+1)) :
    CountCurve.realMap r (innerWeight _ _ ((axisLetterEquiv r d).symm h).val.2) =
      (MvPolynomial.X (0 : Fin (r+2)))^h.val := by
  rw [MvPolynomial.X_pow_eq_monomial]
  change CountCurve.realMap r
    (monomial (stripExponent (Fin.cons h.val (fun _ : Fin (r+1) => 0))) (1:ℤ)) =
      monomial (Finsupp.single 0 h.val) (1:ℝ)
  have he : stripExponent (Fin.cons h.val (fun _ : Fin (r+1) => 0)) =
      (Finsupp.single 0 h.val : Fin (r+2) →₀ ℕ) := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [stripExponent]
    · simp [stripExponent,Fin.succ_ne_zero]
  rw [he,CountCurve.realMap,MvPolynomial.map_monomial,map_one]

/-- The zero-color series is the geometric progression in the second
coordinate, including the empty part. -/
theorem axis_eq_completeSeries (r d : ℕ) :
    CountCurve.axis r d =
      completeSeries (fun i : Fin (d+1) => (MvPolynomial.X (0 : Fin (r+2)) : CountCurve.R r)^i.val) := by
  rw [CountCurve.axis,completeSeries]
  apply Fintype.prod_equiv (axisLetterEquiv r d)
  intro i
  obtain ⟨h,rfl⟩ := (axisLetterEquiv r d).symm.surjective i
  rw [axisLetterEquiv_weight,Equiv.apply_symm_apply]

/-- Evaluation of the zero-color coefficient at complex radii. -/
theorem axis_coefficient_eval (r d n : ℕ) (v : Fin (r+2) → ℂ) :
    MvPolynomial.eval₂Hom Complex.ofRealHom v (PowerSeries.coeff n (CountCurve.axis r d)) =
      geometricComplete (v 0) d n := by
  rw [axis_eq_completeSeries]
  change MvPolynomial.eval₂Hom Complex.ofRealHom v
    (completeWeight (fun i : Fin (d+1) => (MvPolynomial.X (0 : Fin (r+2)) : CountCurve.R r)^i.val) n) = _
  rw [completeWeight_map]
  simp [geometricComplete]

/-- The real exponential of the finite logarithm is the evaluated
zero-color Gaussian binomial. -/
theorem geometricComplete_eq_exp_axisLog {q : ℝ} (hq : 0 < q) (hq' : q < 1) (d n : ℕ) :
    geometricComplete (q:ℂ) d n = (Real.exp (axisLog q d n) : ℂ) := by
  have hqn (j : ℕ) : (q:ℂ)^(j+1) ≠ 1 := by
    intro h
    have he : q^(j+1) = 1 := by exact_mod_cast h
    exact (pow_lt_one₀ hq.le hq' (by omega : j+1 ≠ 0)).ne he
  rw [geometricComplete_eq_qBinomial hqn,
    show qBinomial (q:ℂ) d n = qBinomial (q:ℂ) n d by simp [qBinomial,add_comm,mul_comm],
    qBinomial_eq_prod hqn]
  simp only [axisLog,Real.exp_sum,Real.exp_sub,Complex.ofReal_prod,Complex.ofReal_div]
  apply prod_congr rfl
  intro j hj
  have hp (k : ℕ) : 0 < 1-q^(k+1) := sub_pos.mpr (pow_lt_one₀ hq.le hq' (by omega))
  rw [Real.exp_log (hp _),Real.exp_log (hp _)]
  push_cast
  rfl

end
end Foulkes.FixedScale.Transition
