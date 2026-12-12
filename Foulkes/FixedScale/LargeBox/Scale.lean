import Foulkes.FixedScale.LargeBox.Gaussian
import Foulkes.FixedScale.LargeBox.Laplace

namespace Foulkes.FixedScale.LargeBox
open MeasureTheory Finset Real Filter Topology
noncomputable section

theorem realGaussian_positive {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hB : ∀ v : E, v ≠ 0 → 0 < B v v) :
    0 < ∫ v, exp (-B v v) ∂μ := by
  let G := B.compr₂ Complex.ofRealCLM.toLinearMap
  have h : ∀ v : E, v ≠ 0 → 0 < (G v v).re := by
    intro v hv
    exact hB v hv
  have hn := TauCeti.integral_cexp_neg_bilinear_ne_zero μ G h
  have he : ∫ v, Complex.exp (-G v v) ∂μ = Complex.ofReal (∫ v, exp (-B v v) ∂μ) := by
    rw [← integral_complex_ofReal]
    simp only [Complex.ofReal_exp,Complex.ofReal_neg]
    rfl
  exact lt_of_le_of_ne (integral_nonneg (fun _ => (exp_pos _).le))
    (fun h₀ => hn (he.trans (by rw [← h₀,Complex.ofReal_zero])))

abbrev Phases (r : ℕ) := Fin (r+3) → ℝ
def spatialPhase {r : ℕ} (v : Phases r) : Phases r :=
  Fin.cons 0 (fun i : Fin (r+2) => v i.succ)

namespace Saddle
variable {r n d : ℕ} {x : Configuration r} (z : Saddle x n d) {A : ℝ}

/-- Count first, then the independent row coordinates. -/
def sizes : Phases r :=
  Fin.cons (√(n:ℝ)) (fun i : Fin (r+2) => z.span i * √(n*z.odds i))

def scale := (Matrix.diagonal (fun i => (z.sizes i)⁻¹)).toLin'

theorem sizes_pos (i : Fin (r+3)) : 0 < z.sizes i := by
  cases i using Fin.cases with
  | zero => exact sqrt_pos.mpr z.n_pos
  | succ i => exact mul_pos (z.span_pos i) (sqrt_pos.mpr (mul_pos z.n_pos (z.odds_pos i)))

theorem scale_det : z.scale.det = (∏ i, z.sizes i)⁻¹ := by
  rw [scale,LinearMap.det_toLin',Matrix.det_diagonal,prod_inv_distrib]

theorem scale_det_pos : 0 < z.scale.det := by
  rw [z.scale_det]
  exact inv_pos.mpr (prod_pos fun _ _ => z.sizes_pos _)

theorem scale_eval (v : Phases r) (i : Fin (r+3)) : z.scale v i = v i / z.sizes i := by
  rw [scale,Matrix.toLin'_apply,Matrix.mulVec_diagonal,div_eq_inv_mul]

theorem scaled_diagonal (v : Phases r) :
    n * z.diagonal (z.scale v 0) (spatialPhase (z.scale v)) = ∑ i, (v i)^2 := by
  rw [diagonal,mul_add,mul_sum,Fin.sum_univ_succ (fun i => v i^2)]
  congr 1
  · rw [scale_eval]
    change n * (v 0/√(n:ℝ))^2 = (v 0)^2
    rw [div_pow,Real.sq_sqrt (Nat.cast_nonneg _),mul_div_cancel₀ _ z.n_pos.ne']
  · apply sum_congr rfl
    intro i _
    rw [spatialPhase,Fin.cons_succ,z.scale_eval,sizes,Fin.cons_succ]
    have hp := mul_pos z.n_pos (z.odds_pos i)
    have h := z.span_pos i
    rw [mul_pow,div_pow,mul_pow,Real.sq_sqrt hp.le]
    field_simp
    exact mul_div_cancel_left₀ _ hp.ne'

theorem norm_sq_le (v : Phases r) : ‖v‖^2 ≤ ∑ i, (v i)^2 := by
  have h : 0 ≤ ∑ i, (v i)^2 := sum_nonneg fun _ _ => sq_nonneg _
  rw [← Real.le_sqrt (norm_nonneg v) h,pi_norm_le_iff_of_nonneg (sqrt_nonneg _)]
  intro i
  rw [Real.norm_eq_abs,Real.le_sqrt (abs_nonneg _) h,sq_abs]
  exact single_le_sum (f:=fun i => v i ^ 2) (fun _ _ => sq_nonneg _) (mem_univ _)

def domain : Set (Phases r) := {v | (∀ i, |v i| ≤ π) ∧ z.central (spatialPhase v)}

def kernel : Phases r → ℂ := z.domain.indicator
  fun v => Complex.exp (z.centeredLog (v 0) (spatialPhase v))

theorem majorant (h : z.Regular A) (v : Phases r) :
    ‖z.kernel (z.scale v)‖ ≤ exp (-(damping r A*‖v‖^2)) := by
  by_cases hv : z.scale v ∈ z.domain
  · rw [kernel,Set.indicator_of_mem hv]
    have hs : ∀ i, |spatialPhase (z.scale v) i| ≤ π := by
      intro i
      cases i using Fin.cases with
      | zero => simpa [spatialPhase] using pi_pos.le
      | succ i => exact hv.1 _
    have hu := z.decay_estimate _ _ h rfl hs (hv.1 0)
      (z.central_diagonal _ _ hv.2)
    rw [mul_assoc,z.scaled_diagonal,neg_mul] at hu
    exact hu.trans (exp_le_exp.mpr (neg_le_neg
      (mul_le_mul_of_nonneg_left (norm_sq_le v) (damping_pos h.one).le)))
  · rw [kernel,Set.indicator_of_notMem hv,norm_zero]
    exact (exp_pos _).le

end Saddle
end
end Foulkes.FixedScale.LargeBox
