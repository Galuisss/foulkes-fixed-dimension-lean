import Foulkes.Transition.AxisCutoff
import Foulkes.Transition.CountFourier

namespace Foulkes.FixedScale.CountCurve

open Finset MeasureTheory Filter Topology Foulkes.Finite
open scoped BigOperators
noncomputable section

local instance : Fact (0 < (2:ℝ)*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩

private theorem norm_angularPoint {ι : Type*} (ρ : ι → ℂ) (θ : ι → Angle) (i : ι) :
    ‖angularPoint ρ θ i‖ = ‖ρ i‖ := by
  simp [angularPoint]

private theorem norm_angularCharacter {ι : Type*} [Fintype ι] (k : ι → ℤ) (θ : ι → Angle) :
    ‖angularCharacter k θ‖ = 1 := by
  rw [angularCharacter,norm_prod]
  exact prod_eq_one fun _ _ => Circle.norm_coe _

/-- Fourier inversion of an absolutely convergent axis series after
the actual spatial Weyl extraction. No terms above the tail size
contribute, even though the analytic axis factor is untruncated. -/
theorem extract_axisSeries_eq_integral {r : ℕ} (x : Configuration r) (P : R r)
    (a : ℕ → ℝ) (ρ : Fin (r+2) → ℂ) (A : (Fin (r+2) → Angle) → ℂ)
    (hs : Summable fun j => ‖(a j:ℂ) * ρ 0^j‖)
    (hA : ∀ θ, HasSum (fun j => (a j:ℂ)*(angularPoint ρ θ 0)^j) (A θ)) :
    let δ := weightStaircase (r+2)
    let m := stripExponent (fun i => x.rows i.succ+δ i)
    let D : R r := realMap r (∏ i, (1-MvPolynomial.X i))
    let V := realMap r (stripAlternant δ)
    (((∑ j ∈ range (x.tailSize+1), a j*extract x ((MvPolynomial.X 0 : R r)^j*P)):ℝ):ℂ) *
        (∏ i, ρ i^m i) =
      ∫ θ, A θ*(D*P*V).eval₂ Complex.ofRealHom (angularPoint ρ θ) *
        angularCharacter (fun i => -(m i:ℤ)) θ ∂angularHaar (Fin (r+2)) := by
  let δ := weightStaircase (r+2)
  let m := stripExponent (fun i => x.rows i.succ+δ i)
  let D : R r := realMap r (∏ i, (1-MvPolynomial.X i))
  let V := realMap r (stripAlternant δ)
  let Q := D*P*V
  let μ := angularHaar (Fin (r+2))
  let b (θ : Fin (r+2) → Angle) :=
    Q.eval₂ Complex.ofRealHom (angularPoint ρ θ) * angularCharacter (fun i => -(m i:ℤ)) θ
  let f (N : ℕ) (θ : Fin (r+2) → Angle) :=
    (∑ j ∈ range (N+1), (a j:ℂ)*(angularPoint ρ θ 0)^j)*b θ
  let C := ∑ l ∈ Q.support, ‖Q.coeff l‖*∏ i, ‖ρ i‖^l i
  have hC (θ : Fin (r+2) → Angle) : ‖b θ‖ ≤ C := by
    unfold b
    rw [norm_mul,norm_angularCharacter,mul_one,MvPolynomial.eval₂_eq']
    refine (norm_sum_le _ _).trans_eq ?_
    unfold C
    simp only [norm_mul,norm_prod,norm_pow,norm_angularPoint]
    simp
  have hS (N : ℕ) (θ : Fin (r+2) → Angle) :
      ‖∑ j ∈ range (N+1), (a j:ℂ)*(angularPoint ρ θ 0)^j‖ ≤ ∑' j, ‖(a j:ℂ)*ρ 0^j‖ := by
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_mul,norm_pow,norm_angularPoint]
    simpa only [norm_mul,norm_pow] using hs.sum_le_tsum (range (N+1)) (fun _ _ => norm_nonneg _)
  have hbound (N : ℕ) : ∀ᵐ θ ∂μ, ‖f N θ‖ ≤ (∑' j, ‖(a j:ℂ)*ρ 0^j‖)*C := by
    apply ae_of_all
    intro θ
    rw [show ‖f N θ‖ = ‖∑ j ∈ range (N+1), (a j:ℂ)*(angularPoint ρ θ 0)^j‖*‖b θ‖ by
      simp [f]]
    exact mul_le_mul (hS N θ) (hC θ) (norm_nonneg _) (tsum_nonneg fun _ => norm_nonneg _)
  have hcontPoint (i : Fin (r+2)) : Continuous (fun θ : Fin (r+2) → Angle => angularPoint ρ θ i) :=
    continuous_const.mul ((fourier 1).continuous.comp (continuous_apply i))
  have hcontQ : Continuous (fun θ : Fin (r+2) → Angle => Q.eval₂ Complex.ofRealHom (angularPoint ρ θ)) := by
    simp_rw [MvPolynomial.eval₂_eq']
    exact continuous_finsetSum _ (fun _ _ => continuous_const.mul
      (continuous_finsetProd _ (fun i _ => (hcontPoint i).pow _)))
  have hb : Continuous b := hcontQ.mul (angularCharacter_continuous _)
  have hf (N : ℕ) : Continuous (f N) := by
    unfold f
    exact (continuous_finsetSum _ (fun j _ => continuous_const.mul ((hcontPoint 0).pow j))).mul hb
  have hlim (θ : Fin (r+2) → Angle) : Tendsto (fun N => f N θ) atTop (𝓝 (A θ*b θ)) :=
    (((hA θ).tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)).mul_const _
  let : IsFiniteMeasure μ := by unfold μ angularHaar; infer_instance
  have hconv := tendsto_integral_of_dominated_convergence
    (fun _ : Fin (r+2) → Angle => (∑' j, ‖(a j:ℂ)*ρ 0^j‖)*C)
    (fun N => (hf N).aestronglyMeasurable) (integrable_const _) hbound (ae_of_all μ hlim)
  have hQ (j : ℕ) :
      (((MvPolynomial.X 0)^j*Q).coeff m) = extract x ((MvPolynomial.X 0)^j*P) := by
    change (((MvPolynomial.X 0)^j*(D*P*V)).coeff m) = (D*((MvPolynomial.X 0)^j*P)*V).coeff m
    congr 1
    ac_rfl
  have hi (N : ℕ) (hN : x.tailSize ≤ N) :
      (∫ θ, f N θ ∂μ) =
        ((∑ j ∈ range (x.tailSize+1), a j*extract x ((MvPolynomial.X 0)^j*P):ℝ):ℂ) *
          (∏ i, ρ i^m i) := by
    have hterm (j : ℕ) (θ : Fin (r+2) → Angle) :
        (a j:ℂ)*(angularPoint ρ θ 0)^j*b θ =
          (a j:ℂ)*(((MvPolynomial.X 0)^j*Q).eval₂ Complex.ofRealHom (angularPoint ρ θ) *
            angularCharacter (fun i => -(m i:ℤ)) θ) := by
      simp only [b,MvPolynomial.eval₂_mul,MvPolynomial.eval₂_pow,MvPolynomial.eval₂_X,mul_assoc]
    unfold f
    simp only [sum_mul]
    have H (j : ℕ) : Continuous (fun θ => (a j:ℂ)*(angularPoint ρ θ 0)^j*b θ) :=
      (continuous_const.mul ((hcontPoint 0).pow j)).mul hb
    rw [integral_finsetSum _ (fun j _ => (H j).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))]
    simp_rw [hterm,integral_const_mul,μ,integral_eval₂_angularPoint_mul_character,hQ]
    rw [Complex.ofReal_sum,sum_mul]
    simp only [Complex.ofReal_mul,mul_assoc]
    symm
    apply sum_subset (range_mono (Nat.succ_le_succ hN))
    intro j _ hj
    have hj' : x.tailSize < j := by rw [mem_range,not_lt] at hj; omega
    rw [extract_mul_axisPow_zero x P j hj',Complex.ofReal_zero,zero_mul,mul_zero]
  have hconst := tendsto_const_nhds.congr' ((eventually_ge_atTop x.tailSize).mono fun N hN => (hi N hN).symm)
  have hh := tendsto_nhds_unique hconst hconv
  simpa only [b,Q,m,D,V,δ,μ,mul_assoc] using hh

end
end Foulkes.FixedScale.CountCurve
