import Foulkes.FixedScale.LargeBox.WeylCentral

namespace Foulkes.FixedScale.LargeBox
open Finset Real MeasureTheory Filter Topology
noncomputable section

def closedCube (r : ℕ) : Set (Phases r) := Set.Icc (fun _ => -π) (fun _ => π)

theorem cube_ae (r : ℕ) : cube (r+3) =ᵐ[volume] closedCube r := by
  exact Measure.univ_pi_Ioc_ae_eq_Icc (μ:=fun _ : Fin (r+3) => (volume : Measure ℝ))
    (f:=fun _ => -π) (g:=fun _ => π)

theorem cube_mem {r : ℕ} {v : Phases r} : v ∈ closedCube r ↔ ∀ i, |v i| ≤ π := by
  simp only [closedCube,Set.mem_Icc,Pi.le_def,abs_le,forall_and]

namespace Saddle
variable {r n d : ℕ} {x : Configuration r} (z : Saddle x n d) {A C : ℝ}

def relative (v : Phases r) :=
  Complex.exp (z.centeredLog (v 0) (spatialPhase v)) * z.phaseError v

theorem continuous_relative : Continuous z.relative := by
  have hc : Continuous fun v : Phases r =>
      Complex.exp (z.centeredLog (v 0) (spatialPhase v)) := by
    have hl (α : Atom r d) : Continuous fun v : Phases r =>
        AtomLog.linear (exp (affineColorLog α z.u z.v))
          (affineColorLog α (v 0) (spatialPhase v)) 1 := by
      have hp : ‖(exp (affineColorLog α z.u z.v):ℂ)‖ < 1 := by
        rw [Complex.norm_real,norm_eq_abs,abs_of_pos (exp_pos _)]
        exact exp_lt_one_iff.mpr (z.eqs.2.1 α)
      have ha (t : ℝ) : Continuous fun v : Phases r =>
          AtomLog.arg (exp (affineColorLog α z.u z.v))
            (affineColorLog α (v 0) (spatialPhase v)) t :=
        continuous_const.mul (((continuous_const.mul
          (Complex.continuous_ofReal.comp (affine_continuous α))).mul continuous_const).cexp)
      have hv (t : ℝ) : Continuous fun v : Phases r =>
          AtomLog.value (exp (affineColorLog α z.u z.v))
            (affineColorLog α (v 0) (spatialPhase v)) t :=
        ((continuous_const.sub (ha t)).clog (fun _ => AtomLog.slit _ hp _)).neg
      simp_rw [AtomLog.linear,AtomLog.density_real]
      exact ((hv 1).sub (hv 0)).sub
        (((continuous_const.mul (Complex.continuous_ofReal.comp (affine_continuous α))).mul
        continuous_const).mul continuous_const)
    exact (continuous_finsetSum _ fun α _ => hl α).cexp
  exact hc.mul z.phase_continuous

theorem pulse_eq : z.pulse = z.domain.indicator z.relative := by
  funext v
  by_cases hv : v ∈ z.domain <;> simp [hv,pulse,kernel,relative]

theorem pulse_integral : ∫ v, z.pulse v = ∫ v in closedCube r,z.pulse v := by
  have he : (closedCube r).indicator z.pulse = z.pulse := by
    funext v
    by_cases h : v ∈ closedCube r
    · rw [Set.indicator_of_mem h]
    have h' : v ∉ z.domain := fun hv => h (cube_mem.mpr hv.1)
    rw [Set.indicator_of_notMem h,z.pulse_eq,Set.indicator_of_notMem h']
  rw [← integral_indicator (show MeasurableSet (closedCube r) from measurableSet_Icc),he]

include z in
theorem n_one : (1:ℝ) ≤ n := by
  exact_mod_cast (show 1 ≤ n by have := z.hn; have := x.a_ge_two; omega)

theorem size_upper (hC : 1 ≤ C) (hd : (d:ℝ) ≤ C*n) (i) :
    z.sizes i ≤ (1+C)*(n:ℝ)^2 := by
  have hn := z.n_one
  have hnp := z.n_pos
  have hsq : √(n:ℝ) ≤ n := (Real.sqrt_le_iff).mpr ⟨hnp.le,by nlinarith⟩
  have hcap : 1 ≤ (1+C)*n := one_le_mul_of_one_le_of_one_le (by linarith) hn
  rw [pow_two,← mul_assoc]
  cases i using Fin.cases with
  | zero =>
    change √(n:ℝ) ≤ _
    exact hsq.trans (le_mul_of_one_le_left hnp.le hcap)
  | succ i =>
    have hw : weight x i.succ ≤ (d:ℝ)*n :=
      (single_le_sum (f:=weight x) (fun _ _ => (weight_pos _ _).le)
        (mem_univ _)).trans_eq z.size
    have hs : z.span i ≤ (1+C)*n := by
      unfold span
      linarith only [(div_le_iff₀ hnp).mpr hw,hd,hn]
    have he : √(n*z.odds i) ≤ (n:ℝ) :=
      (sqrt_le_sqrt (mul_le_of_le_one_right hnp.le (z.odds_le_one i))).trans hsq
    exact mul_le_mul hs he (sqrt_nonneg _) (zero_le_one.trans hcap)

theorem outer_bound (h : z.Regular A) (hv : z.narrow) (hC : 1 ≤ C) (hd : (d:ℝ) ≤ C*n)
    (v : Phases r) (hs : v ∈ closedCube r) :
    ‖z.relative v - z.pulse v‖ ≤ exp (-damping r A*n) *
      ((1+π*(1+C))*(n:ℝ)^2)^((r+3)*(r+3)) := by
  have hp := zero_lt_one.trans_le hC
  by_cases hdom : v ∈ z.domain
  · rw [z.pulse_eq,Set.indicator_of_mem hdom,sub_self,norm_zero]
    positivity
  have hb := cube_mem.mp hs
  have ho : ¬z.central (spatialPhase v) := fun hh => hdom ⟨hb,hh⟩
  have hφ : ∀ i, |spatialPhase v i| ≤ π := by
    intro i; cases i using Fin.cases with
    | zero => simpa [spatialPhase] using pi_pos.le
    | succ i => exact hb _
  rw [z.pulse_eq,Set.indicator_of_notMem hdom,sub_zero,relative,norm_mul]
  refine mul_le_mul (z.outer_decay _ _ h rfl hφ (hb _) ho) ?_ (norm_nonneg _) (exp_pos _).le
  let w : Phases r := fun i => v i * z.sizes i
  have he : z.scale w = v := by
    funext i
    rw [z.scale_eval]
    exact mul_div_cancel_right₀ _ (z.sizes_pos i).ne'
  have hw : ‖w‖ ≤ π*((1+C)*(n:ℝ)^2) := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    rw [norm_eq_abs,abs_mul,abs_of_pos (z.sizes_pos i)]
    exact mul_le_mul (hb i) (z.size_upper hC hd i) (z.sizes_pos i).le pi_pos.le
  have hwel := z.weyl_envelope h hv w
  rw [he] at hwel
  refine hwel.trans (pow_le_pow_left₀ (by positivity) ?_ _)
  linarith only [hw,one_le_pow₀ z.n_one (n:=2)]

end Saddle
end
end Foulkes.FixedScale.LargeBox
