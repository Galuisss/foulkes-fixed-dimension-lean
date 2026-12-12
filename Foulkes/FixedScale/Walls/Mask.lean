import Foulkes.FixedScale.Walls.Cluster

namespace Foulkes.FixedScale.LargeBox
open Filter Topology Equiv Finset Real Walls MeasureTheory
open scoped Classical
noncomputable section
variable {r : ℕ} (B : Finset (Fin (r+3)))

/-- Keep the angular variables of bounded rows. -/
def retained (v : Phases r) (i : Fin (r+3)) := if i ∈ B then spatialPhase v i else 0

theorem retained_continuous : Continuous (retained B) := by
  apply continuous_pi
  intro i
  by_cases hi : i ∈ B
  · simpa only [retained,hi,ite_true] using! (continuous_apply i).comp Saddle.spatial_continuous
  · simp only [retained,hi,ite_false]; exact continuous_const

namespace Saddle
variable {n d : ℕ} {x : Configuration r} (z : Saddle x n d)
    {A δ : ℝ} {G : Subgroup (Perm (Fin (r+3)))} {p : Fin (r+3) → ℂ}

theorem retained_inside {v : Phases r} (hv : v ∈ z.domain) : z.inside (retained B v) := by
  intro i
  by_cases hi : i ∈ B
  · rw [retained,ite_eq_left hi]; exact z.central_inside hv.2 rfl i
  · rw [retained,ite_eq_right hi,abs_zero]; exact mul_nonneg (by norm_num) (z.inverseLength_pos _).le

theorem uniform_mask_error {v : Phases r} (hv : v ∈ z.domain) (i) :
    |spatialPhase v i-retained B v i| ≤ 24*z.inverseLength i := by
  by_cases hi : i ∈ B
  · rw [retained,ite_eq_left hi,sub_self,abs_zero]
    exact mul_nonneg (by norm_num) (z.inverseLength_pos _).le
  · rw [retained,ite_eq_right hi,sub_zero]; exact z.central_inside hv.2 rfl i

def displacement (v : Phases r) :=
  ∑ i ∈ Bᶜ, |v i|/√(z.massScale i)

theorem displacement_nonneg (v : Phases r) : 0 ≤ z.displacement B v :=
  sum_nonneg fun _ _ => by positivity

theorem mask_error (v : Phases r) (i) :
    |spatialPhase (z.scale v) i-retained B (z.scale v) i| ≤ z.displacement B v*z.inverseLength i := by
  have hn := mul_nonneg (z.displacement_nonneg B v) (z.inverseLength_pos i).le
  by_cases hi : i ∈ B
  · simpa only [retained,hi,ite_true,sub_self,abs_zero] using hn
  rw [retained,ite_eq_right hi,sub_zero]
  have hl : |v i|/√(z.massScale i) ≤ z.displacement B v :=
    single_le_sum (f:=fun j => |v j|/√(z.massScale j)) (fun _ _ => by positivity)
      (mem_compl.mpr hi)
  cases i using Fin.cases with
  | zero => exact (abs_zero (α:=ℝ)).le.trans hn
  | succ i =>
    rw [inverseLength,← div_eq_mul_inv,le_div_iff₀ (z.length_pos _),mul_comm]
    change z.span i * |spatialPhase (z.scale v) i.succ| ≤ _
    rw [← abs_of_pos (z.span_pos i),← abs_mul,z.span_scale,abs_div,
      abs_of_pos (sqrt_pos.mpr (z.massScale_pos _))]
    exact hl

theorem analyticKernel_continuous (h : z.Regular A) (hδ : Small r A δ)
    (hp : p ∈ disk z.v z.inverseLength δ) :
    Continuous (fun v => z.analyticKernel v p) := by
  have hc (α : Atom r d) := (z.deformed_norm h hδ hp α).trans_lt (maxRadius_lt h.one)
  have hv (α : Atom r d) (t : ℝ) : Continuous (fun v : Phases r =>
      AtomLog.value (z.deformed p α) (affineColorLog α (v 0) (spatialPhase v)) t) := by
    apply Continuous.neg
    apply Continuous.clog
    · unfold AtomLog.arg
      exact continuous_const.sub (continuous_const.mul (((continuous_const.mul
        (Complex.continuous_ofReal.comp (affine_continuous α))).mul continuous_const).cexp))
    · intro v; exact AtomLog.slit _ (hc α) _
  apply Continuous.cexp
  apply Continuous.add
  · apply continuous_finsetSum
    intro α _
    simp only [AtomLog.linear,AtomLog.density,AtomLog.arg,Complex.ofReal_zero,mul_zero,
      Complex.exp_zero,mul_one]
    exact ((hv α 1).sub (hv α 0)).sub (((continuous_const.mul
      (Complex.continuous_ofReal.comp (affine_continuous α))).mul continuous_const).mul continuous_const)
  · apply Continuous.mul continuous_const
    exact continuous_finsetSum _ fun i _ =>
      (Complex.continuous_ofReal.comp ((continuous_apply i).comp spatial_continuous)).mul continuous_const

theorem weylPoly_continuous (p : Fin (r+3) → ℂ) :
    Continuous (fun φ => weylPoly φ p) := by
  unfold weylPoly vandermondeFactor leg chord
  fun_prop

theorem masked_continuous (h : z.Regular A) (hδ : Admissible r A δ)
    (hg : z.Cluster G δ) :
    Continuous (fun v => z.averagedError G v (retained B v)) := by
  apply Continuous.div_const
  apply continuous_finsetSum
  intro σ _
  have hb : z.basePoint ∈ disk z.v z.inverseLength (δ/4) := by
    intro i
    simp only [basePoint,sub_self,norm_zero]
    exact mul_nonneg (by have := hδ.pos; positivity) (z.inverseLength_pos _).le
  have hp := disk_perm hδ.pos (hg.disk σ) hb
  exact continuous_const.mul ((z.analyticKernel_continuous h hδ.toSmall hp).mul
    (((weylPoly_continuous _).comp spatial_continuous).sub
      ((weylPoly_continuous _).comp (retained_continuous B))))

end Saddle
end
end Foulkes.FixedScale.LargeBox
