import Foulkes.Transition.EmptyCenter.Basic

namespace Foulkes.FixedScale.Transition.EmptyCenter

open Finset
open scoped Classical
noncomputable section

private theorem one_sub_exp_slit {z : ℂ} (hz : z.re < 0) :
    1-Complex.exp z ∈ Complex.slitPlane := by
  apply Or.inl
  exact sub_pos.mpr ((Complex.re_le_norm _).trans_lt (by
    rw [Complex.norm_exp]; exact Real.exp_lt_one_iff.mpr hz))

private theorem differentiableAt_centered {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {p : E} {z h : E → ℂ} (hz : DifferentiableAt ℂ z p) (hh : DifferentiableAt ℂ h p)
    (h₀ : (z p).re < 0) (h₁ : (z p+h p).re < 0) :
    DifferentiableAt ℂ (fun w => centered (z w) (h w)) p := by
  unfold centered potential density
  have hE := hz.cexp
  have hd : DifferentiableAt ℂ (fun w : E => 1-Complex.exp (z w)) p := hE.const_sub 1
  have hn : (fun w : E => 1-Complex.exp (z w)) p ≠ 0 := Complex.slitPlane_ne_zero (one_sub_exp_slit h₀)
  have hC := ((hz.add hh).cexp.const_sub 1).clog (one_sub_exp_slit h₁)
  have hR : DifferentiableAt ℂ (fun w : E => Complex.exp (z w)/(1-Complex.exp (z w))) p := by
    convert hE.mul (hd.inv hn) using 1
    funext w
    exact div_eq_mul_inv _ _
  exact (hC.neg.sub ((hE.const_sub 1).clog (one_sub_exp_slit h₀)).neg).sub (hR.mul hh)

variable {r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private theorem differentiableAt_endpointCenter (d n : ℕ) (φ : Fin (r+2) → ℝ) {z : E}
    {p : E → Fin (r+2) → ℂ} {s ξ : E → ℂ} (hp : DifferentiableAt ℂ p z)
    (hs : DifferentiableAt ℂ s z) (hξ : DifferentiableAt ℂ ξ z)
    (h0 : (p z 0).re < 0)
    (hA : ∀ i ∈ range d, ((p z 0)*((n:ℂ)+i+1-s z)).re < 0 ∧
      ((move (p z) φ 0)*((n:ℂ)+i+1-s z)).re < 0)
    (hK : ∀ i : PositiveAlphabet r d, (ξ z+spatialLog i (p z)).re < 0) :
    DifferentiableAt ℂ (fun w => endpointCenter d n (s w) (ξ w) (p w) φ) z := by
  have hp' (i : Fin (r+2)) : DifferentiableAt ℂ (fun w => p w i) z := by
    change DifferentiableAt ℂ ((fun w : Fin (r+2) → ℂ => w i) ∘ p) z
    exact (differentiableAt_apply (𝕜:=ℂ) i (p z)).comp z hp
  have hφre : (phase φ 0).re = 0 := by
    simp only [phase,Complex.mul_re,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,mul_zero,sub_zero]
  unfold endpointCenter axisSum
  apply DifferentiableAt.add
  · apply DifferentiableAt.fun_sum
    intro i hi
    apply DifferentiableAt.sub
    · apply differentiableAt_centered ((hp' 0).mul_const _) (differentiableAt_const _)
      · rw [show (i:ℂ)+1 = ((i+1:ℝ):ℂ) by push_cast; ring,Complex.mul_re,
          Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
        exact mul_neg_of_neg_of_pos h0 (by positivity)
      · rw [← add_mul,show (i:ℂ)+1 = ((i+1:ℝ):ℂ) by push_cast; ring,
          Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,Complex.add_re,
          hφre,add_zero]
        exact mul_neg_of_neg_of_pos h0 (by positivity)
    · have h := hs.const_sub ((n:ℂ)+i+1)
      refine differentiableAt_centered ((hp' 0).mul h) (h.const_mul _) (hA i hi).1 ?_
      rw [← add_mul]
      exact (hA i hi).2
  · apply DifferentiableAt.fun_sum
    intro i _
    have he : DifferentiableAt ℂ (fun w => spatialLog i (p w)) z := by
      unfold spatialLog
      exact DifferentiableAt.fun_sum fun k _ => (hp' k).const_mul _
    refine differentiableAt_centered (hξ.add he) (differentiableAt_const _) (hK i) ?_
    rw [Complex.add_re,spatialLog_phase,Complex.mul_re,Complex.I_re,Complex.I_im,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,sub_zero,add_zero]
    exact hK i

/-- The centered mixed exponent is holomorphic along a complex saddle
extension as long as the actual axis and color poles stay in the unit disk. -/
theorem differentiableAt_mixedCenter (q : Configuration r) (t : ℝ) (φ : Fin (r+2) → ℝ) {z : E}
    {p : E → Fin (r+2) → ℂ} {s ξ : E → ℂ} (hp : DifferentiableAt ℂ p z)
    (hs : DifferentiableAt ℂ s z) (hξ : DifferentiableAt ℂ ξ z)
    (h0 : (p z 0).re < 0)
    (hA : ∀ n ∈ ({q.a,q.b} : Finset ℕ), ∀ i ∈ range q.b,
      ((p z 0)*((n:ℂ)+i+1-s z)).re < 0 ∧ ((move (p z) φ 0)*((n:ℂ)+i+1-s z)).re < 0)
    (hK : ∀ d ∈ ({q.a,q.b} : Finset ℕ), ∀ i : PositiveAlphabet r d, (ξ z+spatialLog i (p z)).re < 0) :
    DifferentiableAt ℂ (fun w => mixedCenter q t (s w) (ξ w) (p w) φ) z := by
  unfold mixedCenter
  have h₀ := differentiableAt_endpointCenter q.a q.b φ hp hs hξ h0
    (fun i hi => hA q.b (mem_insert_of_mem (mem_singleton_self _)) i
      (mem_range.mpr ((mem_range.mp hi).trans_le q.a_le_b))) (hK q.a (mem_insert_self _ _))
  have h₁ := differentiableAt_endpointCenter q.b q.a φ hp hs hξ h0
    (hA q.a (mem_insert_self _ _)) (hK q.b (mem_insert_of_mem (mem_singleton_self _)))
  exact (h₀.const_mul _).add (h₁.const_mul _)

end
end Foulkes.FixedScale.Transition.EmptyCenter
