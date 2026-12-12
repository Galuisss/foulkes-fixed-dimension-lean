import Foulkes.Transition.EmptyMoments.Scaled
import Foulkes.Transition.EmptyCountPole

namespace Foulkes.FixedScale.Transition.EmptyMoments

open Finset Real Spatial EmptyCenter
open scoped Classical

noncomputable section
variable {r : ℕ}

/-- The geometric shell scale after preserving the exact width gap. -/
def insertionShellScale (q : Configuration r) (v s : ℝ) : ℝ :=
  exp (v*((q.a:ℝ)-s+1))*∑ i ∈ range (q.b-q.a), exp v^i

private theorem geom_ratio_eq_sum {x : ℝ} (hx : x < 1) (g : ℕ) :
    (1-x^g)/(1-x) = ∑ i ∈ range g, x^i := by
  rw [geom_sum_eq hx.ne]
  have e₁ : 1-x ≠ 0 := (sub_pos.mpr hx).ne'
  have e₂ : x-1 ≠ 0 := sub_ne_zero.mpr hx.ne
  field_simp [e₁,e₂]
  ring

theorem insertionShellScale_eq_ratio (q : Configuration r) {v : ℝ} (hv : v < 0) (s : ℝ) :
    insertionShellScale q v s = exp (v*((q.a:ℝ)-s+1))*(1-exp v^(q.b-q.a))/(1-exp v) := by
  unfold insertionShellScale
  rw [← geom_ratio_eq_sum (exp_lt_one_iff.mpr hv),← mul_div_assoc]

/-- A perturbation of size at most a constant divided by the largest
width preserves the full geometric shell factor. -/
theorem insertionShellScale_compare (q : Configuration r) {v ν s K : ℝ} (hs : 0 ≤ s) (hν : ν < 0)
    (hK : 1 ≤ K) (hpert : exp ((q.b:ℝ)*(v-ν)) ≤ K) :
    exp v^(q.a+1)*(∑ i ∈ range (q.b-q.a), exp v^i) ≤ K*insertionShellScale q ν s := by
  unfold insertionShellScale
  rw [mul_sum]
  conv_rhs => rw [← mul_assoc,mul_sum]
  apply sum_le_sum
  intro i hi
  have hN : ((q.a+1+i:ℕ):ℝ) ≤ q.b := by
    have h := mem_range.mp hi
    exact_mod_cast (show q.a+1+i ≤ q.b by have := q.a_le_b; omega)
  let j : ℕ := q.a+1+i
  have hΔ : exp ((j:ℝ)*(v-ν)) ≤ K := by
    rcases le_total v ν with h|h
    · exact (exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (sub_nonpos.mpr h))).trans hK
    · exact (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hN (sub_nonneg.mpr h))).trans hpert
  have hJ : exp ν^j ≤ exp (ν*((q.a:ℝ)-s+1))*exp ν^i := by
    rw [← exp_nat_mul,← exp_nat_mul,← exp_add]
    exact exp_le_exp.mpr (by unfold j; push_cast; nlinarith only [mul_nonpos_of_nonpos_of_nonneg hν.le hs])
  calc
    _ = exp ((j:ℝ)*(v-ν))*exp ν^j := by
      rw [← pow_add,← exp_nat_mul,← exp_nat_mul,← exp_add]
      congr 1
      ring
    _ ≤ _ := (mul_le_mul hΔ hJ (by positivity) (zero_le_one.trans hK)).trans_eq (by ring)

/-- The shell insertion is bounded throughout the count disk, on every
spatial phase of the given complex logarithms. -/
theorem norm_shell_shift_le (q : Configuration r) (p : Fin (r+2) → ℂ) (φ : Fin (r+2) → ℝ) (ξ : ℂ)
    {R K B ν s : ℝ} {w : ℂ} (hw : ‖w‖ ≤ R) (hp : (p 0).re < 0)
    (hsep : ∀ i : Fin (r+1), (p i.succ).re < (p 0).re)
    (hξ : exp (ξ.re+R) ≤ 2) (hSmall : exp (ξ.re+R)*exp (p 0).re^(q.a+1) ≤ 1/2)
    (hK : 1 ≤ K) (hpert : exp ((q.b:ℝ)*((p 0).re-ν)) ≤ K) (hν : ν < 0) (hs : 0 ≤ s)
    (hB : (∏ i : Fin (r+1), (1-exp ((p i.succ).re-(p 0).re))⁻¹) ≤ B) :
    ‖shell q (ξ+w) (move p φ)‖ ≤ 3*K*B*insertionShellScale q ν s := by
  let y := radii (move p φ)
  let z := Complex.exp (ξ+w)
  let x := exp (p 0).re
  let G := (∏ i : Fin (r+1), (1-exp ((p i.succ).re-(p 0).re))⁻¹)-1
  have hy (i : Fin (r+2)) : ‖y i‖ = exp (p i).re := by simp [y,radii,move,phase,Complex.norm_exp]
  have hz : ‖z‖ ≤ exp (ξ.re+R) := by
    unfold z
    rw [Complex.norm_exp,Complex.add_re]
    exact exp_le_exp.mpr (add_le_add_right ((Complex.re_le_norm w).trans hw) _)
  have hx : 0 < x := exp_pos _
  have hx' : x < 1 := exp_lt_one_iff.mpr hp
  have hRatio (i : Fin (r+1)) : ‖y i.succ‖/‖y 0‖ = exp ((p i.succ).re-(p 0).re) := by
    rw [hy,hy,exp_sub]
  have h := complexPositiveCountPressure_increment_norm_le q.a_le_b y z (by simpa only [hy] using hx)
    (by simpa only [hy] using hx') (fun i ↦ by rw [hRatio]; exact exp_lt_one_iff.mpr (sub_neg.mpr (hsep i)))
    (by rw [hy]; exact (mul_le_mul_of_nonneg_right hz (pow_nonneg (exp_pos _).le _)).trans hSmall)
  simp only [hy,← exp_sub] at h
  have hG : 0 ≤ G := by
    unfold G
    exact sub_nonneg.mpr (one_le_prod₀ fun i _ ↦ one_le_inv₀ (sub_pos.mpr
      (exp_lt_one_iff.mpr (sub_neg.mpr (hsep i)))) |>.mpr (sub_le_self _ (exp_pos _).le))
  have hG' : G ≤ B := (sub_le_self _ zero_le_one).trans hB
  have hShell := insertionShellScale_compare q hs hν hK hpert
  have hL : 0 ≤ x^(q.a+1)*(∑ i ∈ range (q.b-q.a), x^i) :=
    mul_nonneg (pow_nonneg hx.le _) (sum_nonneg fun i _ ↦ pow_nonneg hx.le _)
  change ‖shell q (ξ+w) (move p φ)‖ ≤ _ at h
  have h' := h.trans_eq (show (3/2:ℝ)*‖z‖*x^(q.a+1)*(1-x^(q.b-q.a))/(1-x)*G =
      ((3/2:ℝ)*‖z‖)*(x^(q.a+1)*(∑ i ∈ range (q.b-q.a),x^i))*G by
    rw [← geom_ratio_eq_sum hx']
    ring)
  refine h'.trans ?_
  have h₁ : (3/2:ℝ)*‖z‖ ≤ 3 := by linarith only [hz.trans hξ]
  have h₂ := mul_le_mul (mul_le_mul h₁ hShell hL (by norm_num)) hG' hG
    (mul_nonneg (by norm_num) (hL.trans hShell))
  exact h₂.trans_eq (by ring)

/-- The insertion scale used by the saddle comparison can be expressed
with either the exact geometric width or a comparable row scale. -/
theorem insertionShellScale_le_rowScale (q : Configuration r) {ν s A C : ℝ} (hν : ν < 0)
    (hWidth : width (fun _ : Fin (r+2) ↦ ν) 0 ≤ C*A) :
    insertionShellScale q ν s ≤ C*(A*exp (ν*((q.a:ℝ)-s))*(1-exp ν^(q.b-q.a))) := by
  have hgap : 0 ≤ 1-exp ν^(q.b-q.a) := sub_nonneg.mpr (pow_le_one₀ (exp_pos _).le (exp_le_one_iff.mpr hν.le))
  have he : exp (ν*((q.a:ℝ)-s+1)) ≤ exp (ν*((q.a:ℝ)-s)) :=
    exp_le_exp.mpr (by linarith only [hν])
  rw [insertionShellScale_eq_ratio q hν]
  have hh : 0 ≤ exp (ν*((q.a:ℝ)-s))*(1-exp ν^(q.b-q.a)) := mul_nonneg (exp_pos _).le hgap
  have hs := mul_le_mul (mul_le_mul_of_nonneg_right he hgap) hWidth (zero_le_one.trans (width_ge (fun _ ↦ hν) _)) hh
  simpa only [width,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using hs

end
end Foulkes.FixedScale.Transition.EmptyMoments
