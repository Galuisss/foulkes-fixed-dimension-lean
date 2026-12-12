import Foulkes.Transition.Box.Gaussian
import Foulkes.Transition.Box.SpatialCumulants

namespace Foulkes.FixedScale.Transition.Box
open Finset Foulkes.Finite Real LargeBox
open scoped Classical
noncomputable section

variable {r d : ℕ}

def countVariance (S : Finset (Atom r d)) (u : ℝ) (v : Fin (r+3) → ℝ) : ℝ :=
  ∑ α ∈ S, binaryCurvature (affineColorLog α u v)

theorem binaryCurvature_nonneg (a : ℝ) : 0 ≤ binaryCurvature a :=
  div_nonneg (exp_pos _).le (sq_nonneg _)

theorem countVariance_nonneg (S : Finset (Atom r d)) (u : ℝ) (v : Fin (r+3) → ℝ) :
    0 ≤ countVariance S u v :=
  sum_nonneg fun _ _ => binaryCurvature_nonneg _

theorem pressureQuadratic_count (S : Finset (Atom r d)) (u ψ : ℝ) (v : Fin (r+3) → ℝ) :
    pressureQuadratic S u v ψ 0 = countVariance S u v*ψ^2 := by
  simp only [pressureQuadratic,countVariance,affineColorLog,Pi.zero_apply,mul_zero,sum_const_zero,add_zero]
  rw [sum_mul]

theorem curvature_count_le_joint (S : Finset (Atom r d)) (u ψ : ℝ) (v φ : Fin (r+3) → ℝ) :
    countVariance S u v*ψ^2 ≤
      2*pressureQuadratic S u v ψ φ + 2*pressureQuadratic S u v 0 φ := by
  rw [countVariance,sum_mul,pressureQuadratic,pressureQuadratic,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro α _
  have hphase : ψ = affineColorLog α ψ φ-affineColorLog α 0 φ := by simp [affineColorLog]
  have hsq := sq_nonneg (affineColorLog α ψ φ+affineColorLog α 0 φ)
  have hu := mul_le_mul_of_nonneg_left hsq (binaryCurvature_nonneg (affineColorLog α u v))
  rw (occs := .pos [1]) [hphase]
  nlinarith only [hu]

theorem pressureQuadratic_le_separate (S : Finset (Atom r d)) (u ψ : ℝ) (v φ : Fin (r+3) → ℝ) :
    pressureQuadratic S u v ψ φ ≤
      2*(countVariance S u v*ψ^2+pressureQuadratic S u v 0 φ) := by
  rw [pressureQuadratic,pressureQuadratic,countVariance,sum_mul,← sum_add_distrib,mul_sum]
  apply sum_le_sum
  intro α _
  have hph : affineColorLog α ψ φ = ψ+affineColorLog α 0 φ := by simp [affineColorLog]
  have hsq := mul_nonneg (binaryCurvature_nonneg (affineColorLog α u v))
    (sq_nonneg (ψ-affineColorLog α 0 φ))
  rw [hph]
  nlinarith only [hsq]

theorem binaryThird_le_curvature {a δ : ℝ} (hδ : 0 < δ) (ha : exp a ≤ 1-δ) :
    binaryThird a ≤ (2/δ)*binaryCurvature a := by
  have hgap : δ ≤ 1-exp a := by linarith only [ha]
  have hgap' := hδ.trans_le hgap
  have htop : 1+exp a ≤ 2 := by linarith only [ha,hδ]
  have hrat : (1+exp a)/(1-exp a) ≤ 2/δ := by
    rw [div_le_div_iff₀ hgap' hδ]
    exact mul_le_mul htop hgap hδ.le (by norm_num)
  unfold binaryThird binaryCurvature
  refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right hrat (div_nonneg (exp_pos _).le (sq_nonneg _)))
  field_simp [hgap'.ne']

def countPole (u : ℝ) := 1-exp u

theorem countPole_pos {u : ℝ} (hu : u < 0) : 0 < countPole u :=
  sub_pos.mpr (exp_lt_one_iff.mpr hu)

theorem atom_gap_ge_countPole {u : ℝ} {v : Fin (r+3) → ℝ} (hv : ∀ i, v i ≤ 0) (α : Atom r d) :
    atomRadius u v α ≤ 1-countPole u := by
  rw [countPole,sub_sub_cancel]
  unfold atomRadius affineColorLog
  exact exp_le_exp.mpr (add_le_of_nonpos_right (sum_nonpos fun i _ =>
    mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (hv i)))

namespace Rectangle
variable (B : Rectangle r d) {S : Finset (Atom r d)} {u ψ R L U δ : ℝ}
    {v φ : Fin (r+3) → ℝ} {e : Fin (r+2) → ℝ}

/-- The joint form has the true count variance as count scale once the
pure spatial form is bounded on the box scale. -/
theorem jointVariance_bounds (hR : 0 ≤ R) (he : ∀ i, 0 ≤ e i)
    (hL : 0 < L) (hU : 0 ≤ U)
    (hlo : L*(R*B.diagonal e ψ φ) ≤ pressureQuadratic S u v ψ φ)
    (hhi : pressureQuadratic S u v 0 φ ≤ U*(R*B.diagonal e 0 φ)) :
    countVariance S u v*ψ^2+R*B.diagonal e 0 φ ≤
      (2+(2*U+1)/L)*pressureQuadratic S u v ψ φ ∧
    pressureQuadratic S u v ψ φ ≤
      (2*max 1 U)*(countVariance S u v*ψ^2+R*B.diagonal e 0 φ) := by
  let Q := pressureQuadratic S u v ψ φ
  let P := pressureQuadratic S u v 0 φ
  let W := R*B.diagonal e 0 φ
  let N := countVariance S u v*ψ^2
  have hW₀ : 0 ≤ W := mul_nonneg hR (add_nonneg (sq_nonneg _) (sum_nonneg fun i _ =>
    mul_nonneg (he i) (sq_nonneg _)))
  have hN₀ : 0 ≤ N := mul_nonneg (countVariance_nonneg S u v) (sq_nonneg _)
  have hW : L*W ≤ Q := by
    have hd : B.diagonal e 0 φ ≤ B.diagonal e ψ φ := by
      unfold diagonal
      simp only [zero_pow (by decide : 2 ≠ 0),zero_add]
      exact le_add_of_nonneg_left (sq_nonneg _)
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd hR) hL.le).trans hlo
  have hN : N ≤ 2*Q+2*P := curvature_count_le_joint S u ψ v φ
  refine ⟨?_,?_⟩
  · change N+W ≤ (2+(2*U+1)/L)*Q
    have hw : W ≤ Q/L := (le_div_iff₀ hL).mpr (hW.trans_eq' (mul_comm _ _))
    have hterm := mul_le_mul_of_nonneg_left hw (show 0 ≤ 2*U+1 by positivity)
    have hhi' : P ≤ U*W := hhi
    calc
      _ ≤ 2*Q+(2*U+1)*W := by linarith only [hN,hhi']
      _ ≤ 2*Q+(2*U+1)*(Q/L) := add_le_add le_rfl hterm
      _ = _ := by ring
  · change Q ≤ (2*max 1 U)*(N+W)
    have h := pressureQuadratic_le_separate S u ψ v φ
    change Q ≤ 2*(N+P) at h
    have h₁ := le_mul_of_one_le_left hN₀ (le_max_left 1 U)
    have h₂ := hhi.trans (mul_le_mul_of_nonneg_right (le_max_right 1 U) hW₀)
    linarith only [h,h₁,h₂]

theorem count_cumulant_third (hδ : 0 < δ) (hp : ∀ α ∈ S, atomRadius u v α ≤ 1-δ) :
    B.cumulant S u v 0 binaryThird ≤ (2/δ)*countVariance S u v := by
  simp only [cumulant,Pi.zero_apply,pow_zero,prod_const_one,mul_one,countVariance,mul_sum]
  exact sum_le_sum fun α hα => binaryThird_le_curvature hδ (hp α hα)

theorem true_count_cubic_control (hδ : 0 < δ) (hp : ∀ α ∈ S, atomRadius u v α ≤ 1-δ) :
    B.cubicControl S u v ψ φ ≤
      2*(r+3:ℝ)^3 * ((2/δ)*countVariance S u v*|ψ|^3 +
        ∑ i, B.cumulant S u v (Pi.single i 3) binaryThird * |(B.width i:ℝ)*φ i.succ|^3) := by
  unfold cubicControl
  exact mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_right (B.count_cumulant_third hδ hp)
      (pow_nonneg (abs_nonneg ψ) 3)) le_rfl)
    (by positivity)

end Rectangle
end
end Foulkes.FixedScale.Transition.Box
