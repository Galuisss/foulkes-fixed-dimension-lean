import Foulkes.FixedScale.Walls.Pairs

namespace Foulkes.FixedScale.LargeBox.Saddle
open Finset Real Walls
noncomputable section
variable {r n d : ℕ} {x : Configuration r} (z : Saddle x n d) {A δ ε : ℝ}
    {p : Fin (r+3) → ℂ} {i j : Fin (r+3)} {φ χ : Phases r}

def inside (φ : Phases r) := ∀ i, |φ i| ≤ 24*z.inverseLength i

theorem central_inside (h : z.central φ) (hφ : φ 0 = 0) : z.inside φ := by
  intro i
  cases i using Fin.cases with
  | zero => rw [hφ,abs_zero]; exact mul_nonneg (by norm_num) (z.inverseLength_pos _).le
  | succ i =>
    change _ ≤ 24*(z.span i)⁻¹
    rw [← div_eq_mul_inv,le_div_iff₀ (z.span_pos _)]
    linarith only [h i,mul_le_mul_of_nonneg_right (z.span_width i) (abs_nonneg (φ i.succ))]

def leg (φ : Phases r) (p : Fin (r+3) → ℂ) (i : Fin (r+3)) :=
  Complex.exp (p i)*chord (φ i)

theorem leg_move (hA : 1 ≤ A) (hδ : Small r A δ) (hp : p ∈ disk z.v z.inverseLength δ)
    (hφ : |φ i-χ i| ≤ ε*z.inverseLength i) :
    ‖leg φ p i - leg χ p i‖ ≤ 2*exp 1*ε*(exp (z.v i)*z.inverseLength i) := by
  have ht := exp_error (norm_chord (φ i)).le (norm_chord (χ i)).le
  rw [← mul_sub,← Complex.ofReal_sub,norm_mul,Complex.norm_I,one_mul,
    Complex.norm_real,norm_eq_abs,mul_one] at ht
  rw [leg,leg,← mul_sub,norm_mul]
  refine (mul_le_mul (z.radius_exp hA hδ hp i)
    (ht.trans (mul_le_mul_of_nonneg_left hφ (by norm_num))) (norm_nonneg _) (by positivity)).trans_eq ?_
  ring

theorem leg_bound (hA : 1 ≤ A) (hδ : Small r A δ) (hp : p ∈ disk z.v z.inverseLength δ)
    (hφ : z.inside φ) (i) :
    ‖leg φ p i - (exp (z.v i):ℂ)‖ ≤ 50*exp 1*(exp (z.v i)*z.inverseLength i) := by
  have hu := z.leg_move hA hδ hp (i:=i) (φ:=φ) (χ:=0) (ε:=24) (by simpa using hφ i)
  simp only [leg,Pi.zero_apply,chord_zero,mul_one] at hu
  refine (norm_sub_le_norm_sub_add_norm_sub _ (Complex.exp (p i)) _).trans ?_
  unfold leg
  linarith only [hu,z.radius_exp_error hA hδ hp i]

theorem scale_first (h : z.Regular A) (hij : i < j) :
    exp (z.v i)*z.inverseLength i ≤ z.pairScale i j :=
  le_add_of_nonneg_of_le (z.gap_pos h hij).le
    (mul_le_mul_of_nonneg_left (z.inverseLength_mono hij.le) (exp_pos _).le)

theorem scale_second (h : z.Regular A) (hij : i < j) :
    exp (z.v j)*z.inverseLength j ≤ z.pairScale i j :=
  le_add_of_nonneg_of_le (z.gap_pos h hij).le
    (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (z.v_strict h hij).le) (z.inverseLength_pos _).le)

def unitPair (φ : Phases r) (p : Fin (r+3) → ℂ) (e : Fin (r+3) × Fin (r+3)) :=
  (leg φ p e.1-leg φ p e.2)/(z.pairScale e.1 e.2:ℂ)

def pairConstant := 1+100*exp 1

theorem unitPair_bound (h : z.Regular A) (hδ : Small r A δ)
    (hp : p ∈ disk z.v z.inverseLength δ) (hφ : z.inside φ)
    (e : Fin (r+3) × Fin (r+3)) (he : e ∈ pairs (r+3)) :
    ‖z.unitPair φ p e‖ ≤ pairConstant := by
  obtain ⟨i,j⟩ := e
  have hij : i < j := mem_pairs.mp he
  change ‖(leg φ p i-leg φ p j)/(z.pairScale i j:ℂ)‖ ≤ _
  rw [norm_div,Complex.norm_real,norm_eq_abs,abs_of_pos (z.pairScale_pos h hij),
    div_le_iff₀ (z.pairScale_pos h hij),pairConstant]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (exp (z.v i):ℂ) _).trans ?_
  have hh := norm_sub_le_norm_sub_add_norm_sub (exp (z.v i):ℂ) (exp (z.v j):ℂ) (leg φ p j)
  rw [← Complex.ofReal_sub,Complex.norm_real,norm_eq_abs,abs_of_pos (sub_pos.mpr (exp_lt_exp.mpr (z.v_strict h hij))),
    norm_sub_rev (exp (z.v j):ℂ) (leg φ p j)] at hh
  have hg : exp (z.v i) - exp (z.v j) ≤ z.pairScale i j :=
    le_add_of_nonneg_right (mul_nonneg (exp_pos _).le (z.inverseLength_pos _).le)
  linarith only [hh,hg,z.leg_bound h.one hδ hp hφ i,z.leg_bound h.one hδ hp hφ j,
    mul_le_mul_of_nonneg_left (z.scale_first h hij) (exp_pos 1).le,
    mul_le_mul_of_nonneg_left (z.scale_second h hij) (exp_pos 1).le]

theorem unitPair_move (h : z.Regular A) (hδ : Small r A δ)
    (hp : p ∈ disk z.v z.inverseLength δ) (hε : 0 ≤ ε)
    (hφ : ∀ i, |φ i-χ i| ≤ ε*z.inverseLength i)
    (e : Fin (r+3) × Fin (r+3)) (he : e ∈ pairs (r+3)) :
    ‖z.unitPair φ p e - z.unitPair χ p e‖ ≤ ε*pairConstant := by
  have hij := mem_pairs.mp he
  rw [unitPair,unitPair,← sub_div,sub_sub_sub_comm,norm_div,Complex.norm_real,norm_eq_abs,
    abs_of_pos (z.pairScale_pos h hij),div_le_iff₀ (z.pairScale_pos h hij),pairConstant]
  refine (norm_sub_le _ _).trans ?_
  have hu (i) := z.leg_move h.one hδ hp (hφ i)
  have hs := z.pairScale_pos h hij
  linarith only [hu e.1,hu e.2,mul_nonneg hε hs.le,
    mul_le_mul_of_nonneg_left (z.scale_first h hij) (mul_nonneg hε (exp_pos 1).le),
    mul_le_mul_of_nonneg_left (z.scale_second h hij) (mul_nonneg hε (exp_pos 1).le),
    mul_nonneg (mul_nonneg hε (exp_pos 1).le) hs.le]

end
end Foulkes.FixedScale.LargeBox.Saddle
