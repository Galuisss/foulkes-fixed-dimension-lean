import Foulkes.FixedScale.LargeBox.Weyl
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

namespace Foulkes.FixedScale.LargeBox
open Real Finset Saddle
noncomputable section

def jump (u : ℝ) := chord u - 1 - Complex.I*u

theorem chord_add (u v : ℝ) : chord (u+v) = chord u*chord v := by
  simp [chord,mul_add,Complex.exp_add]

theorem chord_sub_one (u : ℝ) : ‖chord u - 1‖ ≤ 2 :=
  (norm_sub_le _ _).trans (by rw [norm_chord,norm_one];norm_num)

theorem chord_shift (θ u : ℝ) (k : ℕ) (hk : 1 ≤ k) :
    ‖chord (θ+k*u) - chord θ - k*(chord u-1)‖ ≤ 4*|θ|+6*(k-1:ℝ) := by
  by_cases he : k=1
  · subst k
    rw [Nat.cast_one,one_mul,Nat.cast_one,one_mul,chord_add,
      show chord θ*chord u-chord θ-(chord u-1) = (chord θ-1)*(chord u-1) by ring,
      norm_mul]
    exact (mul_le_mul (chord_bound _) (chord_sub_one _) (norm_nonneg _) (by positivity)).trans_eq
      (by ring)
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,Complex.norm_natCast]
  have h₁ := norm_sub_le (chord (θ+k*u)) (chord θ)
  rw [norm_chord,norm_chord] at h₁
  linarith only [hk',abs_nonneg θ,h₁,mul_le_mul_of_nonneg_left (chord_sub_one u)
    (Nat.cast_nonneg (α:=ℝ) k)]

namespace AtomLog
variable {a : ℝ}

theorem value_approx (ha : a < 0) (θ : ℝ) :
    ‖value (exp a) θ 1 - (binaryDensity a:ℂ)*chord θ‖ ≤ 2*exp a*binaryDensity a := by
  let p := exp a
  have hp : 0 < p := exp_pos _
  have hq : p < 1 := exp_lt_one_iff.mpr ha
  have he : ‖-((p:ℂ)*chord θ)‖ = p := by
    rw [norm_neg,norm_mul,norm_chord,mul_one,Complex.norm_real,norm_eq_abs,abs_of_pos hp]
  have hu := Complex.norm_log_one_add_sub_self_le (he.trans_lt hq)
  rw [he,← sub_eq_add_neg,sub_neg_eq_add] at hu
  have hd : binaryDensity a-p = p*binaryDensity a := by
    change p/(1-p)-p=p*(p/(1-p))
    field_simp [(sub_pos.mpr hq).ne'];ring
  have hm := Color.density_nonneg ha
  have hf : value (exp a) θ 1 = -Complex.log (1-(p:ℂ)*chord θ) := by
    simp only [value,arg,Complex.ofReal_one,mul_one];rfl
  rw [hf]
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((p:ℂ)*chord θ) _).trans ?_
  rw [show -Complex.log (1 - (p:ℂ) * chord θ) - p * chord θ = -(Complex.log (1 - (p:ℂ) * chord θ) + p * chord θ) by ring, norm_neg,← sub_mul,norm_mul,norm_chord,mul_one,← Complex.ofReal_sub,
    Complex.norm_real,norm_eq_abs,abs_sub_comm,hd,abs_of_nonneg (mul_nonneg hp.le hm)]
  have heq : p^2 * (1-p)⁻¹ = p*binaryDensity a := by
    change _ = p*(p/(1-p))
    rw [sq,div_eq_mul_inv,mul_assoc]
  change _ ≤ 2*p*binaryDensity a
  linarith only [hu,heq,mul_nonneg hp.le hm]

theorem linear_jump (ha : a < 0) (θ u : ℝ) (k : ℕ) (hk : 1 ≤ k) :
    ‖linear (exp a) (θ+k*u) 1 - linear (exp a) θ 1 -
      k*(binaryDensity a:ℂ)*jump u‖ ≤
      (4*exp a+4*|θ|+6*(k-1:ℝ))*binaryDensity a := by
  let E (v : ℝ) := value (exp a) v 1 - (binaryDensity a:ℂ)*chord v
  have he (v) : value (exp a) v 0 = value (exp a) θ 0 := by simp [value,arg]
  have hf : linear (exp a) (θ+k*u) 1 - linear (exp a) θ 1 - k*(binaryDensity a:ℂ)*jump u =
      (E (θ+k*u)-E θ) + (binaryDensity a:ℂ)*
        (chord (θ+k*u)-chord θ-k*(chord u-1)) := by
    unfold linear E jump
    rw [he (θ+k*u),density_real,density_real]
    push_cast;ring
  rw [hf]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,Complex.norm_real,norm_eq_abs,abs_of_nonneg (Color.density_nonneg ha)]
  refine (add_le_add ((norm_sub_le _ _).trans (add_le_add
    (value_approx ha (θ+k*u)) (value_approx ha θ))) (mul_le_mul_of_nonneg_left
    (chord_shift θ u k hk) (Color.density_nonneg ha))).trans_eq ?_
  ring

end AtomLog
end
end Foulkes.FixedScale.LargeBox
