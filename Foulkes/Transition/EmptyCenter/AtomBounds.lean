import Foulkes.Transition.EmptyCenter.Basic

namespace Foulkes.FixedScale.Transition.EmptyCenter

open Finset Real Spatial LargeBox Walls
open scoped Classical
noncomputable section

private theorem potential_hasDerivAt {z : ℂ} (hz : ‖Complex.exp z‖ < 1) :
    HasDerivAt potential (density z) z := by
  have hs : 1-Complex.exp z ∈ Complex.slitPlane := by
    apply Or.inl
    exact sub_pos.mpr ((Complex.re_le_norm _).trans_lt hz)
  have h := (((Complex.hasDerivAt_exp z).const_sub 1).clog hs).neg
  convert h using 1
  · rfl
  · simp only [density,neg_mul,neg_neg,div_eq_mul_inv]

private theorem density_hasDerivAt {z : ℂ} (hz : ‖Complex.exp z‖ < 1) :
    HasDerivAt density (Complex.exp z/(1-Complex.exp z)^2) z := by
  have hn : 1-Complex.exp z ≠ 0 := by
    intro he
    have h := congrArg norm (sub_eq_zero.mp he)
    rw [norm_one] at h
    exact hz.ne h.symm
  have h := Complex.hasDerivAt_exp z
  convert h.div (h.const_sub 1) hn using 1
  · rfl
  · congr 1
    ring

private theorem norm_curvature_le {z : ℂ} {R : ℝ} (hz : ‖Complex.exp z‖ ≤ R) (hR : R < 1) :
    ‖Complex.exp z/(1-Complex.exp z)^2‖ ≤ R/(1-R)^2 := by
  have h := norm_sub_norm_le (1:ℂ) (Complex.exp z)
  rw [norm_one] at h
  have hden := (sub_le_sub_left hz 1).trans h
  rw [norm_div,norm_pow]
  exact div_le_div₀ ((norm_nonneg _).trans hz) hz (pow_pos (sub_pos.mpr hR) _)
    (pow_le_pow_left₀ (sub_pos.mpr hR).le hden _)

/-- The centered log is controlled by the radial curvature along the actual
phase segment, including when the axis numerator occupation is complex. -/
theorem norm_centered_le {z h : ℂ} {R : ℝ} (hR : R < 1)
    (hs : ∀ t ∈ Set.Icc (0:ℝ) 1, ‖Complex.exp (z+h*(t:ℂ))‖ ≤ R) :
    ‖centered z h‖ ≤ (R/(1-R)^2)*‖h‖^2 := by
  let l : ℝ → ℂ := fun t => z+h*(t:ℂ)
  let C := R/(1-R)^2
  have hC : 0 ≤ C := div_nonneg ((norm_nonneg _).trans (hs 0 ⟨le_rfl,zero_le_one⟩)) (sq_nonneg _)
  have hl (t : ℝ) : HasDerivAt l h t := by
    simpa only [l,mul_one] using ((AtomLog.ofReal_deriv t).const_mul h).const_add z
  have hd (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
      HasDerivAt (fun t => density (l t)) ((Complex.exp (l t)/(1-Complex.exp (l t))^2)*h) t :=
    (density_hasDerivAt (z:=l t) ((hs t ht).trans_lt hR)).comp t (hl t)
  have hD (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : ‖density (l t)-density z‖ ≤ C*‖h‖ := by
    have h := norm_image_sub_le_of_norm_deriv_le_segment' (a:=(0:ℝ)) (b:=1)
      (fun t ht => (hd t ht).hasDerivWithinAt)
      (fun t ht => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (norm_curvature_le (hs t (Set.Ico_subset_Icc_self ht)) hR)
          (norm_nonneg _)) t ht
    simp only [l,Complex.ofReal_zero,mul_zero,add_zero,sub_zero] at h
    exact h.trans (mul_le_of_le_one_right (mul_nonneg hC (norm_nonneg _)) ht.2)
  let f : ℝ → ℂ := fun t => potential (l t)-density z*h*(t:ℂ)
  have hf (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
      HasDerivAt f ((density (l t)-density z)*h) t := by
    convert ((potential_hasDerivAt ((hs t ht).trans_lt hR)).comp t (hl t)).sub
      ((AtomLog.ofReal_deriv t).const_mul (density z*h)) using 1
    · rfl
    · simp only [mul_one,sub_mul,l]
  have hb := norm_image_sub_le_of_norm_deriv_le_segment' (a:=(0:ℝ)) (b:=1) (C:=C*‖h‖^2)
    (fun t ht => (hf t ht).hasDerivWithinAt)
    (fun t ht => by
      rw [norm_mul, pow_two, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hD t (Set.Ico_subset_Icc_self ht)) (norm_nonneg _))
    1 ⟨zero_le_one,le_rfl⟩
  simp only [f,l,Complex.ofReal_zero,Complex.ofReal_one,mul_one,mul_zero,add_zero,sub_zero] at hb
  rw [show centered z h = potential (z+h)-density z*h-potential z by unfold centered; ring]
  simpa only [C,one_mul,mul_one,sub_zero] using hb

theorem norm_centered_realPhase_le {z : ℂ} {a : ℝ} (ha : a < 0) (hz : z.re ≤ a) (θ : ℝ) :
    ‖centered z (Complex.I*(θ:ℂ))‖ ≤ binaryCurvature a * θ^2 := by
  have h := norm_centered_le (z:=z) (h:=Complex.I*(θ:ℂ)) (exp_lt_one_iff.mpr ha) (by
    intro t ht
    rw [Complex.norm_exp]
    apply exp_le_exp.mpr
    simpa only [Complex.add_re,Complex.mul_re,Complex.I_re,Complex.I_im,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,mul_zero,sub_zero,add_zero] using hz)
  simpa only [binaryCurvature,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,
    sq_abs] using h

def occupation {k d : ℕ} (α : Atom k d) (p : Fin k → ℂ) :=
  ∑ i, (part α i:ℂ)*p i

def phaseValue {k d : ℕ} (α : Atom k d) (φ : Fin k → ℝ) := logAt α 0 φ

theorem occupation_base {k d : ℕ} (α : Atom k d) (v : Fin k → ℝ) :
    occupation α (base v) = (logAt α 0 v:ℂ) := by
  simp only [occupation,base,logAt,zero_add, Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast]

theorem occupation_eq_increment {k d : ℕ} (α : Atom k d) (v : Fin k → ℝ) (p : Fin k → ℂ) :
    occupation α p = (logAt α 0 v:ℂ)+increment v p α := by
  rw [← occupation_base]
  simp only [occupation,base,increment,mul_sub,sum_sub_distrib]
  ring

/-- The count tilt is charged only to atoms with a tail letter. -/
theorem atom_shift_le {k d : ℕ} (α : Atom k d) (v : Fin k → ℝ) (p : Fin k → ℂ)
    (hv : ∀ i, v i < 0) (hα : 1 ≤ ∑ i, part α i)
    {e : ℝ} (he : 0 ≤ e) (he' : e ≤ 1/4) {ξ : ℂ}
    (hp : ‖ξ+increment v p α‖ ≤ e*distance v α) (φ : Fin k → ℝ) :
    ‖centered (ξ+occupation α p) (Complex.I*(phaseValue α φ:ℂ)) -
      centered (occupation α (base v)) (Complex.I*(phaseValue α φ:ℂ))‖ ≤
        8*e*binaryCurvature (logAt α 0 v+distance v α/2)*(phaseValue α φ)^2 := by
  have hd := distance_nonneg hv α
  have hn := distance_le (u:=0) le_rfl v α
  have hv' := logAt_neg (u:=0) le_rfl hv hα
  have heq : ξ+occupation α p = (logAt α 0 v:ℂ)+(ξ+increment v p α) := by
    rw [occupation_eq_increment α v p]
    ring
  simp only [heq,occupation_base,centered_eq_linear,← Complex.ofReal_exp]
  exact log_shift hv' hd hn he he' hp (phaseValue α φ)

end
end Foulkes.FixedScale.Transition.EmptyCenter
