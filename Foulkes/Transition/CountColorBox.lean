import Foulkes.Transition.CountPressure
import Foulkes.Transition.CountMeanPhase
import Foulkes.Transition.Box.Fourier
import Foulkes.Transition.MixedInsertionTail

namespace Foulkes.FixedScale.Transition

open Finset Real
open scoped BigOperators Classical
noncomputable section

local instance : Fact (0 < (2:ℝ)*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩

/-- The two realizations of the finite positive-color alphabet agree,
with the first homogeneous coordinate filling the unused degree. -/
def positiveAlphabetEquivBox (r d : ℕ) : {α // α ∈ Box.positiveAtoms r d} ≃ PositiveAlphabet r d where
  toFun α := ⟨boundedTailEquiv r d α.val,(mem_filter.mp α.property).2⟩
  invFun i := ⟨(boundedTailEquiv r d).symm i.val,mem_filter.mpr ⟨mem_univ _,i.property⟩⟩
  left_inv α := Subtype.ext ((boundedTailEquiv r d).symm_apply_apply α.val)
  right_inv i := Subtype.ext ((boundedTailEquiv r d).apply_symm_apply i.val)

private theorem positiveWeight_real_eq_box {r d : ℕ} (v : Fin (r+3) → ℝ) (hv : v 0 = 0) (ξ : ℝ)
    (α : {α // α ∈ Box.positiveAtoms r d}) :
    exp ξ*positiveWeight (fun k => exp (v k.succ)) (positiveAlphabetEquivBox r d α) = Box.atomRadius ξ v α.val := by
  rw [Box.atomRadius,Box.Rectangle.affine_of_succ _ _ _ hv]
  simp only [exp_add,exp_sum,exp_nat_mul]
  rfl

private theorem positiveWeight_contour_eq_box {r d : ℕ} (v φ : Fin (r+3) → ℝ) (hv : v 0 = 0)
    (hφ : φ 0 = 0) (ξ ψ : ℝ) (α : {α // α ∈ Box.positiveAtoms r d}) :
    ((exp ξ:ℂ)*Complex.exp (Complex.I*ψ))*
      positiveWeight (fun k => (exp (v k.succ):ℂ)*Complex.exp (Complex.I*φ k.succ))
        (positiveAlphabetEquivBox r d α) =
      (Box.atomRadius ξ v α.val:ℂ)*Complex.exp (Complex.I*affineColorLog α.val ψ φ) := by
  rw [positiveWeight_phase,Box.Rectangle.affine_of_succ _ _ _ hφ]
  have hweight := congrArg Complex.ofReal (positiveWeight_real_eq_box v hv ξ α)
  rw [Complex.ofReal_mul] at hweight
  have hφ' : (∑ k : Fin (r+2), (((positiveAlphabetEquivBox r d α).val.2.val k):ℝ)*φ k.succ) =
      ∑ k : Fin (r+2), (α.val.val k.succ:ℝ)*φ k.succ := rfl
  rw [hφ']
  rw [mul_mul_mul_comm,hweight,← Complex.exp_add,Complex.ofReal_add,mul_add]

/-- The actual count partition function on a polar contour is the
finite Euler product controlled by the positive-color Fourier box. -/
theorem exp_complexPositiveCountPressure_eq_positiveEuler {r d : ℕ} (v φ : Fin (r+3) → ℝ)
    (hv : v 0 = 0) (hφ : φ 0 = 0) (ξ ψ : ℝ)
    (h : ∀ α ∈ Box.positiveAtoms r d, Box.atomRadius ξ v α < 1) :
    Complex.exp (complexPositiveCountPressure d
      (fun k => (exp (v k.succ):ℂ)*Complex.exp (Complex.I*φ k.succ))
      ((exp ξ:ℂ)*Complex.exp (Complex.I*ψ))) =
      Box.complexEuler (Box.positiveAtoms r d) ξ v ψ φ := by
  rw [complexPositiveCountPressure,Complex.exp_sum]
  symm
  unfold Box.complexEuler
  rw [← prod_attach]
  apply Fintype.prod_equiv (positiveAlphabetEquivBox r d)
  intro α
  rw [positiveWeight_contour_eq_box v φ hv hφ,Complex.exp_neg,Complex.exp_log]
  intro he
  have he' := congrArg norm (sub_eq_zero.mp he)
  have ha : 0 ≤ Box.atomRadius ξ v α.val := (exp_pos _).le
  rw [norm_one,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha] at he'
  have hphase : ‖Complex.exp (Complex.I*affineColorLog α.val ψ φ)‖ = 1 := by
    rw [Complex.norm_exp]
    simp
  rw [hphase,mul_one] at he'
  exact (h α.val α.property).ne he'.symm

/-- The real count normalizer agrees with the real Euler product in
the same Fourier estimate. -/
theorem exp_positiveCountPressure_eq_positiveEuler {r d : ℕ} (v : Fin (r+3) → ℝ) (hv : v 0 = 0) (ξ : ℝ)
    (h : ∀ α ∈ Box.positiveAtoms r d, Box.atomRadius ξ v α < 1) :
    exp (positiveCountPressure d (fun k => exp (v k.succ)) ξ) =
      Box.realEuler (Box.positiveAtoms r d) ξ v := by
  rw [positiveCountPressure,exp_sum]
  symm
  unfold Box.realEuler
  rw [← prod_attach]
  apply Fintype.prod_equiv (positiveAlphabetEquivBox r d)
  intro α
  rw [positiveWeight_real_eq_box v hv ξ,exp_neg,exp_log (sub_pos.mpr (h α.val α.property))]

/-- Any common positive-color Fourier damping estimate for the two
endpoint degrees holds for their geometric interpolation. -/
theorem norm_exp_mixedColorPressure_le_of_colorboxes {r : ℕ} (x : Configuration r)
    (v φ : Fin (r+3) → ℝ) (hv : v 0 = 0) (hφ : φ 0 = 0) (ξ ψ t D : ℝ)
    (ht : 0 ≤ t) (ht' : t ≤ 1)
    (h₀ : ∀ α ∈ Box.positiveAtoms r x.a, Box.atomRadius ξ v α < 1)
    (h₁ : ∀ α ∈ Box.positiveAtoms r x.b, Box.atomRadius ξ v α < 1)
    (hA : ‖Box.complexEuler (Box.positiveAtoms r x.a) ξ v ψ φ‖ /
      Box.realEuler (Box.positiveAtoms r x.a) ξ v ≤ exp (-D))
    (hB : ‖Box.complexEuler (Box.positiveAtoms r x.b) ξ v ψ φ‖ /
      Box.realEuler (Box.positiveAtoms r x.b) ξ v ≤ exp (-D)) :
    let y := fun k : Fin (r+2) => (exp (v k.succ):ℂ)*Complex.exp (Complex.I*φ k.succ)
    let z := (exp ξ:ℂ)*Complex.exp (Complex.I*ψ)
    ‖Complex.exp (complexMixedColorPressure x t y z)‖ ≤
      exp (mixedColorPressure x t (fun k => exp (v k.succ)) ξ-D) := by
  dsimp only
  rw [← exp_complexPositiveCountPressure_eq_positiveEuler v φ hv hφ ξ ψ h₀,
    ← exp_positiveCountPressure_eq_positiveEuler v hv ξ h₀,Complex.norm_exp,← exp_sub] at hA
  rw [← exp_complexPositiveCountPressure_eq_positiveEuler v φ hv hφ ξ ψ h₁,
    ← exp_positiveCountPressure_eq_positiveEuler v hv ξ h₁,Complex.norm_exp,← exp_sub] at hB
  have h := add_le_add (mul_le_mul_of_nonneg_left (exp_le_exp.mp hA) (sub_nonneg.mpr ht'))
    (mul_le_mul_of_nonneg_left (exp_le_exp.mp hB) ht)
  rw [Complex.norm_exp]
  apply exp_le_exp.mpr
  simp only [complexMixedColorPressure,mixedColorPressure,Complex.add_re,← Complex.ofReal_one,
    ← Complex.ofReal_sub,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  linarith only [h]

/-- Damping uniform on principal count phases applies directly on the
count Haar circle used in the exact coefficient formula. -/
theorem norm_exp_mixedColorPressure_countAngle_le {r : ℕ} (x : Configuration r)
    (v φ : Fin (r+3) → ℝ) (hv : v 0 = 0) (hφ : φ 0 = 0) (ξ t D : ℝ)
    (ht : 0 ≤ t) (ht' : t ≤ 1)
    (h₀ : ∀ α ∈ Box.positiveAtoms r x.a, Box.atomRadius ξ v α < 1)
    (h₁ : ∀ α ∈ Box.positiveAtoms r x.b, Box.atomRadius ξ v α < 1)
    (hA : ∀ ψ : ℝ, |ψ| ≤ π → ‖Box.complexEuler (Box.positiveAtoms r x.a) ξ v ψ φ‖ /
      Box.realEuler (Box.positiveAtoms r x.a) ξ v ≤ exp (-D))
    (hB : ∀ ψ : ℝ, |ψ| ≤ π → ‖Box.complexEuler (Box.positiveAtoms r x.b) ξ v ψ φ‖ /
      Box.realEuler (Box.positiveAtoms r x.b) ξ v ≤ exp (-D)) (α : Angle) :
    let y := fun k : Fin (r+2) => (exp (v k.succ):ℂ)*Complex.exp (Complex.I*φ k.succ)
    let z := (exp ξ:ℂ)*fourier 1 α
    ‖Complex.exp (complexMixedColorPressure x t y z)‖ ≤
      exp (mixedColorPressure x t (fun k => exp (v k.succ)) ξ-D) := by
  let ψ := AddCircle.equivIco (2*Real.pi) (-Real.pi) α
  have hψ : |ψ.val| ≤ π := abs_le.mpr ⟨ψ.property.1,by linarith only [ψ.property.2]⟩
  have he : ((ψ.val:ℝ):Angle) = α := (AddCircle.equivIco (2*Real.pi) (-Real.pi)).symm_apply_apply α
  have hphase : (fourier 1 α:ℂ) = Complex.exp (Complex.I*ψ.val) := by
    rw [← he,fourier_coe_apply]
    congr 1
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  dsimp only
  rw [hphase]
  exact norm_exp_mixedColorPressure_le_of_colorboxes x v φ hv hφ ξ ψ.val t D ht ht' h₀ h₁
    (hA ψ.val hψ) (hB ψ.val hψ)

/-- The Fourier box damps the actual derivative on the exterior
spatial arc, preserving a simultaneous count tilt. -/
theorem norm_sum_mixedTermInsertions_colorbox_le {r : ℕ} (x : Configuration r)
    (v φ : Fin (r+3) → ℝ) (hv : v 0 = 0) (hφ : φ 0 = 0) (hv₀ : v (Fin.succ 0) < 0)
    {t s τ m M D : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hsa : s < (x.a:ℝ)+1) (hsb : s < (x.b:ℝ)+1)
    (S : Finset ℕ) (hS : ∀ j ∈ S, j ≤ x.a ∧ j ≤ x.b ∧ τ*m ≤ τ*j) (hM : 0 ≤ M)
    (h : let ξ := interpolatedCountTilt x.a x.b (v (Fin.succ 0)) t s+τ
         (∀ α ∈ Box.positiveAtoms r x.a, Box.atomRadius ξ v α < 1) ∧
         (∀ α ∈ Box.positiveAtoms r x.b, Box.atomRadius ξ v α < 1) ∧
         (∀ ψ : ℝ, |ψ| ≤ π → ‖Box.complexEuler (Box.positiveAtoms r x.a) ξ v ψ φ‖ /
           Box.realEuler (Box.positiveAtoms r x.a) ξ v ≤ exp (-D)) ∧
         ∀ ψ : ℝ, |ψ| ≤ π → ‖Box.complexEuler (Box.positiveAtoms r x.b) ξ v ψ φ‖ /
           Box.realEuler (Box.positiveAtoms r x.b) ξ v ≤ exp (-D))
    (hInsert : let ξ := interpolatedCountTilt x.a x.b (v (Fin.succ 0)) t s+τ
      let y := fun k : Fin (r+2) => (exp (v k.succ):ℂ)*Complex.exp (Complex.I*φ k.succ)
      let p := (v (Fin.succ 0):ℂ)+Complex.I*φ (Fin.succ 0)
      ∀ j ∈ S, ∀ α : Angle, ‖complexCountInsertion x.a x.b p y ((exp ξ:ℂ)*fourier 1 α) j 0‖ ≤ M) :
    let ξ := interpolatedCountTilt x.a x.b (v (Fin.succ 0)) t s
    let y := fun k : Fin (r+2) => (exp (v k.succ):ℂ)*Complex.exp (Complex.I*φ k.succ)
    ‖∑ j ∈ S, (CountCurve.axisMixInsertionValue x j t (y 0) * MvPolynomial.eval₂Hom Complex.ofRealHom y
        (CountCurve.mixedColorCoeff x j t) + CountCurve.axisMixValue x j t (y 0) *
          MvPolynomial.eval₂Hom Complex.ofRealHom y (CountCurve.mixedColorDerivative x j t))‖ ≤
      S.card*M*exp (mixedAxisPressure x (v (Fin.succ 0)) t s-s*ξ +
        mixedColorPressure x t (fun k => exp (v k.succ)) (ξ+τ)-D-τ*m) := by
  dsimp only
  let y (k : Fin (r+2)) := (exp (v k.succ):ℂ)*Complex.exp (Complex.I*φ k.succ)
  let p := (v (Fin.succ 0):ℂ)+Complex.I*φ (Fin.succ 0)
  let ξ := interpolatedCountTilt x.a x.b (v (Fin.succ 0)) t s+τ
  have hnorm (i : Fin (r+2)) : ‖y i‖ = exp (v i.succ) := by
    unfold y
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _),Complex.norm_exp]
    simp
  have hp : y 0 = Complex.exp p := by simp only [y,p,Fin.succ_zero_eq_one,Complex.exp_add,Complex.ofReal_exp]
  have hP {d : ℕ} (hd : ∀ α ∈ Box.positiveAtoms r d, Box.atomRadius ξ v α < 1)
      (i : PositiveAlphabet r d) : exp ξ*positiveWeight (fun k => ‖y k‖) i < 1 := by
    obtain ⟨α,rfl⟩ := (positiveAlphabetEquivBox r d).surjective i
    simpa only [hnorm,positiveWeight_real_eq_box v hv ξ] using hd α.val α.property
  have hD (α : Angle) := norm_exp_mixedColorPressure_countAngle_le x v φ hv hφ ξ t D ht ht'
    h.1 h.2.1 h.2.2.1 h.2.2.2 α
  refine (norm_sum_le _ _).trans ?_
  simpa only [hnorm] using sum_norm_mixedTermInsertions_tilt_damping_le x p y hv₀ (hnorm 0) hp
    ht ht' hsa hsb S hS hM (hP h.1) (hP h.2.1) hInsert
    (fun α => by simpa only [complexMixedColorPressure,hnorm] using hD α)

end
end Foulkes.FixedScale.Transition
