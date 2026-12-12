import Foulkes.FixedScale.BinaryHeadGaussian
import Foulkes.FixedScale.BinaryReferenceSlope

namespace Foulkes.FixedScale

/-- The matched actual difference has the same Gaussian envelope as
its target head, with the full capped first-order multiplier retained
in the norm of the approximation error. -/
theorem binaryCommonHeadValue_matched_gaussian_error :
    ∃ η C D : ℝ, 0 < η ∧ 0 < C ∧ 0 < D ∧
      ∀ {K a b i j : ℕ}, 0 < K → 2*K ≤ a → a ≤ b →
      ∀ {m : Fin K → ℕ}, m ∈ binarySmallCountSet K i j →
      ∀ {rows : BinarySmallShapes K} (hrows : rows ∈ binarySmallShapeSet m),
      9*K ≤ 10*(∑ v, m v) → ∀ {β θ R : ℝ}, 0 ≤ β → 0 < R →
      ((a+b+K : ℕ) : ℝ)*|θ| ≤ η → (((a+b+K : ℕ) : ℝ) ≤ R ∨ 1 ≤ R*β) →
      D*(β*K+((b : ℝ)+K)*|θ|) ≤ 1 →
      let ε := 6*((K : ℝ)/a)+8*D*(β*K+((b : ℝ)+K)*|θ|)
      let e := C*(b : ℝ)*R^3*|θ|^3
      ε ≤ 1/2 →
      let L := binaryCommonHeadLog a b m rows
      let μ := (deriv L (β : ℂ)).re
      let V := (iteratedDeriv 2 L (β : ℂ)).re
      let A := 1-Real.exp (-(binaryReferenceSlope β a b*binaryCommonDisplacement hrows))
      let G := Complex.exp (((θ*μ : ℝ) : ℂ)*Complex.I-((θ^2*V/2 : ℝ) : ℂ))
      let Q := binaryCommonHeadValue a b m rows β
      let F := binaryCommonHeadValue b a m rows β
      ‖(Q θ-F θ)-Q 0*G*(A : ℂ)‖ ≤
        ‖Q 0‖*Real.exp (-(θ^2*V/2))*A*(ε*(1+e*Real.exp e)+e*Real.exp e) := by
  obtain ⟨η₀,C,hη₀,hC,hG⟩ := binaryCommonHeadValue_gaussian_error
  obtain ⟨η₁,D,hη₁,hD,hM⟩ := binaryCommonHeadValue_relative_difference
  let η := min η₀ η₁
  refine ⟨η,C,D,lt_min hη₀ hη₁,hC,hD,?_⟩
  intro K a b i j hK ha hab m hm rows hrows hlong β θ R hβ hR hi hor hDsmall ε e hε L μ V A G Q F
  have hAB : (b : ℝ)+K ≤ ((a+b+K : ℕ) : ℝ) := by
    push_cast
    linarith only [show (0 : ℝ) ≤ a by positivity]
  have hi' : ((b : ℝ)+K)*|θ| ≤ η₁ :=
    (mul_le_mul_of_nonneg_right hAB (abs_nonneg θ)).trans (hi.trans (min_le_right _ _))
  have hJ := binaryCommonDisplacement_nonneg hK hm hrows hlong
  have hδ : 0 ≤ binaryReferenceSlope β a b := by
    have ha' : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
    have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
    exact (div_nonneg (sub_nonneg.mpr hab') (by positivity)).trans
      (binaryReferenceSlope_lower hβ ha' hab')
  have hA : 0 ≤ A := sub_nonneg.mpr (Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (mul_nonneg hδ hJ)))
  have hε₀ : 0 ≤ ε := by unfold ε; positivity
  have hQg : ‖Q θ-Q 0*G‖ ≤ ‖Q 0‖*Real.exp (-(θ^2*V/2))*e*Real.exp e :=
    hG ha (by omega) hm hrows hβ hR (hi.trans (min_le_left _ _)) hor
  have hM' : ‖(Q θ-F θ)-Q θ*(A : ℂ)‖ ≤ ε*‖Q θ‖*A :=
    hM hK ha hab hm hrows hlong hβ hi' hDsmall hε
  have hGn : ‖G‖ = Real.exp (-(θ^2*V/2)) := by
    change ‖Complex.exp (((θ*μ : ℝ) : ℂ)*Complex.I-((θ^2*V/2 : ℝ) : ℂ))‖ = _
    rw [Complex.norm_exp,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,Complex.ofReal_re]
    simp
  let Z := ‖Q 0‖*Real.exp (-(θ^2*V/2))
  have hQn : ‖Q θ‖ ≤ Z*(1+e*Real.exp e) := by
    have h := norm_add_le (Q θ-Q 0*G) (Q 0*G)
    rw [sub_add_cancel,norm_mul,hGn] at h
    refine h.trans ((add_le_add hQg (le_refl Z)).trans_eq ?_)
    dsimp [Z]
    ring
  have hEq : (Q θ-F θ)-Q 0*G*(A : ℂ) =
      ((Q θ-F θ)-Q θ*(A : ℂ))+(Q θ-Q 0*G)*(A : ℂ) := by ring
  change ‖(Q θ-F θ)-Q 0*G*(A : ℂ)‖ ≤ _
  rw [hEq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hA]
  calc
    _ ≤ (ε*‖Q θ‖*A)+(Z*e*Real.exp e)*A := add_le_add hM'
      (mul_le_mul_of_nonneg_right hQg hA)
    _ ≤ (ε*(Z*(1+e*Real.exp e))*A)+(Z*e*Real.exp e)*A :=
      add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQn hε₀) hA) le_rfl
    _ = _ := by unfold Z; ring

end Foulkes.FixedScale
