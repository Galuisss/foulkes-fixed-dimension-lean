import Foulkes.FixedScale.BinaryPairedLocalUpper
import Foulkes.FixedScale.BinaryPrincipalLocal
import Foulkes.FixedScale.BinaryGaussianMoments
import Foulkes.FixedScale.BinaryReferenceSlope

open Set MeasureTheory
open scoped BigOperators

namespace Foulkes.FixedScale

/-- A Gaussian upper bound on the actual head difference retains its
multiplier after insertion of the positive-tilt Weyl amplitude. -/
theorem binaryPairedRealIntegrand_inner_upper_positive (R : ℝ) (hR : 0 ≤ R) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ {K a b : ℕ} {m : Fin K → ℕ} {rows : BinarySmallShapes K}
      {β H V u N : ℝ}, 0 ≤ β → 0 ≤ H → 0 < V → 0 ≤ N → β+H < r →
      1/Real.sqrt V ≤ R*β →
      (∀ θ ∈ Icc (-H) H, ‖binaryCommonHeadValue a b m rows β θ-binaryCommonHeadValue b a m rows β θ‖ ≤
        N*Real.exp (-(V*θ^2/2))) →
      |∫ θ in -H..H, binaryPairedRealIntegrand a b m rows u β θ| ≤
        C*N*Real.exp (-(u*β))*β/Real.sqrt V := by
  obtain ⟨r,hr,hA⟩ := binaryWeylAmplitude_relative 1 (by norm_num)
  obtain ⟨C,hC,hI⟩ := binaryPositiveSaddleIntegral_upper R hR
  refine ⟨r,2*C,hr,by positivity,?_⟩
  intro K a b m rows β H V u N hβ hH hV hN hrange hscale hD
  let f := binaryPairedRealIntegrand a b m rows u β
  have hf : IntervalIntegrable f volume (-H) H :=
    (continuous_binaryPairedRealIntegrand a b m rows u β).intervalIntegrable _ _
  have hPoint (θ : ℝ) (hθ : θ ∈ Icc (-H) H) : |f θ| ≤
      (2*N*Real.exp (-(u*β)))*(β+|θ|)*Real.exp (-(V*θ^2/2)) := by
    let z := binaryVerticalPoint β θ
    let W := 2*Complex.sinh (z/2)
    let P := Complex.exp (-(u : ℂ)*z)
    let Δ := binaryCommonHeadValue a b m rows β θ-binaryCommonHeadValue b a m rows β θ
    have hzn : ‖z‖ ≤ β+|θ| := by
      unfold z binaryVerticalPoint
      refine (norm_add_le _ _).trans_eq ?_
      rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real,
        Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hβ]
    have hzr : ‖z‖ < r := hzn.trans_lt
      ((add_le_add_right (abs_le.mpr hθ) β).trans_lt hrange)
    have hW := norm_add_le (W-z) z
    rw [sub_add_cancel] at hW
    have hbound : ‖W‖ ≤ 2*(β+|θ|) := by
      refine hW.trans ?_
      exact (add_le_add (hA z hzr) le_rfl).trans ((by rw [one_mul,two_mul]; exact add_le_add hzn hzn))
    have hz : z.re = β := by simp [z,binaryVerticalPoint,Complex.mul_re]
    have hP : ‖P‖ = Real.exp (-(u*β)) := by
      unfold P
      rw [Complex.norm_exp,Complex.mul_re,Complex.neg_re,Complex.neg_im,Complex.ofReal_re,
        Complex.ofReal_im,hz,neg_zero,zero_mul,sub_zero,neg_mul]
    change |(W*Δ*P).re| ≤ _
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul,norm_mul,hP]
    exact ((mul_le_mul_of_nonneg_right (mul_le_mul hbound (hD θ hθ) (norm_nonneg _) (by positivity))
      (Real.exp_pos _).le)).trans_eq (by ring)
  exact (hI hV hβ hH (by positivity) hscale hf hPoint).trans_eq (by ring)

/-- At zero tilt the true sine-sine amplitude converts the local
paired Gaussian majorant to the scale |u| V⁻³ᐟ². -/
theorem binaryPairedRealIntegrand_inner_upper_zero :
    ∃ C : ℝ, 0 < C ∧ ∀ {K a b i j : ℕ}, 2*K ≤ a → a ≤ b →
      ∀ {m : Fin K → ℕ}, m ∈ binarySmallCountSet K i j →
      ∀ {rows : BinarySmallShapes K}, rows ∈ binarySmallShapeSet m →
      ∀ {H V u N : ℝ}, 0 ≤ H → 0 < V → 0 ≤ N → ((a+b+K : ℕ) : ℝ)*H < 2 →
      (∀ θ ∈ Icc (-H) H, ‖binaryCommonHeadValue a b m rows 0 θ-binaryCommonHeadValue b a m rows 0 θ‖ ≤
        N*Real.exp (-(V*θ^2/2))) →
      |∫ θ in -H..H, binaryPairedRealIntegrand a b m rows u 0 θ| ≤
        C*N*|u|/(Real.sqrt V)^3 := by
  obtain ⟨C,hC,hI⟩ := binaryZeroSaddleIntegral_upper
  refine ⟨C,hC,?_⟩
  intro K a b i j ha hab m hm rows hrows H V u N hH hV hN hsmall hD
  let f := binaryPairedRealIntegrand a b m rows u 0
  have hf : IntervalIntegrable f volume (-H) H :=
    (continuous_binaryPairedRealIntegrand a b m rows u 0).intervalIntegrable _ _
  have hPoint (θ : ℝ) (hθ : θ ∈ Icc (-H) H) : |f θ| ≤ N*|u| *θ^2*Real.exp (-(V*θ^2/2)) := by
    have hi : ((a+b+K : ℕ) : ℝ)*|θ| < 2 :=
      (mul_le_mul_of_nonneg_left (abs_le.mpr hθ) (by positivity)).trans_lt hsmall
    let Δ := binaryCommonHeadValue a b m rows 0 θ-binaryCommonHeadValue b a m rows 0 θ
    have hReal : Δ.im = 0 := by
      unfold Δ binaryCommonHeadValue
      rw [Complex.sub_im,binaryCommonGroupedHeadFactor_zero_tilt_im_eq_zero ha hm hrows hi,
        binaryCommonGroupedHeadFactor_zero_tilt_im_eq_zero (ha.trans hab) hm hrows
          (by rw [add_comm b a]; exact hi),sub_zero]
    change |(2*Complex.sinh (binaryVerticalPoint 0 θ/2)*Δ*
      Complex.exp (-(u : ℂ)*binaryVerticalPoint 0 θ)).re| ≤ _
    rw [binaryZeroTilt_sine_amplitude hReal,abs_mul (2*Real.sin (θ/2)*Real.sin (u*θ)) Δ.re]
    exact (mul_le_mul (binaryZeroTilt_sine_amplitude_bound u θ)
      ((Complex.abs_re_le_norm Δ).trans (hD θ hθ)) (abs_nonneg _) (by positivity)).trans_eq (by ring)
  exact hI hV hH hN (abs_nonneg u) hf hPoint

/-- The actual paired inner integral has the upper scale from the
binary local analysis, with the correct long or short weight. -/
theorem binaryPairedRealIntegrand_inner_upper (S : ℝ) (hS : 0 ≤ S) :
    ∃ η C D r A : ℝ, 0 < η ∧ 0 < C ∧ 0 < D ∧ 0 < r ∧ 0 < A ∧
      ∀ {K a b i j : ℕ}, 0 < K → 2*K ≤ a → a ≤ b →
      ∀ {m : Fin K → ℕ}, m ∈ binarySmallCountSet K i j →
      ∀ {rows : BinarySmallShapes K} (hrows : rows ∈ binarySmallShapeSet m),
      ∀ {β H R V u : ℝ}, 0 ≤ β → 0 ≤ H → 0 < R → 0 < V → β+H < r →
      ((a+b+K : ℕ) : ℝ)*H ≤ η → (((a+b+K : ℕ) : ℝ) ≤ R ∨ 1 ≤ R*β) →
      C*(b : ℝ)*R^3*H^3 ≤ 1 →
      D*(β*K+((b : ℝ)+K)*H) ≤ 1 →
      6*((K : ℝ)/a)+8*D*(β*K+((b : ℝ)+K)*H) ≤ 1/2 →
      V ≤ (iteratedDeriv 2 (binaryCommonHeadLog a b m rows) (β : ℂ)).re →
      V ≤ (iteratedDeriv 2 (binaryCommonHeadLog b a m rows) (β : ℂ)).re →
      (β = 0 ∨ 1/Real.sqrt V ≤ S*β) →
      let Q := binaryCommonHeadValue a b m rows β
      let F := binaryCommonHeadValue b a m rows β
      let W := binaryLocalDisplacementWeight a b β hrows
      |∫ θ in -H..H, binaryPairedRealIntegrand a b m rows u β θ| ≤
        A*W*max ‖Q 0‖ ‖F 0‖*(if β = 0 then |u|/(Real.sqrt V)^3
          else Real.exp (-(u*β))*β/Real.sqrt V) := by
  obtain ⟨η₀,C,D,hη,hC,hD,h⟩ := binaryCommonHeadValue_local_difference_upper
  obtain ⟨r,A₁,hr,hA₁,hPos⟩ := binaryPairedRealIntegrand_inner_upper_positive S hS
  obtain ⟨A₀,hA₀,hZero⟩ := binaryPairedRealIntegrand_inner_upper_zero
  let η := min η₀ 1
  let E := 3*(Real.exp 1+2)*(1+Real.exp 1)
  let A := max A₀ A₁*E
  refine ⟨η,C,D,r,A,lt_min hη (by norm_num),hC,hD,hr,by unfold A E; positivity,?_⟩
  intro K a b i j hK ha hab m hm rows hrows β H R V u hβ hH hR hV hrange hi hor hge hsmall hε
    hVQ hVF hreg Q F W
  let N := E*W*max ‖Q 0‖ ‖F 0‖
  have hδ : 0 ≤ binaryReferenceSlope β a b := by
    have ha' : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
    have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
    exact (div_nonneg (sub_nonneg.mpr hab') (by positivity)).trans (binaryReferenceSlope_lower hβ ha' hab')
  have hW : 0 ≤ W := by
    unfold W binaryLocalDisplacementWeight
    split_ifs with hlong
    · exact le_min (by norm_num) (mul_nonneg hδ (binaryCommonDisplacement_nonneg hK hm hrows hlong))
    · exact le_min (by norm_num) (by positivity)
  have hN : 0 ≤ N := by unfold N E; positivity
  have hHead (θ : ℝ) (hθ : θ ∈ Icc (-H) H) : ‖Q θ-F θ‖ ≤ N*Real.exp (-(V*θ^2/2)) := by
    have hθ' := abs_le.mpr hθ
    have hi' : ((a+b+K : ℕ) : ℝ)*|θ| ≤ η₀ :=
      (mul_le_mul_of_nonneg_left hθ' (by positivity)).trans (hi.trans (min_le_left _ _))
    have hg' : C*(b : ℝ)*R^3*|θ|^3 ≤ 1 := by
      refine le_trans ?_ hge
      gcongr
    have hsmall' : D*(β*K+((b : ℝ)+K)*|θ|) ≤ 1 := by
      refine le_trans ?_ hsmall
      gcongr
    have hε' : 6*((K : ℝ)/a)+8*D*(β*K+((b : ℝ)+K)*|θ|) ≤ 1/2 := by
      refine le_trans ?_ hε
      gcongr
    simpa only [N,E,W,mul_comm V (θ^2)] using
      h hK ha hab hm hrows hβ hR hi' hor hg' hsmall' hε' hVQ hVF
  by_cases hβ₀ : β = 0
  · subst β
    have hsmall' : ((a+b+K : ℕ) : ℝ)*H < 2 := (hi.trans (min_le_right _ _)).trans_lt (by norm_num : (1 : ℝ) < 2)
    simp only [ite_true]
    refine (hZero ha hab hm hrows hH hV hN hsmall' hHead).trans ?_
    calc
      _ ≤ max A₀ A₁*N*|u|/(Real.sqrt V)^3 := by gcongr; exact le_max_left _ _
      _ = _ := by unfold A N; ring
  · rw [ite_eq_right hβ₀]
    refine (hPos hβ hH hV hN hrange (hreg.resolve_left hβ₀) hHead).trans ?_
    calc
      _ ≤ max A₀ A₁*N*Real.exp (-(u*β))*β/Real.sqrt V := by gcongr; exact le_max_right _ _
      _ = _ := by unfold A N; ring

end Foulkes.FixedScale
