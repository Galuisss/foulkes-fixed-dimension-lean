import Foulkes.FixedScale.BinaryPrincipalAmplitude
import Foulkes.FixedScale.BinaryLocalGaussianIntegral
import Foulkes.FixedScale.BinaryHeadVariance
import Foulkes.FixedScale.BinaryZeroGaussianIntegral

open Set MeasureTheory

namespace Foulkes.FixedScale

noncomputable def binaryPairedRealIntegrand {K : ℕ} (a b : ℕ) (m : Fin K → ℕ)
    (rows : BinarySmallShapes K) (u β θ : ℝ) : ℝ :=
  (2*Complex.sinh (binaryVerticalPoint β θ/2)*
    (binaryCommonHeadValue a b m rows β θ-binaryCommonHeadValue b a m rows β θ)*
    Complex.exp (-(u : ℂ)*binaryVerticalPoint β θ)).re

theorem continuous_binaryPairedRealIntegrand {K : ℕ} (a b : ℕ) (m : Fin K → ℕ)
    (rows : BinarySmallShapes K) (u β : ℝ) : Continuous (binaryPairedRealIntegrand a b m rows u β) := by
  have ht := continuous_binaryGroupedContourIntegrand (binaryExtendCounts a b m)
    (binaryExtendShapes a rows) u β
  have hs := continuous_binaryGroupedContourIntegrand (binaryExtendCounts b a m)
    (binaryExtendShapes b rows) u β
  convert Complex.continuous_re.comp (ht.sub hs) using 1
  funext θ
  unfold binaryPairedRealIntegrand binaryGroupedContourIntegrand binaryCommonHeadValue
  simp only [Function.comp_def,Pi.sub_apply]
  congr 1
  ring

theorem binaryCommonHeadValue_at_real_eq_norm {K a b i j : ℕ} (hK : 0 < K) (ha : 2*K ≤ a)
    {m : Fin K → ℕ} (hm : m ∈ binarySmallCountSet K i j) {rows : BinarySmallShapes K}
    (hrows : rows ∈ binarySmallShapeSet m) {β : ℝ} (hβ : 0 ≤ β) :
    binaryCommonHeadValue a b m rows β 0 = (‖binaryCommonHeadValue a b m rows β 0‖ : ℂ) ∧
      0 < ‖binaryCommonHeadValue a b m rows β 0‖ := by
  unfold binaryCommonHeadValue
  rw [binaryCommonGroupedHeadFactor_eq_hookProduct ha hrows hβ]
  have hsa (s : BinaryCommonCells rows) : binaryCommonCellShift s < a := by
    have h := (abs_le.mp (binaryCommonCellShift_abs_le_tail hm hrows s)).2
    have ha' : (K : ℝ) < a := by exact_mod_cast (show K < a by omega)
    exact h.trans_lt ha'
  have hp : 0 < binaryHookProduct β a (b-∑ v, m v) (binaryCommonCellShift (rows := rows))
      (binaryCommonCellHook (rows := rows)) := binaryHookProduct_pos hsa binaryCommonCellHook_pos
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
  exact ⟨rfl,hp⟩

/-- A principal positive-tilt contour has a strict local integral
lower bound at its actual saddle point. -/
theorem binaryPairedRealIntegrand_positive_saddle_lower (S : ℝ) (hS : 0 ≤ S) :
    ∃ η C D ψ r ε₀ : ℝ, 0 < η ∧ 0 < C ∧ 0 < D ∧ 0 < ψ ∧ 0 < r ∧ ψ < ε₀ ∧
      ∀ {K a b i j : ℕ}, 0 < K → 2*K ≤ a → a < b →
      ∀ {m : Fin K → ℕ}, m ∈ binarySmallCountSet K i j →
      ∀ {rows : BinarySmallShapes K} (hrows : rows ∈ binarySmallShapeSet m),
      9*K ≤ 10*(∑ v, m v) → 0 < binaryCommonDisplacement hrows →
      ∀ {β H R : ℝ}, 0 < β → 0 < R → β+H < r →
      ((a+b+K : ℕ) : ℝ)*H ≤ η → (((a+b+K : ℕ) : ℝ) ≤ R ∨ 1 ≤ R*β) →
      D*(β*K+((b : ℝ)+K)*H) ≤ 1 →
      let ε := 6*((K : ℝ)/a)+8*D*(β*K+((b : ℝ)+K)*H)
      let e := C*(b : ℝ)*R^3*H^3
      ε ≤ 1/2 → (ε*(1+e*Real.exp e)+e*Real.exp e)*(1+ψ)+ψ ≤ ε₀ →
      let L := binaryCommonHeadLog a b m rows
      let u := (deriv L (β : ℂ)).re
      let V := (iteratedDeriv 2 L (β : ℂ)).re
      let A := 1-Real.exp (-(binaryReferenceSlope β a b*binaryCommonDisplacement hrows))
      0 < V → 1/Real.sqrt V ≤ H → 1/Real.sqrt V ≤ S*β →
      0 < (∫ θ in -H..H, binaryPairedRealIntegrand a b m rows u β θ) ∧
      ‖binaryCommonHeadValue a b m rows β 0‖*A*Real.exp (-(u*β))*β*Real.exp (-(1/2 : ℝ))/Real.sqrt V ≤
        ∫ θ in -H..H, binaryPairedRealIntegrand a b m rows u β θ := by
  obtain ⟨η,C,D,hη,hC,hD,hG⟩ := binaryCommonHeadValue_matched_gaussian_error
  obtain ⟨ε₀,hε₀,hInt⟩ := binaryPositiveSaddleIntegral_lower S hS
  let ψ := ε₀/2
  have hψ : 0 < ψ := by unfold ψ; positivity
  obtain ⟨r,hr,hW⟩ := binaryWeylAmplitude_relative ψ hψ
  refine ⟨η,C,D,ψ,r,ε₀,hη,hC,hD,hψ,hr,by dsimp [ψ]; linarith only [hε₀],?_⟩
  intro K a b i j hK ha hab m hm rows hrows hlong hJ β H R hβ hR hβH hi hor hDsmall
    ε e hε hBudget L u V A hV hH hSβ
  let N := ‖binaryCommonHeadValue a b m rows β 0‖*A
  let E := ε*(1+e*Real.exp e)+e*Real.exp e
  let f := binaryPairedRealIntegrand a b m rows u β
  have hH₀ : 0 ≤ H := (by positivity : 0 ≤ 1/Real.sqrt V).trans hH
  have hδ : 0 < binaryReferenceSlope β a b := by
    have ha' : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
    have hab' : (a : ℝ) < b := by exact_mod_cast hab
    have hb' : (0 : ℝ) < b := ha'.trans hab'
    exact (div_pos (sub_pos.mpr hab') (by positivity)).trans_le (binaryReferenceSlope_lower hβ.le ha' hab'.le)
  have hA : 0 < A := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos hδ hJ)))
  obtain ⟨hQ,hQpos⟩ := binaryCommonHeadValue_at_real_eq_norm (b := b) hK ha hm hrows hβ.le
  have hE : 0 ≤ E := by unfold E ε e; positivity
  have hAmp (θ : ℝ) (hθ : θ ∈ Icc (-H) H) :
      |f θ-(N*Real.exp (-(u*β)))*β*Real.exp (-(V*θ^2/2))| ≤
        (N*Real.exp (-(u*β)))*(E*(1+ψ)+ψ)*(β+|θ|)*Real.exp (-(V*θ^2/2)) := by
    have hθ' := abs_le.mpr hθ
    have hθN : ((a+b+K : ℕ) : ℝ)*|θ| ≤ η :=
      (mul_le_mul_of_nonneg_left hθ' (by positivity)).trans hi
    have hsmall : D*(β*K+((b : ℝ)+K)*|θ|) ≤ 1 := by
      refine le_trans ?_ hDsmall
      gcongr
    let εθ := 6*((K : ℝ)/a)+8*D*(β*K+((b : ℝ)+K)*|θ|)
    let eθ := C*(b : ℝ)*R^3*|θ|^3
    have hεθ : εθ ≤ ε := by unfold εθ ε; gcongr
    have heθ : eθ ≤ e := by unfold eθ e; gcongr
    have hεθ₀ : 0 ≤ εθ := by unfold εθ; positivity
    have heθ₀ : 0 ≤ eθ := by unfold eθ; positivity
    have hEθ : εθ*(1+eθ*Real.exp eθ)+eθ*Real.exp eθ ≤ E := by
      unfold E
      gcongr
    let G := Complex.exp (((θ*u : ℝ) : ℂ)*Complex.I-((θ^2*V/2 : ℝ) : ℂ))
    let Δ := binaryCommonHeadValue a b m rows β θ-binaryCommonHeadValue b a m rows β θ
    have hΔ₁ := hG hK ha hab.le hm hrows hlong hβ.le hR hθN hor hsmall (hεθ.trans hε)
    dsimp only at hΔ₁
    nth_rw 1 [hQ] at hΔ₁
    have hΔ : ‖Δ-(N : ℂ)*G‖ ≤ N*Real.exp (-(θ^2*V/2))*E := by
      have heq : (N : ℂ)*G = (‖binaryCommonHeadValue a b m rows β 0‖ : ℂ)*G*(A : ℂ) := by
        unfold N
        push_cast
        ring
      rw [heq]
      change ‖(binaryCommonHeadValue a b m rows β θ-binaryCommonHeadValue b a m rows β θ)-_‖ ≤ _
      have hδGauss : ‖Δ-(‖binaryCommonHeadValue a b m rows β 0‖ : ℂ)*G*(A : ℂ)‖ ≤
          N*Real.exp (-(θ^2*V/2))*(εθ*(1+eθ*Real.exp eθ)+eθ*Real.exp eθ) := by
        exact hΔ₁.trans_eq (by unfold N; ring)
      exact hδGauss.trans (mul_le_mul_of_nonneg_left hEθ (by unfold N; positivity))
    have hz : ‖binaryVerticalPoint β θ‖ < r := by
      unfold binaryVerticalPoint
      refine (norm_add_le _ _).trans_lt ?_
      rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
        Real.norm_eq_abs,abs_of_nonneg hβ.le]
      linarith only [hθ',hβH]
    have hA' := binaryPositiveSaddle_amplitude_error hβ.le (show 0 ≤ N by unfold N; positivity) hE hψ.le hΔ (hW _ hz)
    dsimp only [Δ] at hA'
    unfold f binaryPairedRealIntegrand
    convert hA' using 1 <;> simp only [sub_eq_add_neg,Real.exp_add] <;> ring_nf
  have hLower := hInt hV hβ.le (show 0 ≤ N*Real.exp (-(u*β)) by unfold N; positivity)
    (by positivity) hBudget hH hSβ (continuous_binaryPairedRealIntegrand a b m rows u β) hAmp
  exact ⟨(show 0 < (N*Real.exp (-(u*β)))*β*Real.exp (-(1/2 : ℝ))/Real.sqrt V by
    unfold N
    positivity).trans_le hLower,hLower⟩

/-- A principal zero-tilt contour has a strict local integral lower
bound throughout the bounded normalized frequency regime. -/
theorem binaryPairedRealIntegrand_zero_saddle_lower (B : ℝ) :
    ∃ η C D ψ r ε₀ T₀ c : ℝ, 0 < η ∧ 0 < C ∧ 0 < D ∧ 0 < ψ ∧ 0 < r ∧ ψ < ε₀ ∧ 1 ≤ T₀ ∧ 0 < c ∧
      ∀ {K a b i j : ℕ}, 0 < K → 2*K ≤ a → a < b →
      ∀ {m : Fin K → ℕ}, m ∈ binarySmallCountSet K i j →
      ∀ {rows : BinarySmallShapes K} (hrows : rows ∈ binarySmallShapeSet m),
      9*K ≤ 10*(∑ v, m v) → 0 < binaryCommonDisplacement hrows →
      ∀ {u H R : ℝ}, 0 < u → 0 < R → H < r →
      ((a+b+K : ℕ) : ℝ)*H ≤ η → ((a+b+K : ℕ) : ℝ) ≤ R →
      D*(((b : ℝ)+K)*H) ≤ 1 →
      let ε := 6*((K : ℝ)/a)+8*D*(((b : ℝ)+K)*H)
      let e := C*(b : ℝ)*R^3*H^3
      ε ≤ 1/2 → (ε*(1+e*Real.exp e)+e*Real.exp e)+ψ ≤ ε₀ →
      let L := binaryCommonHeadLog a b m rows
      let V := (iteratedDeriv 2 L 0).re
      let A := 1-Real.exp (-(binaryReferenceSlope 0 a b*binaryCommonDisplacement hrows))
      0 < V → T₀/Real.sqrt V ≤ H → u^2 ≤ (B/2)*V →
      0 < (∫ θ in -H..H, binaryPairedRealIntegrand a b m rows u 0 θ) ∧
      c*‖binaryCommonHeadValue a b m rows 0 0‖*A*u/(Real.sqrt V)^3 ≤
        ∫ θ in -H..H, binaryPairedRealIntegrand a b m rows u 0 θ := by
  obtain ⟨η₁,C,D,hη,hC,hD,hG⟩ := binaryCommonHeadValue_matched_gaussian_error
  obtain ⟨T₀,ε₀,c,hT₀,hε₀,hc,hInt⟩ := binaryZeroSaddleIntegral_lower B
  let η := min η₁ 1
  let ψ := ε₀/2
  have hψ : 0 < ψ := by unfold ψ; positivity
  obtain ⟨r,hr,hW⟩ := binaryWeylAmplitude_relative ψ hψ
  refine ⟨η,C,D,ψ,r,ε₀,T₀,c,lt_min hη (by norm_num),hC,hD,hψ,hr,
    by dsimp [ψ]; linarith only [hε₀],hT₀,hc,?_⟩
  intro K a b i j hK ha hab m hm rows hrows hlong hJ u H R hu hR hH' hi hor hDsmall
    ε e hε hBudget L V A hV hH huB
  let N := ‖binaryCommonHeadValue a b m rows 0 0‖*A
  let E := ε*(1+e*Real.exp e)+e*Real.exp e
  let f := binaryPairedRealIntegrand a b m rows u 0
  have hH₀ : 0 ≤ H := (div_nonneg ((by norm_num : (0 : ℝ) ≤ 1).trans hT₀) (by positivity)).trans hH
  have hδ : 0 < binaryReferenceSlope 0 a b := by
    have ha' : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
    have hab' : (a : ℝ) < b := by exact_mod_cast hab
    have hb' : (0 : ℝ) < b := ha'.trans hab'
    exact (div_pos (sub_pos.mpr hab') (by positivity)).trans_le (binaryReferenceSlope_lower (by norm_num) ha' hab'.le)
  have hA : 0 < A := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos hδ hJ)))
  obtain ⟨hQ,hQpos⟩ := binaryCommonHeadValue_at_real_eq_norm (b := b) hK ha hm hrows (β := 0) (by norm_num)
  have hE : 0 ≤ E := by unfold E ε e; positivity
  have hμ : (deriv (binaryCommonHeadLog a b m rows) (0 : ℂ)).re = 0 := by
    rw [binaryCommonHeadLog_first_at_zero,Complex.zero_re]
  have hAmp (θ : ℝ) (hθ : θ ∈ Icc (-H) H) :
      |f θ-N*(θ*Real.sin (u*θ)*Real.exp (-(V*θ^2/2)))| ≤ N*(E+ψ)*u*θ^2*Real.exp (-(V*θ^2/2)) := by
    have hθ' := abs_le.mpr hθ
    have hθN : ((a+b+K : ℕ) : ℝ)*|θ| ≤ η :=
      (mul_le_mul_of_nonneg_left hθ' (by positivity)).trans hi
    have hsmall : D*(0*(K : ℝ)+((b : ℝ)+K)*|θ|) ≤ 1 := by
      rw [zero_mul,zero_add]
      refine le_trans ?_ hDsmall
      gcongr
    let εθ := 6*((K : ℝ)/a)+8*D*(((b : ℝ)+K)*|θ|)
    let eθ := C*(b : ℝ)*R^3*|θ|^3
    have hεθ : εθ ≤ ε := by unfold εθ ε; gcongr
    have heθ : eθ ≤ e := by unfold eθ e; gcongr
    have hεθ₀ : 0 ≤ εθ := by unfold εθ; positivity
    have heθ₀ : 0 ≤ eθ := by unfold eθ; positivity
    have hEθ : εθ*(1+eθ*Real.exp eθ)+eθ*Real.exp eθ ≤ E := by
      unfold E
      gcongr
    let Δ := binaryCommonHeadValue a b m rows 0 θ-binaryCommonHeadValue b a m rows 0 θ
    have hΔ₁ := hG hK ha hab.le hm hrows hlong (β := 0) (by norm_num) hR
      (hθN.trans (min_le_left _ _)) (Or.inl hor) hsmall (by simpa only [zero_mul,zero_add] using hεθ.trans hε)
    dsimp only at hΔ₁
    nth_rw 1 [hQ] at hΔ₁
    simp only [Complex.ofReal_zero,hμ,mul_zero,zero_mul,zero_sub,← Complex.ofReal_neg,← Complex.ofReal_exp] at hΔ₁
    have hΔ : ‖Δ-((N*Real.exp (-(V*θ^2/2)) : ℝ) : ℂ)‖ ≤ N*Real.exp (-(V*θ^2/2))*E := by
      rw [show V*θ^2/2 = θ^2*V/2 by ring]
      have hΔ' : ‖Δ-((N*Real.exp (-(θ^2*V/2)) : ℝ) : ℂ)‖ ≤
          N*Real.exp (-(θ^2*V/2))*(εθ*(1+eθ*Real.exp eθ)+eθ*Real.exp eθ) := by
        rw [show ((N*Real.exp (-(θ^2*V/2)) : ℝ) : ℂ) =
          (‖binaryCommonHeadValue a b m rows 0 0‖ : ℂ)*(Real.exp (-(θ^2*V/2)) : ℂ)*(A : ℂ) by
          unfold N; push_cast; ring]
        exact hΔ₁.trans_eq (by unfold N εθ eθ V; ring)
      exact hΔ'.trans (mul_le_mul_of_nonneg_left hEθ (by unfold N; positivity))
    have hθ₂ : ((a+b+K : ℕ) : ℝ)*|θ| < 2 := (hθN.trans (min_le_right _ _)).trans_lt (by norm_num : (1 : ℝ) < 2)
    have hReal : Δ.im = 0 := by
      unfold Δ binaryCommonHeadValue
      rw [Complex.sub_im,binaryCommonGroupedHeadFactor_zero_tilt_im_eq_zero ha hm hrows hθ₂,
        binaryCommonGroupedHeadFactor_zero_tilt_im_eq_zero (ha.trans hab.le) hm hrows
          (by rw [add_comm b a]; exact hθ₂),sub_zero]
    have hz : ‖binaryVerticalPoint 0 θ‖ < r := by
      unfold binaryVerticalPoint
      rw [Complex.ofReal_zero,zero_add,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
      exact hθ'.trans_lt hH'
    exact binaryZeroSaddle_amplitude_error hu.le (by unfold N; positivity) hψ.le hReal hΔ (hW _ hz)
  have hLower := hInt hV (show 0 ≤ N by unfold N; positivity) hu.le huB (by positivity) hBudget hH
    (continuous_binaryPairedRealIntegrand a b m rows u 0) hAmp
  have hPos := (show 0 < c*N*u/(Real.sqrt V)^3 by unfold N; positivity).trans_le hLower
  exact ⟨hPos,(show c*‖binaryCommonHeadValue a b m rows 0 0‖*A*u/(Real.sqrt V)^3 =
    c*N*u/(Real.sqrt V)^3 by unfold N; ring).trans_le hLower⟩

end Foulkes.FixedScale
