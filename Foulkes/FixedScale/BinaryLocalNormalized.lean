import Foulkes.FixedScale.BinaryContourUnit
import Foulkes.FixedScale.BinaryPairedUpperIntegral
import Foulkes.FixedScale.BinaryTermWeights

open scoped BigOperators
open MeasureTheory
open Set

namespace Foulkes.FixedScale

/-- The numerical inputs to the local binary contour estimates. -/
structure BinaryLocalSmall (K a b : ℕ) (β H R η : ℝ) : Prop where
  tilt : β+H ≤ η
  angle : ((a+b+K : ℕ) : ℝ)*H ≤ η
  tail_ratio : (K : ℝ)/a ≤ η
  tilt_tail : β*(K : ℝ) ≤ η
  cubic : (b : ℝ)*R^3*H^3 ≤ η

private theorem binary_local_budget {η₀ C D r t : ℝ} (hη₀ : 0 < η₀)
    (hC : 0 < C) (hD : 0 < D) (hr : 0 < r) (ht : 0 < t) :
    ∃ η > 0, ∀ {K a b : ℕ} {β H R : ℝ}, 0 ≤ β → 0 ≤ H → 0 ≤ R →
      BinaryLocalSmall K a b β H R η →
      β+H < r ∧ ((a+b+K : ℕ) : ℝ)*H ≤ η₀ ∧ D*(β*K+((b : ℝ)+K)*H) ≤ 1 ∧
      let e := C*(b : ℝ)*R^3*H^3
      let w := 6*((K : ℝ)/a)+8*D*(β*K+((b : ℝ)+K)*H)
      0 ≤ e ∧ e ≤ 1 ∧ w ≤ 1/2 ∧ w*(1+e*Real.exp e)+e*Real.exp e ≤ t := by
  let Z := 6+16*D
  let Y := Z*(1+Real.exp 1)+C*Real.exp 1
  let T := 1+2*D+C+Z+Y
  let η := min η₀ (min (r/2) (min (1/2) t/T))
  have hZ : 0 < Z := by unfold Z; positivity
  have hY : 0 < Y := by unfold Y; positivity
  have hT : 0 < T := by unfold T; positivity
  have hη : 0 < η := lt_min hη₀ (lt_min (by positivity) (div_pos (lt_min (by norm_num) ht) hT))
  have hη₁ : η ≤ η₀ := min_le_left _ _
  have hηr : η ≤ r/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hηT : η*T ≤ min (1/2) t :=
    (le_div_iff₀ hT).1 ((min_le_right _ _).trans (min_le_right _ _))
  have hηT₁ : T*η ≤ 1/2 := by simpa only [mul_comm T η] using hηT.trans (min_le_left _ _)
  have hηT₂ : T*η ≤ t := by simpa only [mul_comm T η] using hηT.trans (min_le_right _ _)
  refine ⟨η,hη,?_⟩
  intro K a b β H R hβ hH hR h
  let e := C*(b : ℝ)*R^3*H^3
  let w := 6*((K : ℝ)/a)+8*D*(β*K+((b : ℝ)+K)*H)
  have hangle : ((b : ℝ)+K)*H ≤ η := by
    refine le_trans ?_ h.angle
    push_cast
    exact mul_le_mul_of_nonneg_right (by linarith only [Nat.cast_nonneg a (α := ℝ)]) hH
  have h2D : 2*D ≤ T := by unfold T; linarith only [hC,hZ,hY]
  have hCT : C ≤ T := by unfold T; linarith only [hD,hZ,hY]
  have hZT : Z ≤ T := by unfold T; linarith only [hD,hC,hY]
  have hYT : Y ≤ T := by unfold T; linarith only [hD,hC,hZ]
  have hsmall : D*(β*K+((b : ℝ)+K)*H) ≤ (2*D)*η := by
    nlinarith only [mul_le_mul_of_nonneg_left (add_le_add h.tilt_tail hangle) hD.le]
  have he : e ≤ C*η := by
    have he := mul_le_mul_of_nonneg_left h.cubic hC.le
    unfold e
    linarith only [he]
  have he₁ : e ≤ 1 := (he.trans ((mul_le_mul_of_nonneg_right hCT hη.le).trans hηT₁)).trans
    (by norm_num : (1/2 : ℝ) ≤ 1)
  have hw : w ≤ Z*η := by
    unfold w Z
    nlinarith only [h.tail_ratio,hsmall]
  have hw₀ : 0 ≤ w := by unfold w; positivity
  have hw₁ : w ≤ 1/2 := hw.trans ((mul_le_mul_of_nonneg_right hZT hη.le).trans hηT₁)
  have he₀ : 0 ≤ e := by unfold e; positivity
  have he_exp : e*Real.exp e ≤ e*Real.exp 1 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he₁) he₀
  have hbig : w*(1+e*Real.exp e)+e*Real.exp e ≤ Y*η := by
    have h₁ : e*Real.exp e ≤ Real.exp 1 := he_exp.trans (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right he₁ (Real.exp_pos (1 : ℝ)).le)
    have h₂ := mul_le_mul hw (add_le_add_right h₁ 1) (show 0 ≤ 1+e*Real.exp e by positivity)
      (show 0 ≤ Z*η by positivity)
    have h₃ := he_exp.trans (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le)
    unfold Y
    nlinarith only [h₂,h₃]
  refine ⟨h.tilt.trans_lt (hηr.trans_lt (by linarith only [hr])),h.angle.trans hη₁,
    (hsmall.trans ((mul_le_mul_of_nonneg_right h2D hη.le).trans hηT₁)).trans (by norm_num),
    he₀,he₁,hw₁,?_⟩
  exact hbig.trans ((mul_le_mul_of_nonneg_right hYT hη.le).trans hηT₂)

private theorem binary_inverse_variance_le_tilt {v c M β V : ℝ} (hv : 0 < v) (hc : 0 < c)
    (hM : 0 < M) (hV : v*(M*Real.sqrt M) ≤ Real.sqrt V)
    (hβ : c/(M*Real.sqrt M) ≤ β) :
    1/Real.sqrt V ≤ (1/(v*c))*β := by
  let S := M*Real.sqrt M
  have hS : 0 < S := by unfold S; positivity
  calc
    _ ≤ 1/(v*S) := one_div_le_one_div_of_le (by positivity) hV
    _ = (1/(v*c))*(c/S) := by field_simp [hv.ne',hc.ne',hS.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left hβ (by positivity)

/-- The local upper bound for all genuine paired terms, after
normalizing their frequencies and common Gaussian scale. -/
theorem binaryPairedIntegral_inner_upper_normalized (v cβ : ℝ) (hv : 0 < v) (hcβ : 0 < cβ) :
    ∃ A η : ℝ, 0 < A ∧ 0 < η ∧
      ∀ {r : ℕ} (x : Configuration r), 0 < x.tail → 2*x.tail ≤ x.a →
      ∀ {i j : ℕ} {m : Fin x.tail → ℕ}, m ∈ binarySmallCountSet x.tail i j →
      ∀ {rows : BinarySmallShapes x.tail} (hrows : rows ∈ binarySmallShapeSet m),
      ∀ {β M H R V : ℝ}, 0 < M → 0 ≤ β → 0 ≤ H → 0 < R →
      BinaryLocalSmall x.tail x.a x.b β H R η →
      (((x.a+x.b+x.tail : ℕ) : ℝ) ≤ R ∨ 1 ≤ R*β) →
      (β = 0 ∨ cβ/(M*Real.sqrt M) ≤ β) →
      β*(x.tail : ℝ) ≤ 1 → v*(M*Real.sqrt M) ≤ Real.sqrt V →
      V ≤ (iteratedDeriv 2 (binaryCommonHeadLog x.a x.b m rows) (β : ℂ)).re →
      V ≤ (iteratedDeriv 2 (binaryCommonHeadLog x.b x.a m rows) (β : ℂ)).re →
      let u := binaryShiftedFrequency x.binaryU i j
      |∫ θ in -H..H, binaryPairedRealIntegrand x.a x.b m rows u β θ| ≤
        A*(1+(i+j : ℕ))*binaryContourUnit x.binaryU β M*binaryLocalDisplacementWeight x.a x.b β hrows*
          max ‖binaryCommonHeadValue x.a x.b m rows β 0‖ ‖binaryCommonHeadValue x.b x.a m rows β 0‖ := by
  let S := 1/(v*cβ)
  have hS : 0 ≤ S := by unfold S; positivity
  obtain ⟨η₀,C,D,r₀,A,hη₀,hC,hD,hr₀,hA,h⟩ := binaryPairedRealIntegrand_inner_upper S hS
  obtain ⟨B,hB,hU⟩ := binaryContourUnit_upper v hv
  obtain ⟨η,hη,hBudget⟩ := binary_local_budget hη₀ hC hD hr₀ (by norm_num : (0 : ℝ) < 1)
  refine ⟨A*B,η,mul_pos hA hB,hη,?_⟩
  intro r x hK ha i j m hm rows hrows β M H R V hM hβ hH hR hsmall hwide htilt hβK hV hVQ hVF u
  have hvS : 0 < v*(M*Real.sqrt M) := by positivity
  have hsv := hvS.trans_le hV
  have hV₀ : 0 < V := Real.sqrt_pos.mp hsv
  have hβ' : β = 0 ∨ 1/Real.sqrt V ≤ S*β := htilt.imp_right
    (binary_inverse_variance_le_tilt hv hcβ hM hV)
  obtain ⟨hβH,hI,hD',_,he,hw,_⟩ := hBudget hβ hH hR.le hsmall
  have hp : ((i+j : ℕ) : ℝ) ≤ x.tail := by
    have hweighted := (Finset.mem_filter.mp hm).2
    exact_mod_cast (show i+j ≤ x.tail by omega)
  have hpβ := (mul_le_mul_of_nonneg_left hp hβ).trans hβK
  have hpr := h hK ha x.a_le_b hm hrows (u := u) hβ hH hR hV₀ hβH hI hwide he hD' hw hVQ hVF hβ'
  have hU' := hU x.binaryU_half_le hM hβ hpβ (x.binary_frequency_shift_le i j) hV
  let W := binaryLocalDisplacementWeight x.a x.b β hrows
  let Q := max ‖binaryCommonHeadValue x.a x.b m rows β 0‖ ‖binaryCommonHeadValue x.b x.a m rows β 0‖
  have hδ : 0 ≤ binaryReferenceSlope β x.a x.b :=
    (div_nonneg (sub_nonneg.mpr (by exact_mod_cast x.a_le_b)) (by positivity)).trans
      (binaryReferenceSlope_lower hβ x.a_pos (by exact_mod_cast x.a_le_b))
  have hW : 0 ≤ W := by
    unfold W binaryLocalDisplacementWeight
    split_ifs with hlong
    · exact le_min (by norm_num) (mul_nonneg hδ (binaryCommonDisplacement_nonneg hK hm hrows hlong))
    · exact le_min (by norm_num) (by positivity)
  exact hpr.trans ((mul_le_mul_of_nonneg_left hU'
    (mul_nonneg (mul_nonneg hA.le hW) ((norm_nonneg _).trans (le_max_left _ _)))).trans_eq (by ring))

theorem BinaryLocalSmall.mono {K a b : ℕ} {β H R η η' : ℝ}
    (h : BinaryLocalSmall K a b β H R η) (he : η ≤ η') : BinaryLocalSmall K a b β H R η' :=
  ⟨h.tilt.trans he,h.angle.trans he,h.tail_ratio.trans he,h.tilt_tail.trans he,h.cubic.trans he⟩

/-- The Gaussian principal lower bound on the actual inner arc,
in the same units as the local bounds for every other term. -/
theorem binaryPairedIntegral_inner_lower_normalized (v V₀ cβ : ℝ) (hv : 0 < v) (hV₀ : 0 < V₀) (hcβ : 0 < cβ) :
    ∃ c η T : ℝ, 0 < c ∧ 0 < η ∧ 0 < T ∧
      ∀ {r : ℕ} (x : Configuration r), 0 < x.tail → 2*x.tail ≤ x.a → x.a < x.b →
      ∀ {m : Fin x.tail → ℕ}, m ∈ binarySmallCountSet x.tail 0 0 →
      ∀ {rows : BinarySmallShapes x.tail} (hrows : rows ∈ binarySmallShapeSet m),
      9*x.tail ≤ 10*(∑ j, m j) → 0 < binaryCommonDisplacement hrows →
      ∀ {β M H R : ℝ}, 0 < M → 0 ≤ β → 0 ≤ H → 0 < R →
      BinaryLocalSmall x.tail x.a x.b β H R η →
      (((x.a+x.b+x.tail : ℕ) : ℝ) ≤ R ∨ 1 ≤ R*β) → T/(M*Real.sqrt M) ≤ H →
      ((β = 0 ∧ x.binaryU ≤ M*Real.sqrt M) ∨
        (0 < β ∧ cβ/(M*Real.sqrt M) ≤ β ∧ binaryCommonHeadSlope x.a x.b m rows β = x.binaryU)) →
      let V := (iteratedDeriv 2 (binaryCommonHeadLog x.a x.b m rows) (β : ℂ)).re
      v*(M*Real.sqrt M) ≤ Real.sqrt V → Real.sqrt V ≤ V₀*(M*Real.sqrt M) →
      c*binaryContourUnit x.binaryU β M*binaryLocalDisplacementWeight x.a x.b β hrows*
        ‖binaryCommonHeadValue x.a x.b m rows β 0‖ ≤
        ∫ θ in -H..H, binaryPairedRealIntegrand x.a x.b m rows x.binaryU β θ := by
  let S := 1/(v*cβ)
  let B := 2/v^2
  have hS : 0 ≤ S := by unfold S; positivity
  obtain ⟨ηp,Cp,Dp,ψp,rp,εp,hηp,hCp,hDp,hψp,hrp,hεp,hP⟩ := binaryPairedRealIntegrand_positive_saddle_lower S hS
  obtain ⟨ηz,Cz,Dz,ψz,rz,εz,Tz,cz,hηz,hCz,hDz,hψz,hrz,hεz,hTz,hcz,hZ⟩ := binaryPairedRealIntegrand_zero_saddle_lower B
  obtain ⟨ηp',hηp',hBudgetP⟩ := binary_local_budget hηp hCp hDp hrp
    (div_pos (sub_pos.mpr hεp) (show 0 < 1+ψp by positivity))
  obtain ⟨ηz',hηz',hBudgetZ⟩ := binary_local_budget hηz hCz hDz hrz (sub_pos.mpr hεz)
  obtain ⟨cU,hcU,hUnit⟩ := binaryContourUnit_lower V₀ hV₀
  let η := min ηp' ηz'
  let T := max 1 Tz/v
  let L := min cz (Real.exp (-(1/2 : ℝ)))
  let c := L*cU/2
  have hL : 0 < L := lt_min hcz (Real.exp_pos _)
  have hT : 0 < T := div_pos ((zero_lt_one : (0 : ℝ) < 1).trans_le (le_max_left _ _)) hv
  refine ⟨c,η,T,by unfold c; positivity,lt_min hηp' hηz',hT,?_⟩
  intro r x hK ha hab m hm rows hrows hlong hJ β M H R hM hβ hH hR hsmall hwide hTH hcase V hVlo hVhi
  let Z := M*Real.sqrt M
  have hZ₀ : 0 < Z := by unfold Z; positivity
  have hVroot := (mul_pos hv hZ₀).trans_le hVlo
  have hV : 0 < V := Real.sqrt_pos.mp hVroot
  have hu : 0 < x.binaryU := by have hi := x.binaryU_half_le; linarith only [hi]
  let Δ := binaryReferenceSlope β x.a x.b*binaryCommonDisplacement hrows
  let A := 1-Real.exp (-Δ)
  let W := binaryLocalDisplacementWeight x.a x.b β hrows
  let Q := ‖binaryCommonHeadValue x.a x.b m rows β 0‖
  let G := if β = 0 then x.binaryU/(Real.sqrt V)^3 else Real.exp (-(x.binaryU*β))*β/Real.sqrt V
  have hba : (x.a : ℝ) < x.b := by exact_mod_cast hab
  have hb := x.a_pos.trans hba
  have hδ : 0 ≤ binaryReferenceSlope β x.a x.b :=
    (div_nonneg (sub_nonneg.mpr hba.le) (by positivity)).trans (binaryReferenceSlope_lower hβ x.a_pos hba.le)
  have hΔ : 0 ≤ Δ := mul_nonneg hδ hJ.le
  have hA : 0 ≤ A := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hΔ))
  have hW : W ≤ 2*A := by
    unfold W binaryLocalDisplacementWeight
    rw [ite_eq_left hlong]
    exact binary_capped_deficit_le hΔ
  have hQ : 0 ≤ Q := norm_nonneg _
  have hUnit' : cU*binaryContourUnit x.binaryU β M ≤ G := hUnit hu hM hβ hVroot hVhi
  have hInv (u : ℝ) (hu₀ : 0 ≤ u) (huT : u ≤ max 1 Tz) : u/Real.sqrt V ≤ H := by
    refine ((div_le_div_of_nonneg_left hu₀ (mul_pos hv hZ₀) hVlo).trans ?_).trans hTH
    have hh := div_le_div_of_nonneg_right (div_le_div_of_nonneg_right huT hv.le) hZ₀.le
    unfold T
    convert hh using 1
    rw [div_div]
  have hmain : L*Q*A*G ≤ ∫ θ in -H..H, binaryPairedRealIntegrand x.a x.b m rows x.binaryU β θ := by
    rcases hcase with ⟨hβz,huZ⟩ | ⟨hβp,hβmin,hμ⟩
    · subst β
      have hη' : BinaryLocalSmall x.tail x.a x.b 0 H R ηz' := hsmall.mono (min_le_right _ _)
      obtain ⟨hr,hI,hD,_,_,hw,hE⟩ := hBudgetZ le_rfl hH hR.le hη'
      have hSize := hwide.resolve_right (by simp only [mul_zero,not_le]; exact zero_lt_one)
      have hI' : H < rz := by rwa [zero_add] at hr
      have hD' : Dz*(((x.b : ℝ)+x.tail)*H) ≤ 1 := by simpa only [zero_mul,zero_add] using hD
      have hw' : 6*((x.tail : ℝ)/x.a)+8*Dz*(((x.b : ℝ)+x.tail)*H) ≤ 1/2 := by
        simpa only [zero_mul,zero_add] using hw
      have hE' : (6*((x.tail : ℝ)/x.a)+8*Dz*(((x.b : ℝ)+x.tail)*H))*
          (1+(Cz*(x.b : ℝ)*R^3*H^3)*Real.exp (Cz*(x.b : ℝ)*R^3*H^3))+
          (Cz*(x.b : ℝ)*R^3*H^3)*Real.exp (Cz*(x.b : ℝ)*R^3*H^3)+ψz ≤ εz := by
        simp only [zero_mul,zero_add] at hE
        linarith only [hE]
      have hUV : x.binaryU^2 ≤ (B/2)*V := by
        have hsq := (pow_le_pow_left₀ (show 0 ≤ v*Z by positivity) hVlo 2)
        rw [Real.sq_sqrt hV.le] at hsq
        have he : (B/2)*V = V/v^2 := by unfold B; ring
        rw [he]
        apply (le_div_iff₀ (sq_pos_of_pos hv)).mpr
        nlinarith only [pow_le_pow_left₀ hu.le huZ 2,
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu.le huZ 2) (sq_nonneg v),hsq]
      have hRes := (hZ hK ha hab hm hrows hlong hJ hu hR hI' hI hSize hD' hw' hE'
        (by simpa only [V,Complex.ofReal_zero] using hV)
        (by simpa only [V,Complex.ofReal_zero] using hInv Tz (zero_le_one.trans hTz) (le_max_right _ _))
        (by simpa only [V,Complex.ofReal_zero] using hUV)).2
      calc
        _ ≤ cz*Q*A*G := by
          have hG : 0 ≤ G := by unfold G; simp only [ite_true]; positivity
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (min_le_left _ _) hQ) hA) hG
        _ ≤ _ := by
          unfold Q A Δ G
          simp only [ite_true,Complex.ofReal_zero,V]
          convert hRes using 1
          ring
    · have hη' : BinaryLocalSmall x.tail x.a x.b β H R ηp' := hsmall.mono (min_le_left _ _)
      obtain ⟨hr,hI,hD,_,_,hw,hE⟩ := hBudgetP hβ hH hR.le hη'
      have hE' := mul_le_mul_of_nonneg_right hE (show 0 ≤ 1+ψp by positivity)
      rw [div_mul_cancel₀ _ (show 1+ψp ≠ 0 by positivity)] at hE'
      have hRes := (hP hK ha hab hm hrows hlong hJ hβp hR hr hI hwide hD hw (by linarith only [hE'])
        hV (hInv 1 zero_le_one (le_max_left _ _))
        (binary_inverse_variance_le_tilt hv hcβ hM hVlo hβmin)).2
      change (deriv (binaryCommonHeadLog x.a x.b m rows) (β : ℂ)).re = x.binaryU at hμ
      rw [hμ] at hRes
      calc
        _ ≤ Real.exp (-(1/2 : ℝ))*Q*A*G := by
          have hG : 0 ≤ G := by unfold G; rw [ite_eq_right hβp.ne']; positivity
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (min_le_right _ _) hQ) hA) hG
        _ ≤ _ := by
          unfold G Q A Δ
          rw [ite_eq_right hβp.ne']
          convert hRes using 1
          ring
  calc
    _ ≤ c*binaryContourUnit x.binaryU β M*(2*A)*Q := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hW (mul_nonneg (by unfold c; positivity)
        (binaryContourUnit_pos hu hβ hM).le)) hQ
    _ = L*Q*A*(cU*binaryContourUnit x.binaryU β M) := by unfold c; ring
    _ ≤ L*Q*A*G := mul_le_mul_of_nonneg_left hUnit' (mul_nonneg (mul_nonneg hL.le hQ) hA)
    _ ≤ _ := hmain

end Foulkes.FixedScale
