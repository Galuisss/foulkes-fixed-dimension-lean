import Foulkes.FixedScale.BinaryHeadGaussian
import Foulkes.FixedScale.BinaryShortDifference
import Foulkes.FixedScale.BinaryReferenceSlope

open scoped BigOperators

namespace Foulkes.FixedScale

noncomputable def binaryLocalDisplacementWeight {K : ℕ} (a b : ℕ) (β : ℝ)
    {m : Fin K → ℕ} {rows : BinarySmallShapes K} (hrows : rows ∈ binarySmallShapeSet m) : ℝ :=
  if 9*K ≤ 10*(∑ v, m v) then min 1 (binaryReferenceSlope β a b*binaryCommonDisplacement hrows)
  else min 1 (binaryReferenceSlope β a b*(K : ℝ)^2)

/-- A single Gaussian upper bound for the actual paired head works
with either the matched long-term weight or the short-term weight. -/
theorem binaryCommonHeadValue_local_difference_upper :
    ∃ η C D : ℝ, 0 < η ∧ 0 < C ∧ 0 < D ∧
      ∀ {K a b i j : ℕ}, 0 < K → 2*K ≤ a → a ≤ b →
      ∀ {m : Fin K → ℕ}, m ∈ binarySmallCountSet K i j →
      ∀ {rows : BinarySmallShapes K} (hrows : rows ∈ binarySmallShapeSet m),
      ∀ {β θ R V : ℝ}, 0 ≤ β → 0 < R →
      ((a+b+K : ℕ) : ℝ)*|θ| ≤ η → (((a+b+K : ℕ) : ℝ) ≤ R ∨ 1 ≤ R*β) →
      C*(b : ℝ)*R^3*|θ|^3 ≤ 1 →
      D*(β*K+((b : ℝ)+K)*|θ|) ≤ 1 →
      6*((K : ℝ)/a)+8*D*(β*K+((b : ℝ)+K)*|θ|) ≤ 1/2 →
      V ≤ (iteratedDeriv 2 (binaryCommonHeadLog a b m rows) (β : ℂ)).re →
      V ≤ (iteratedDeriv 2 (binaryCommonHeadLog b a m rows) (β : ℂ)).re →
      let Q := binaryCommonHeadValue a b m rows β
      let F := binaryCommonHeadValue b a m rows β
      ‖Q θ-F θ‖ ≤ 3*(Real.exp 1+2)*(1+Real.exp 1)*binaryLocalDisplacementWeight a b β hrows*
        max ‖Q 0‖ ‖F 0‖*Real.exp (-(θ^2*V/2)) := by
  obtain ⟨ηg,C,hηg,hC,hG⟩ := binaryCommonHeadValue_gaussian_majorant
  obtain ⟨ηl,Dl,hηl,hDl,hL⟩ := binaryCommonHeadValue_relative_difference
  obtain ⟨ηs,Ds,hηs,hDs,hS⟩ := binaryCommonHeadValue_short_difference
  let η := min (min ηg ηl) ηs
  let D := max Dl Ds
  refine ⟨η,C,D,lt_min (lt_min hηg hηl) hηs,hC,hDl.trans_le (le_max_left _ _),?_⟩
  intro K a b i j hK ha hab m hm rows hrows β θ R V hβ hR hθ hor hge hsmall hε hVQ hVF Q F
  have hsize : (b : ℝ)+K ≤ ((a+b+K : ℕ) : ℝ) := by push_cast; linarith only [show (0 : ℝ) ≤ a by positivity]
  have hi : ((b : ℝ)+K)*|θ| ≤ η := (mul_le_mul_of_nonneg_right hsize (abs_nonneg θ)).trans hθ
  have hηg' : η ≤ ηg := (min_le_left _ _).trans (min_le_left _ _)
  have hηl' : η ≤ ηl := (min_le_left _ _).trans (min_le_right _ _)
  have hηs' : η ≤ ηs := min_le_right _ _
  have hδ : 0 ≤ binaryReferenceSlope β a b := by
    have ha' : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
    have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
    exact (div_nonneg (sub_nonneg.mpr hab') (by positivity)).trans (binaryReferenceSlope_lower hβ ha' hab')
  have hM : ‖Q θ-F θ‖ ≤ 3*(Real.exp 1+2)*binaryLocalDisplacementWeight a b β hrows*max ‖Q θ‖ ‖F θ‖ := by
    unfold binaryLocalDisplacementWeight
    split_ifs with hlong
    · let ε := 6*((K : ℝ)/a)+8*Dl*(β*K+((b : ℝ)+K)*|θ|)
      have hsmall' : Dl*(β*K+((b : ℝ)+K)*|θ|) ≤ 1 :=
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans hsmall
      have hε' : ε ≤ 1/2 := by
        unfold ε
        refine le_trans ?_ hε
        gcongr
        exact le_max_left _ _
      have hε₀ : 0 ≤ ε := by unfold ε; positivity
      let T := binaryReferenceSlope β a b*binaryCommonDisplacement hrows
      let A := 1-Real.exp (-T)
      have hT : 0 ≤ T := mul_nonneg hδ (binaryCommonDisplacement_nonneg hK hm hrows hlong)
      have hA : 0 ≤ A := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hT))
      have hA' : A ≤ min 1 T := by
        apply le_min (sub_le_self _ (Real.exp_pos _).le)
        linarith only [Real.add_one_le_exp (-T)]
      have hh : ‖(Q θ-F θ)-Q θ*(A : ℂ)‖ ≤ ε*‖Q θ‖*A :=
        hL hK ha hab hm hrows hlong hβ (hi.trans hηl') hsmall' hε'
      have ht := norm_add_le ((Q θ-F θ)-Q θ*(A : ℂ)) (Q θ*(A : ℂ))
      rw [sub_add_cancel,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hA] at ht
      calc
        _ ≤ (ε*‖Q θ‖*A)+(‖Q θ‖*A) := ht.trans (add_le_add hh le_rfl)
        _ = (1+ε)*A*‖Q θ‖ := by ring
        _ ≤ _ := by
          apply mul_le_mul _ (le_max_left _ _) (norm_nonneg _) (by positivity)
          exact mul_le_mul (by linarith only [hε',Real.exp_pos 1]) hA' hA (by positivity)
    · have hsmall' : Ds*(β*K+((b : ℝ)+K)*|θ|) ≤ 1 :=
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)).trans hsmall
      have hε' : 6*((K : ℝ)/a)+8*Ds*(β*K+((b : ℝ)+K)*|θ|) ≤ 1/2 := by
        refine le_trans ?_ hε
        gcongr
        exact le_max_right _ _
      exact hS hK ha hab hm hrows hβ (hi.trans hηs') hsmall' hε'
  have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
  have hQ := hG ha (by omega) hm hrows hβ hR (hθ.trans hηg') hor hge
  have hF := hG (ha.trans hab) (by omega) hm hrows hβ hR
    (by rw [add_comm b a]; exact hθ.trans hηg')
    (by rw [add_comm b a]; exact hor)
    ((by gcongr : C*(a : ℝ)*R^3*|θ|^3 ≤ C*(b : ℝ)*R^3*|θ|^3).trans hge)
  have hI (s : ℝ) (hs : V ≤ s) : Real.exp (-(θ^2*s/2)) ≤ Real.exp (-(θ^2*V/2)) := by
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_left hs (sq_nonneg θ)]
  have hN : 0 ≤ binaryLocalDisplacementWeight a b β hrows := by
    unfold binaryLocalDisplacementWeight
    split_ifs with hlong
    · exact le_min (by norm_num) (mul_nonneg hδ (binaryCommonDisplacement_nonneg hK hm hrows hlong))
    · exact le_min (by norm_num) (by positivity)
  have hU : max ‖Q θ‖ ‖F θ‖ ≤
      (1+Real.exp 1)*max ‖Q 0‖ ‖F 0‖*Real.exp (-(θ^2*V/2)) := by
    apply max_le
    · exact hQ.trans (mul_le_mul
        (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)) (hI _ hVQ) (by positivity)
        (mul_nonneg (by positivity) ((norm_nonneg (Q 0)).trans (le_max_left _ _))))
    · exact hF.trans (mul_le_mul
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)) (hI _ hVF) (by positivity)
        (mul_nonneg (by positivity) ((norm_nonneg (F 0)).trans (le_max_right _ _))))
  exact (hM.trans (mul_le_mul_of_nonneg_left hU (by positivity))).trans_eq (by ring)

end Foulkes.FixedScale
