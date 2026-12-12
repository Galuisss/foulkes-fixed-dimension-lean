import Foulkes.Transition.EmptyOrder.Gap
import Foulkes.Transition.CountProfile
import Foulkes.FixedScale.Spatial.InversionKernel

namespace Foulkes.FixedScale.Transition.EmptyOrder

open Finset Real Spatial
open scoped Classical
noncomputable section

variable {r : ℕ}

/-- A relative displacement of at most half the reference slack keeps
the logarithmic radii negative and between their half and double. -/
theorem near_log_bounds (z : Sample r) (w : Fin (r+2) → ℝ)
    (hnear : ∀ i, |w i-z.z.v i| ≤ slack z.z.v i/2) (i : Fin (r+2)) :
    3/2*z.z.v i ≤ w i ∧ w i ≤ z.z.v i/2 := by
  have h := abs_le.mp (hnear i)
  have hs := slack_le z.z.v i
  constructor <;> linarith only [h.1,h.2,hs]

theorem near_log_neg (z : Sample r) (w : Fin (r+2) → ℝ)
    (hnear : ∀ i, |w i-z.z.v i| ≤ slack z.z.v i/2) (i : Fin (r+2)) :
    w i < 0 :=
  (near_log_bounds z w hnear i).2.trans_lt (by linarith only [z.z.neg i])

theorem head_separated_of_reference (z : Sample r) (w : Fin (r+2) → ℝ)
    (hnear : ∀ i, |w i-z.z.v i| ≤ slack z.z.v i/2)
    (hsep : ∀ j ≠ 0, z.z.v j/6 ≤ z.z.v 0) (j : Fin (r+2)) (hj : j ≠ 0) :
    w j/2 ≤ w 0 := by
  linarith only [(near_log_bounds z w hnear j).2,(near_log_bounds z w hnear 0).1,hsep j hj]

theorem reference_head_separated (z : Sample r)
    (hwidth : 2 ≤ width z.z.v 0) (hsep : ∀ j ≠ 0, 12*width z.z.v j ≤ width z.z.v 0)
    (j : Fin (r+2)) (hj : j ≠ 0) : z.z.v j/6 ≤ z.z.v 0 := by
  have hpos : 0 < width z.z.v j := zero_lt_one.trans_le (width_ge z.z.neg j)
  have hv := width_upper z.z.neg 0
  have hr := width_lower z.z.neg j
  have hb : 6*width z.z.v j ≤ width z.z.v 0-1 := by linarith only [hwidth,hsep j hj]
  have h := (mul_le_mul_of_nonneg_left hb (neg_nonneg.mpr (z.z.neg 0).le)).trans hv
  apply le_of_mul_le_mul_right _ hpos
  linarith only [h,hr]

theorem near_pole_polynomial (z : Sample r) (w : Fin (r+2) → ℝ)
    (hnear : ∀ i, |w i-z.z.v i| ≤ slack z.z.v i/2)
    {D : ℝ} (hD : 2*((z.d:ℝ)+1) ≤ D) (i : Fin (r+2)) :
    1/D ≤ 1-exp (w i) := by
  have hgap : 1/((z.d:ℝ)+1) ≤ 1-exp (z.z.v i) := by
    have h := z.z.width_le i
    have hp := slack_pos z.z.neg i
    change (slack z.z.v i)⁻¹ ≤ (z.d:ℝ)+1 at h
    exact (one_div_le (by positivity) hp).mpr (by simpa only [one_div] using h)
  have he := exp_le_exp.mpr (near_log_bounds z w hnear i).2
  have hs : exp (z.z.v i/2)^2 = exp (z.z.v i) := by
    rw [pow_two,← exp_add]
    congr 1
    ring
  have h₁ : 1/(2*((z.d:ℝ)+1)) ≤ (1-exp (z.z.v i))/2 := by
    simpa only [div_div,mul_comm] using
      div_le_div_of_nonneg_right hgap (by norm_num : (0:ℝ) ≤ 2)
  have h₂ : (1-exp (z.z.v i))/2 ≤ 1-exp (w i) := by
    nlinarith only [he,hs,sq_nonneg (1-exp (z.z.v i/2))]
  exact (one_div_le_one_div_of_le (by positivity) hD).trans (h₁.trans h₂)

theorem near_radius_polynomial (z : Sample r) (w : Fin (r+2) → ℝ)
    (hnear : ∀ i, |w i-z.z.v i| ≤ slack z.z.v i/2)
    {D : ℝ} (hD : 2*((z.d:ℝ)+1) ≤ D) (i : Fin (r+2)) :
    1/D^(2*r+8) ≤ exp (w i) := by
  have hpos : 0 < (z.d:ℝ)+1 := by positivity
  have hD' : 0 < D := (by positivity : 0 < 2*((z.d:ℝ)+1)).trans_le hD
  have hD₁ : (z.d:ℝ)+1 ≤ D := by linarith only [hpos,hD]
  have h₂ : (2:ℝ) ≤ D := by linarith only [hD,Nat.cast_nonneg (α:=ℝ) z.d]
  have hl := (z.z.mem_box (fun i => le_add_of_nonneg_left (Nat.cast_nonneg (z.L i)))).1 i
  change log (1/(2*((z.d:ℝ)+1)*((z.d:ℝ)+1)^(r+2))) ≤ z.z.v i at hl
  have hE := exp_le_exp.mpr hl
  rw [exp_log (by positivity)] at hE
  have hB : 1/D^(r+4) ≤ exp (z.z.v i) := by
    refine (one_div_le_one_div_of_le (by positivity) ?_).trans hE
    have h := mul_le_mul (mul_le_mul h₂ hD₁ hpos.le hD'.le)
      (pow_le_pow_left₀ hpos.le hD₁ (r+2)) (pow_nonneg hpos.le _) (by positivity)
    exact h.trans_eq (by rw [show r+4 = (r+2)+2 by omega,pow_add,pow_two];ring)
  have h := pow_le_pow_left₀ (div_nonneg zero_le_one (pow_nonneg hD'.le _)) hB 2
  have hw : 2*z.z.v i ≤ w i := by
    linarith only [(near_log_bounds z w hnear i).1,z.z.neg i]
  rw [← exp_nat_mul,Nat.cast_ofNat] at h
  refine le_trans ?_ (h.trans (exp_le_exp.mpr hw))
  simp only [one_div,inv_pow,← pow_mul,show (r+4)*2 = 2*r+8 by omega]
  exact le_rfl

/-- The genuine interpolation has negative ordered real logarithms and
polynomially separated adjacent and nonadjacent radii. The exact counts need
only enter through their fixed-tilt spatial load equations. -/
theorem real_order_gap (x : Configuration r) (z : Sample r)
    (hd : z.d = x.a) (hL : StrictAnti z.L) (w : Fin (r+2) → ℝ)
    (hnear : ∀ i, |w i-z.z.v i| ≤ slack z.z.v i/2)
    (hsep : ∀ j ≠ 0, z.z.v j/6 ≤ z.z.v 0)
    {t s ξ : ℝ} (ht : t ∈ Set.Icc 0 1) (hξ : ξ ≤ 0)
    (hload : ∀ i, mixedSpatialLoad x t s ξ w i = z.w i) :
    let D := 2*((x.b:ℝ)+2)
    (∀ i, w i < 0) ∧ StrictAnti w ∧
      (∀ i, 1/D ≤ 1-exp (w i)) ∧
      (∀ i j, i < j → 1/D^(3*r+15) ≤ exp (w i)-exp (w j)) := by
  dsimp only
  let D := 2*((x.b:ℝ)+2)
  have hb : (x.b:ℝ)+1 ≤ D := by unfold D; linarith only [Nat.cast_nonneg (α:=ℝ) x.b]
  have hbd : 2*((z.d:ℝ)+1) ≤ D := by
    have ha : (x.a:ℝ) ≤ x.b := by exact_mod_cast x.a_le_b
    unfold D
    rw [hd]
    linarith only [ha]
  have hD : 0 < D := by unfold D; positivity
  have hD₂ : (2:ℝ) ≤ D := by unfold D; linarith only [Nat.cast_nonneg (α:=ℝ) x.b]
  have hw := near_log_neg z w hnear
  have hPole := near_pole_polynomial z w hnear hbd
  have hhead := head_separated_of_reference z w hnear hsep
  have hgapLoad {i j : Fin (r+2)} (hij : i < j) :
      1 ≤ mixedSpatialLoad x t s ξ w i-mixedSpatialLoad x t s ξ w j := by
    have hn : (z.L j:ℝ)+1 ≤ z.L i := by exact_mod_cast Nat.succ_le_of_lt (hL hij)
    rw [hload i,hload j,Sample.w,Sample.w]
    linarith only [hn]
  have hord : StrictAnti w := by
    intro i j hij
    have hj : j ≠ 0 := fun h => (h ▸ hij).not_ge (Fin.zero_le i)
    by_cases hi : i=0
    · subst i
      linarith only [hhead j hj,hw j]
    · exact mixedSpatialLoad_color_strict hw ht hξ hi hj (by linarith only [hgapLoad hij])
  refine ⟨hw,hord,hPole,fun i j hij => ?_⟩
  have hj : j ≠ 0 := fun h => (h ▸ hij).not_ge (Fin.zero_le i)
  let Δ := w i-w j
  have hΔ : 0 < Δ := sub_pos.mpr (hord hij)
  have hLb : 1/D^(r+7) ≤ Δ := by
    suffices 1 ≤ (2*D^(r+6))*Δ by
      apply (div_le_iff₀ (pow_pos hD _)).mpr
      refine this.trans ?_
      rw [show D^(r+7) = D^(r+6)*D from pow_succ _ _]
      have h := mul_le_mul_of_nonneg_right hD₂ (mul_nonneg (pow_nonneg hD.le (r+6)) hΔ.le)
      linarith only [h]
    by_cases hi : i=0
    · subst i
      have he := (hPole j).trans (by linarith only [add_one_le_exp (w j)] : 1-exp (w j) ≤ -w j)
      have hp := (div_le_iff₀ hD).mp he
      have h : 1 ≤ (2*D)*Δ := by
        have hst := mul_le_mul_of_nonneg_right (hhead j hj) (show 0 ≤ 2*D by positivity)
        unfold Δ
        linarith only [hp,hst]
      apply h.trans
      have hpow : D ≤ D^(r+6) := by
        simpa only [pow_one] using (pow_le_pow_right₀ (by linarith : 1 ≤ D) (show 1 ≤ r+6 by omega))
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by norm_num)) hΔ.le
    · have h := (hgapLoad hij).trans (mixedSpatialLoad_diff_le hw ht hξ hb (fun k _ => hPole k) hi hj)
      change 1 ≤ 2*D^(r+6)*|Δ| at h
      rwa [abs_of_pos hΔ] at h
  have hr := near_radius_polynomial z w hnear hbd j
  have hp := mul_le_mul hLb hr (div_nonneg zero_le_one (pow_nonneg hD.le _)) hΔ.le
  have hE := mul_le_mul_of_nonneg_right (add_one_le_exp Δ) (exp_pos (w j)).le
  rw [← exp_add,show Δ+w j = w i by unfold Δ;ring] at hE
  have hdiff : Δ*exp (w j) ≤ exp (w i)-exp (w j) := by linarith only [hE]
  refine le_trans ?_ (hp.trans hdiff)
  change 1/D^(3*r+15) ≤ (1/D^(r+7))*(1/D^(2*r+8))
  simp only [one_div,← mul_inv,← pow_add,show (r+7)+(2*r+8) = 3*r+15 by omega]
  exact le_rfl

theorem interpolated_order_gap (x : Configuration r) (z : Sample r)
    (hd : z.d = x.a) (hL : StrictAnti z.L) (w : Fin (r+2) → ℝ)
    (hnear : ∀ i, |w i-z.z.v i| ≤ slack z.z.v i/2)
    (hsep : ∀ j ≠ 0, z.z.v j/6 ≤ z.z.v 0)
    {t s : ℝ} (ht : t ∈ Set.Icc 0 1) (hs : s < (x.a:ℝ)+1)
    (hload : ∀ i, mixedSpatialLoad x t s (interpolatedCountTilt x.a x.b (w 0) t s) w i = z.w i) :
    let D := 2*((x.b:ℝ)+2)
    (∀ i, w i < 0) ∧ StrictAnti w ∧
      (∀ i, 1/D ≤ 1-exp (w i)) ∧
      (∀ i j, i < j → 1/D^(3*r+15) ≤ exp (w i)-exp (w j)) := by
  have hb : (x.a:ℝ) ≤ x.b := by exact_mod_cast x.a_le_b
  exact real_order_gap x z hd hL w hnear hsep ht
    (interpolatedCountTilt_nonpos (near_log_neg z w hnear 0) ht hs (by linarith only [hb,hs])) hload

/-- The actual real Weyl factor, including differences from the first
letter of radius one, has a fixed polynomial lower bound. -/
theorem real_weyl_polynomial {D : ℝ} (hD : 1 ≤ D) (w : Fin (r+2) → ℝ)
    (hgap : ∀ i j, i < j → 1/D^(3*r+15) ≤ exp (w i)-exp (w j))
    (hPole : ∀ i, 1/D ≤ 1-exp (w i)) :
    (D⁻¹)^((3*r+15)*(r+2)*(r+2)+(r+2)) ≤
      inversionWeyl true (exp ∘ w)*inversionSingletons true (exp ∘ w) := by
  let p := D⁻¹
  have hp : 0 < p := inv_pos.mpr (zero_lt_one.trans_le hD)
  have hp₁ : p ≤ 1 := inv_le_one_of_one_le₀ hD
  have hW : p^((3*r+15)*(r+2)*(r+2)) ≤ inversionWeyl true (exp ∘ w) := by
    unfold inversionWeyl
    simp only [true_or,ite_true,Function.comp_apply]
    have he (i : Fin (r+2)) : (∏ j ∈ Ioi i, (exp (w i)-exp (w j))) =
        ∏ j, if i < j then exp (w i)-exp (w j) else 1 := by
      have hf : (univ : Finset (Fin (r+2))).filter (fun j => i < j) = Ioi i := by
        ext j
        simp
      rw [← hf]
      exact prod_filter _ _
    simp_rw [he]
    have hh : (∏ _ : Fin (r+2), ∏ _ : Fin (r+2), p^(3*r+15)) ≤
        ∏ i, ∏ j, if i < j then exp (w i)-exp (w j) else 1 := by
      apply prod_le_prod₀ (fun _ _ => prod_nonneg fun _ _ => pow_nonneg hp.le _)
      intro i _
      apply prod_le_prod₀ (fun _ _ => pow_nonneg hp.le _)
      intro j _
      by_cases hij : i < j
      · rw [ite_eq_left hij]
        simpa only [p,inv_pow,one_div] using hgap i j hij
      · rw [ite_eq_right hij]
        exact pow_le_one₀ hp.le hp₁
    simpa only [prod_const,card_univ,Fintype.card_fin,← pow_mul] using hh
  have hS : p^(r+2) ≤ inversionSingletons true (exp ∘ w) := by
    have h := prod_le_prod₀ (s:=univ) (fun _ : Fin (r+2) => fun _ => hp.le)
      (fun i _ => by simpa only [p,one_div,Function.comp_apply] using hPole i)
    simpa only [prod_const,card_univ,Fintype.card_fin,inversionSingletons,ite_true,Function.comp_apply] using h
  rw [pow_add]
  exact mul_le_mul hW hS (pow_nonneg hp.le _) ((pow_nonneg hp.le _).trans hW)

end
end Foulkes.FixedScale.Transition.EmptyOrder
