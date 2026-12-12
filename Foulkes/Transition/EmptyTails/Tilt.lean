import Foulkes.Transition.EmptyTails.Majorant
import Foulkes.Transition.CountVarianceWindow
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace Foulkes.FixedScale.Transition

open Finset Real CountCurve Set Filter Topology Foulkes.Finite
open scoped BigOperators Classical
noncomputable section

/-- The positive-color pole margin for both endpoints of the interpolation. -/
def emptyCountPole {r : ℕ} (x : Configuration r) (u : Fin (r+2) → ℂ)
    (ξ γ : ℝ) : Prop :=
  (∀ i : PositiveAlphabet r x.a, exp ξ*positiveWeight (fun k => ‖u k‖) i ≤ 1-γ) ∧
  (∀ i : PositiveAlphabet r x.b, exp ξ*positiveWeight (fun k => ‖u k‖) i ≤ 1-γ)

theorem emptyCountPole_shift {r : ℕ} (x : Configuration r) (u : Fin (r+2) → ℂ)
    {ξ γ τ : ℝ} (hγ : 0 < γ) (hτ : exp (|τ|) ≤ 1+γ/2)
    (h : emptyCountPole x u ξ γ) : emptyCountPole x u (ξ+τ) (γ/2) := by
  have H {d : ℕ} (hd : ∀ i : PositiveAlphabet r d,
      exp ξ*positiveWeight (fun k => ‖u k‖) i ≤ 1-γ) (i : PositiveAlphabet r d) :
      exp (ξ+τ)*positiveWeight (fun k => ‖u k‖) i ≤ 1-γ/2 := by
    let w := exp ξ*positiveWeight (fun k => ‖u k‖) i
    have hw : 0 ≤ w := mul_nonneg (exp_pos _).le (prod_nonneg fun k _ => pow_nonneg (norm_nonneg _) _)
    have hmul : exp τ*w ≤ (1+γ/2)*w :=
      mul_le_mul_of_nonneg_right ((exp_le_exp.mpr (le_abs_self τ)).trans hτ) hw
    have h₁ : (γ/2)*w ≤ γ/2 :=
      mul_le_of_le_one_right (by positivity) (by have := hd i; dsimp [w]; linarith)
    rw [exp_add,mul_comm (exp ξ),mul_assoc]
    change exp τ*w ≤ _
    linarith only [hmul,h₁,hd i]
  exact ⟨H h.1,H h.2⟩

private theorem positiveCountVariance_nonneg {r d : ℕ} (u : Fin (r+2) → ℝ)
    (hu : ∀ i, 0 ≤ u i) (ξ : ℝ) : 0 ≤ positiveCountVariance d u ξ := by
  unfold positiveCountVariance
  exact sum_nonneg fun i _ => div_nonneg
    (mul_nonneg (exp_pos _).le (prod_nonneg fun k _ => pow_nonneg (hu k) _)) (sq_nonneg _)

/-- A signed count tilt at a stationary count pays only a quadratic
pressure increment beyond its linear term. -/
theorem emptyCount_pressure_shift_le {r : ℕ} (x : Configuration r) (t : ℝ)
    (u : Fin (r+2) → ℂ) {ξ γ τ s : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (hγ : 0 < γ) (hτ : exp (|τ|) ≤ 1+γ/2)
    (h : emptyCountPole x u ξ γ)
    (hs : interpolatedCountMean x.a x.b (fun k => ‖u k‖) t ξ = s) :
    mixedColorPressure x t (fun k => ‖u k‖) (ξ+τ) ≤
      mixedColorPressure x t (fun k => ‖u k‖) ξ + τ*s + τ^2*(4*exp (|τ|)/γ)*s := by
  let ρ (k : Fin (r+2)) := ‖u k‖
  let B (y : ℝ) := ξ+τ*y
  let M (y : ℝ) := interpolatedCountMean x.a x.b ρ t (B y)
  let V (y : ℝ) := (1-t)*positiveCountVariance x.a ρ (B y)+t*positiveCountVariance x.b ρ (B y)
  let C := (4*exp (|τ|)/γ)*s
  have hB (y : ℝ) : HasDerivAt B τ y := by
    simpa only [id,mul_one] using ((hasDerivAt_id y).const_mul τ).const_add ξ
  have hP {d : ℕ} (hp : ∀ i : PositiveAlphabet r d, exp ξ*positiveWeight ρ i ≤ 1-γ)
      (y : ℝ) (hy : y ∈ Icc (0:ℝ) 1) :=
    positiveCountVariance_le_center_mean ρ (fun _ => norm_nonneg _) hγ hτ hp hy
  have hM (y : ℝ) (hy : y ∈ Icc (0:ℝ) 1) : HasDerivAt M (V y*τ) y := by
    unfold M interpolatedCountMean V
    convert (((positiveCountMean_hasDerivAt x.a ρ (B y) (hP h.1 y hy).1).comp y (hB y)).const_mul
      (1-t)).add (((positiveCountMean_hasDerivAt x.b ρ (B y) (hP h.2 y hy).1).comp y
      (hB y)).const_mul t) using 1
    · rfl
    · ring
  have hV (y : ℝ) (hy : y ∈ Icc (0:ℝ) 1) : V y ≤ C := by
    have hh := add_le_add
      (mul_le_mul_of_nonneg_left (hP h.1 y hy).2 (sub_nonneg.mpr ht.2))
      (mul_le_mul_of_nonneg_left (hP h.2 y hy).2 ht.1)
    change (1-t)*positiveCountMean x.a ρ ξ+t*positiveCountMean x.b ρ ξ = s at hs
    unfold V C
    linarith only [hh,congrArg ((4*exp (|τ|)/γ)*·) hs]
  have hV0 (y : ℝ) : 0 ≤ V y :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (positiveCountVariance_nonneg _ (fun _ => norm_nonneg _) _))
      (mul_nonneg ht.1 (positiveCountVariance_nonneg _ (fun _ => norm_nonneg _) _))
  have hC : 0 ≤ C := (hV0 0).trans (hV 0 ⟨le_rfl,zero_le_one⟩)
  have hclose (y : ℝ) (hy : y ∈ Ico (0:ℝ) 1) : ‖M y-M 0‖ ≤ |τ| * C := by
    have hb := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun y hy => (hM y hy).hasDerivWithinAt)
      (C:=|τ| * C) (fun y (hy : y ∈ Ico (0:ℝ) 1) => by
        rw [norm_mul,Real.norm_of_nonneg (hV0 y),Real.norm_eq_abs,mul_comm]
        exact mul_le_mul_of_nonneg_left (hV y (Ico_subset_Icc_self hy)) (abs_nonneg _))
      y (Ico_subset_Icc_self hy)
    rw [sub_zero] at hb
    exact hb.trans (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) hC) hy.2.le)
  let F (y : ℝ) := mixedColorPressure x t ρ (B y)-τ*M 0*y
  have hF (y : ℝ) (hy : y ∈ Icc (0:ℝ) 1) : HasDerivAt F (τ*(M y-M 0)) y := by
    unfold F mixedColorPressure
    convert ((((positiveCountPressure_hasDerivAt x.a ρ (B y) (hP h.1 y hy).1).comp y (hB y)).const_mul
      (1-t)).add (((positiveCountPressure_hasDerivAt x.b ρ (B y) (hP h.2 y hy).1).comp y
      (hB y)).const_mul t)).sub ((hasDerivAt_id y).const_mul (τ*M 0)) using 1
    · rfl
    · unfold M interpolatedCountMean
      ring
  have hD := norm_image_sub_le_of_norm_deriv_le_segment_01' (fun y hy => (hF y hy).hasDerivWithinAt)
    (C:=τ^2*C) (fun y hy => by
      rw [norm_mul,Real.norm_eq_abs τ]
      refine (mul_le_mul_of_nonneg_left (hclose y hy) (abs_nonneg _)).trans_eq ?_
      rw [← mul_assoc,← sq_abs,pow_two])
  have hm : M 0 = s := by simpa only [M,B,mul_zero,add_zero] using hs
  have hD' : F 1-F 0 ≤ τ^2*C := (le_abs_self _).trans (by rwa [Real.norm_eq_abs] at hD)
  simp only [F,B,mul_one,mul_zero,add_zero,sub_zero,hm] at hD'
  unfold C at hD'
  linarith only [hD']

private theorem positiveAlphabet_card_le (r d : ℕ) :
    Fintype.card (PositiveAlphabet r d) ≤ (d+1)^(r+3) := by
  let f (i : PositiveAlphabet r d) : Fin (d+1) × (Fin (r+2) → Fin (d+1)) :=
    (i.val.1, fun k => ⟨i.val.2.val k, Nat.lt_succ_of_le (by
      have hn := (mem_piAntidiag.mp i.val.2.property).1
      have hk : i.val.2.val k ≤ i.val.1.val :=
        (single_le_sum (f:=i.val.2.val) (fun _ _ => Nat.zero_le _) (mem_univ k)).trans_eq hn
      exact hk.trans (Nat.le_of_lt_succ i.val.1.isLt))⟩)
  have hf : Function.Injective f := by
    intro i j he
    have h₁ : i.val.1 = j.val.1 := congrArg Prod.fst he
    apply Subtype.ext
    apply Sigma.ext h₁
    obtain ⟨⟨i,vi,hi⟩,hpi⟩ := i
    obtain ⟨⟨j,vj,hj⟩,hpj⟩ := j
    dsimp at h₁
    subst j
    apply heq_of_eq
    apply Subtype.ext
    funext k
    exact congrArg (fun v => (v.2 k).val) he
  simpa only [Fintype.card_prod,Fintype.card_fin,Fintype.card_fun,pow_succ',Nat.add_assoc] using
    Fintype.card_le_of_injective f hf

/-- A single polynomial bounds the combined absolute coefficient sum
when the reciprocal pole is within the count-window scale. -/
theorem emptyCount_absoluteSum_le {r : ℕ} (x : Configuration r) (t : ℝ)
    (u : Fin (r+2) → ℂ) {ξ γ ε : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (hb : x.b ≤ 2*x.a^2) (hε : 0 < ε)
    (hγ : (x.a:ℝ)^(-ε/2)/2 ≤ γ) (h : emptyCountPole x u ξ γ) :
    (Summable fun j => ‖emptyCountColorTerm x t u ξ j‖ + ‖emptyCountColorDerivativeTerm x t u ξ j‖) ∧
    (∑' j, (‖emptyCountColorTerm x t u ξ j‖ + ‖emptyCountColorDerivativeTerm x t u ξ j‖)) ≤
      (x.a:ℝ)^((4*(r+3)+4:ℕ)+ε/2)*exp (mixedColorPressure x t (fun k => ‖u k‖) ξ) := by
  let a : ℝ := x.a
  let p : ℕ := 4*(r+3)
  let K := mixedColorPressure x t (fun k => ‖u k‖) ξ
  let C := (Fintype.card (PositiveAlphabet r x.a) : ℝ) + Fintype.card (PositiveAlphabet r x.b)
  have ha : 2 ≤ a := by dsimp only [a]; exact_mod_cast x.a_ge_two
  have ha' : 1 ≤ a := by linarith only [ha]
  have hgap : 0 < γ := (half_pos (rpow_pos_of_pos x.a_pos _)).trans_le hγ
  have hb' : (x.b:ℝ) ≤ 2*a^2 := by dsimp only [a]; exact_mod_cast hb
  have hsize : (x.b:ℝ)+1 ≤ a^4 := by
    have h₀ : 4 ≤ a^2 := by nlinarith only [ha, sq_nonneg (a-2)]
    have h₁ := mul_nonneg (sub_nonneg.mpr h₀) (sq_nonneg a)
    nlinarith only [hb',h₀,h₁]
  have hbound (d : ℕ) (hd : d ≤ x.b) : (Fintype.card (PositiveAlphabet r d):ℝ) ≤ a^p := by
    have hd' : (d:ℝ)+1 ≤ a^4 :=
      (add_le_add_left (Nat.cast_le.mpr hd) 1).trans hsize
    dsimp only [p]
    rw [pow_mul]
    exact (by exact_mod_cast positiveAlphabet_card_le r d :
      (Fintype.card (PositiveAlphabet r d):ℝ) ≤ ((d:ℝ)+1)^(r+3)).trans
        (pow_le_pow_left₀ (by positivity) hd' _)
  have hC : C ≤ 2*a^p := by
    have hC' := add_le_add (hbound x.a x.a_le_b) (hbound x.b le_rfl)
    dsimp only [C]
    linarith only [hC']
  have hi : γ⁻¹ ≤ 2*a^(ε/2) := by
    have hi := inv_anti₀ (half_pos (rpow_pos_of_pos x.a_pos (-ε/2))) hγ
    change γ⁻¹ ≤ (a^(-ε/2)/2)⁻¹ at hi
    rw [show (-ε/2) = -(ε/2) by ring,rpow_neg (by positivity : 0 ≤ a),
      inv_div,div_inv_eq_mul] at hi
    exact hi
  have hA : 1 ≤ a^p * a^(ε/2) := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ ha') (one_le_rpow ha' (by positivity))
  have hpoly : 1+C/γ ≤ a^((p+4:ℕ)+ε/2) := by
    have hmul : C*γ⁻¹ ≤ (2*a^p)*(2*a^(ε/2)) := mul_le_mul hC hi (by positivity) (by positivity)
    have h16 : 5 ≤ a^4 :=
      (by norm_num : (5:ℝ) ≤ 2^4).trans (pow_le_pow_left₀ (by norm_num) ha _)
    rw [rpow_add (by positivity : 0 < a),rpow_natCast,pow_add,div_eq_mul_inv]
    have hbig := mul_le_mul_of_nonneg_right h16 (show 0 ≤ a^p*a^(ε/2) by positivity)
    linarith only [hA,hmul,hbig]
  obtain ⟨⟨hc,hc'⟩,hd,hd'⟩ := emptyCountColor_absoluteSummable x t u ξ γ ht.1 ht.2 hgap h.1 h.2
  refine ⟨hc.add hd,?_⟩
  rw [hc.tsum_add hd]
  calc
    _ ≤ exp K + exp K*(C/γ) := add_le_add hc' hd'
    _ = (1+C/γ)*exp K := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hpoly (exp_pos _).le

/-- The scale of the two signed Chernoff tilts and their quadratic cost. -/
theorem eventually_emptyCountTilt_bounds {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ a : ℝ in atTop, let τ := a^(-1/2-ε); let γ := a^(-ε/2)
      1 ≤ a ∧ exp τ ≤ 1+γ/2 ∧
      τ^2*(4*exp τ/γ)*a ≤ a^ε/4 := by
  have h₁ : Tendsto (fun a : ℝ => a^(-(1/2+ε/2))) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by positivity : 0 < 1/2+ε/2)
  have h₂ : Tendsto (fun a : ℝ => a^(-(5*ε/2))) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by positivity : 0 < 5*ε/2)
  filter_upwards [eventually_ge_atTop (1:ℝ),
      h₁.eventually (gt_mem_nhds (show (0:ℝ) < 1/4 by norm_num)),
      h₂.eventually (gt_mem_nhds (show (0:ℝ) < 1/32 by norm_num))] with a ha he₁ he₂
  dsimp only
  let τ := a^(-1/2-ε)
  let γ := a^(-ε/2)
  have ha₀ : 0 < a := by linarith only [ha]
  have hτ : 0 < τ := rpow_pos_of_pos ha₀ _
  have hγ : 0 < γ := rpow_pos_of_pos ha₀ _
  have hγ' : γ ≤ 1 := rpow_le_one_of_one_le_of_nonpos ha (by linarith)
  have heq : τ = a^(-(1/2+ε/2))*γ := by dsimp only [τ,γ]; rw [← rpow_add ha₀]; congr 1; ring
  have hs : τ ≤ γ/4 := by
    rw [heq]
    exact (mul_le_mul_of_nonneg_right he₁.le hγ.le).trans_eq (by ring)
  have hs₁ : τ ≤ 1/4 := by linarith only [hs,hγ']
  have he : exp τ ≤ (1-τ)⁻¹ := by
    have h := inv_anti₀ (show 0 < 1-τ by linarith only [hs₁])
      (show 1-τ ≤ exp (-τ) by linarith only [add_one_le_exp (-τ)])
    simpa only [exp_neg,inv_inv] using h
  have he' : exp τ ≤ 1+γ/2 := by
    refine he.trans ?_
    rw [← one_div,div_le_iff₀ (show 0 < 1-τ by linarith only [hs₁])]
    have hmul := mul_le_mul_of_nonneg_right hs (show 0 ≤ 1+γ/2 by positivity)
    nlinarith only [hmul,hγ.le,hγ',mul_nonneg hγ.le (sub_nonneg.mpr hγ')]
  refine ⟨ha,he',?_⟩
  have he₂' : a^(-(5*ε/2))*8 ≤ (1:ℝ)/4 := by linarith only [he₂.le]
  have hpow : τ^2/γ*a = a^(-(5*ε/2))*a^ε := by
    dsimp only [τ,γ]
    rw [← rpow_natCast,← rpow_mul ha₀.le,← rpow_sub ha₀]
    conv_lhs => arg 2; rw [← rpow_one a]
    rw [← rpow_add ha₀,← rpow_add ha₀]
    congr 1
    ring
  have h4 : 4*exp τ ≤ 8 := by linarith only [he',hγ']
  calc
    _ = (4*exp τ)*(τ^2/γ*a) := by ring
    _ ≤ 8*(τ^2/γ*a) := mul_le_mul_of_nonneg_right h4 (by positivity)
    _ = (a^(-(5*ε/2))*8)*a^ε := by rw [hpow]; ring
    _ ≤ a^ε/4 := (mul_le_mul_of_nonneg_right he₂' (by positivity)).trans_eq (by ring)

end
end Foulkes.FixedScale.Transition
