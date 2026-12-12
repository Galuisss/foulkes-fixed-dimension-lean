import Foulkes.Transition.EmptyTails.Window
import Foulkes.Transition.EmptyAngularKernel

namespace Foulkes.FixedScale.Transition

open Finset Real Set Filter CountCurve
open scoped BigOperators Classical
noncomputable section

/-- The true negative derivative restricted to the retained counts. -/
def negativeDerivativeKernelOn {r : ℕ} (x : Configuration r) (S : Finset ℕ) (t : ℝ)
    (u : Fin (r+2) → ℂ) : ℂ :=
  -(∑ j ∈ S,
    (axisMixInsertionValue x j t (u 0)*MvPolynomial.eval₂Hom Complex.ofRealHom u (mixedColorCoeff x j t)+
      axisMixValue x j t (u 0)*MvPolynomial.eval₂Hom Complex.ofRealHom u (mixedColorDerivative x j t)))

private theorem norm_log_one_sub_le_pole {z : ℂ} {γ : ℝ} (hγ : 0 < γ)
    (h : ‖z‖ ≤ 1-γ) : ‖Complex.log (1-z)‖ ≤ 2/γ := by
  have h₁ : ‖z‖ < 1 := h.trans_lt (by linarith)
  have hi : (1-‖z‖)⁻¹ ≤ γ⁻¹ := inv_anti₀ hγ (by linarith only [h])
  have h₂ : γ ≤ 1 := by linarith only [h,norm_nonneg z]
  have h₃ : 1 ≤ γ⁻¹ := (le_inv_comm₀ zero_lt_one hγ).2 (by simpa using h₂)
  have hl := Complex.norm_log_one_add_le (z:=-z) (by rwa [norm_neg])
  rw [← sub_eq_add_neg,norm_neg] at hl
  have hsq : ‖z‖^2 ≤ 1 :=
    (pow_le_pow_left₀ (norm_nonneg _) h₁.le 2).trans_eq (one_pow _)
  have hmul : ‖z‖^2*(1-‖z‖)⁻¹ ≤ γ⁻¹ :=
    (mul_le_mul hsq hi (by positivity) zero_le_one).trans_eq (one_mul _)
  rw [div_eq_mul_inv]
  linarith only [hl,h₁,hmul,h₃]

private theorem norm_axisSeriesLog_le_pole (q : ℂ) {γ : ℝ} (hγ : 0 < γ)
    (hq : ‖q‖ ≤ 1-γ) (d n : ℕ) :
    ‖axisSeriesLog q d n‖ ≤ 4*d/γ := by
  have h₁ : ‖q‖ ≤ 1 := hq.trans (by linarith)
  have H (k : ℕ) : ‖Complex.log (1-q^(k+1))‖ ≤ 2/γ := by
    refine norm_log_one_sub_le_pole hγ ?_
    rw [norm_pow,pow_succ]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) h₁)).trans hq
  rw [axisSeriesLog]
  calc
    _ ≤ ‖∑ i ∈ range d, Complex.log (1-q^(n+i+1))‖ +
        ‖∑ i ∈ range d, Complex.log (1-q^(i+1))‖ := norm_sub_le _ _
    _ ≤ (∑ _i ∈ range d, 2/γ) + ∑ _i ∈ range d, 2/γ :=
      add_le_add ((norm_sum_le _ _).trans (sum_le_sum fun i _ => H (n+i)))
        ((norm_sum_le _ _).trans (sum_le_sum fun i _ => H i))
    _ = _ := by simp [nsmul_eq_mul]; ring

/-- The zero-color logarithmic insertion is polynomially bounded uniformly
on the spatial contour and at every retained count. -/
theorem norm_axisInsertion_le_power {r : ℕ} (x : Configuration r) (q : ℂ)
    (hb : x.b ≤ 2*x.a^2) {P : ℝ} (hp : (x.a:ℝ)^(-P) ≤ 1-‖q‖) (j : ℕ) :
    ‖axisSeriesLog q x.b (x.a-j)-axisSeriesLog q x.a (x.b-j)‖ ≤ (x.a:ℝ)^(P+6) := by
  let a : ℝ := x.a
  have ha : 2 ≤ a := by dsimp only [a]; exact_mod_cast x.a_ge_two
  have ha₀ : 0 < a := x.a_pos
  have hb' : (x.b:ℝ) ≤ 2*a^2 := by dsimp only [a]; exact_mod_cast hb
  have hA : a ≤ a^2 := by nlinarith only [ha,sq_nonneg (a-1)]
  have hP : 0 < a^(-P) := rpow_pos_of_pos ha₀ _
  have hBa : 4*(x.b:ℝ)+4*a ≤ 12*a^2 := by linarith only [hb',hA]
  have h12 : (12:ℝ) ≤ a^4 :=
    (by norm_num : (12:ℝ) ≤ 2^4).trans (pow_le_pow_left₀ (by norm_num) ha 4)
  have hq : ‖q‖ ≤ 1-a^(-P) := by dsimp only [a]; linarith only [hp]
  calc
    _ ≤ 4*(x.b:ℝ)/a^(-P)+4*a/a^(-P) := (norm_sub_le _ _).trans
      (add_le_add (norm_axisSeriesLog_le_pole q hP hq _ _)
        (norm_axisSeriesLog_le_pole q hP hq _ _))
    _ ≤ 12*a^2/a^(-P) := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right hBa hP.le
    _ ≤ a^4*a^2*a^P := by
      rw [rpow_neg ha₀.le,div_inv_eq_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h12 (sq_nonneg _))
        (rpow_nonneg ha₀.le _)
    _ = a^(P+6) := by
      rw [← pow_add,← rpow_natCast,← rpow_add ha₀]
      congr 1
      norm_num
      ring

private theorem norm_trueCountTerm_le {r : ℕ} (x : Configuration r) (u : Fin (r+2) → ℂ)
    {v t s P : ℝ} (hv : v < 0) (hu : ‖u 0‖ = Real.exp v) (ht : t ∈ Icc (0:ℝ) 1)
    (hsa : s < (x.a:ℝ)+1) (hsb : s < (x.b:ℝ)+1)
    (hb : x.b ≤ 2*x.a^2) (hp : (x.a:ℝ)^(-P) ≤ 1-Real.exp v)
    (j : ℕ) (hja : j ≤ x.a) (hjb : j ≤ x.b) :
    let ξ := interpolatedCountTilt x.a x.b v t s
    let L := mixedAxisPressure x v t s
    ‖axisMixInsertionValue x j t (u 0)*MvPolynomial.eval₂Hom Complex.ofRealHom u (mixedColorCoeff x j t)+
        axisMixValue x j t (u 0)*MvPolynomial.eval₂Hom Complex.ofRealHom u (mixedColorDerivative x j t)‖ ≤
      (x.a:ℝ)^(P+6)*Real.exp (L-s*ξ)*
        (‖emptyCountColorTerm x t u ξ j‖ + ‖emptyCountColorDerivativeTerm x t u ξ j‖) := by
  dsimp only
  let ξ := interpolatedCountTilt x.a x.b v t s
  let L := mixedAxisPressure x v t s
  let A := axisMixValue x j t (u 0)
  let B := axisSeriesLog (u 0) x.b (x.a-j)-axisSeriesLog (u 0) x.a (x.b-j)
  let c := MvPolynomial.eval₂Hom Complex.ofRealHom u (mixedColorCoeff x j t)
  let d := MvPolynomial.eval₂Hom Complex.ofRealHom u (mixedColorDerivative x j t)
  let U := (x.a:ℝ)^(P+6)
  have ha : 1 ≤ (x.a:ℝ) := by exact_mod_cast (show 1 ≤ x.a from (by decide : 1 ≤ 2).trans x.a_ge_two)
  have hP : 0 ≤ P := by
    by_contra! h
    have hA : 1 ≤ (x.a:ℝ)^(-P) := one_le_rpow ha (by linarith)
    linarith only [hA,hp,exp_pos v]
  have hU : 1 ≤ U := Real.one_le_rpow ha (by positivity)
  have hB : ‖B‖ ≤ U := norm_axisInsertion_le_power x (u 0) hb (by rwa [hu]) j
  have hA := norm_axisMixValue_le_tangent x hv ht.1 ht.2 hsa hsb hu j hja hjb
  have hA' : ‖A‖ ≤ Real.exp (L-s*ξ)*Real.exp (ξ*j) := by
    rw [← Real.exp_add]
    exact hA.trans_eq (congrArg Real.exp (by change L+((j:ℝ)-s)*ξ = _; ring))
  have hc : ‖emptyCountColorTerm x t u ξ j‖ = Real.exp (ξ*j)*‖c‖ := by
    simp only [emptyCountColorTerm,c,norm_mul,norm_pow,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),← Real.exp_nat_mul]
    rw [mul_comm (j:ℝ)]
  have hd : ‖emptyCountColorDerivativeTerm x t u ξ j‖ = Real.exp (ξ*j)*‖d‖ := by
    simp only [emptyCountColorDerivativeTerm,d,norm_mul,norm_pow,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),← Real.exp_nat_mul]
    rw [mul_comm (j:ℝ)]
  change ‖A*B*c+A*d‖ ≤ U*Real.exp (L-s*ξ)*
    (‖emptyCountColorTerm x t u ξ j‖+‖emptyCountColorDerivativeTerm x t u ξ j‖)
  rw [hc,hd]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul]
  calc
    _ ≤ (Real.exp (L-s*ξ)*Real.exp (ξ*j))*U*‖c‖ +
          (Real.exp (L-s*ξ)*Real.exp (ξ*j))*U*‖d‖ := by
      refine add_le_add (mul_le_mul_of_nonneg_right
        (mul_le_mul hA' hB (norm_nonneg _) (by positivity)) (norm_nonneg _)) ?_
      exact mul_le_mul_of_nonneg_right
        (hA'.trans (le_mul_of_one_le_right (by positivity) hU)) (norm_nonneg _)
    _ = _ := by ring

theorem emptyCountCutoff_le (a : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) : emptyCountCutoff a δ ≤ a := by
  unfold emptyCountCutoff
  have h : (1-δ)*(a:ℝ) ≤ a := mul_le_of_le_one_left (Nat.cast_nonneg _) (by linarith)
  simpa only [Nat.floor_natCast] using Nat.floor_mono h

/-- Removing the counts outside the Taylor window from the actual finite
negative derivative incurs an arbitrary inverse-power relative error. -/
theorem norm_negativeDerivativeKernel_sub_window_le (r : ℕ) {δ ε P : ℝ}
    (hδ : 0 < δ) (hε : 0 < ε) (hε' : ε < 1/16) (N : ℝ) :
    ∀ᶠ a : ℝ in atTop, ∀ (x : Configuration r) (t : ℝ) (u : Fin (r+2) → ℂ) (v s : ℝ),
      (x.a:ℝ) = a → x.b ≤ 2*x.a^2 → t ∈ Icc (0:ℝ) 1 → s ≤ (1-2*δ)*a →
      ‖u 0‖ = Real.exp v → a^(-P) ≤ 1-Real.exp v →
      let ξ := interpolatedCountTilt x.a x.b v t s
      interpolatedCountMean x.a x.b (fun k => ‖u k‖) t ξ = s →
      emptyCountPole x u ξ (a^(-ε/2)) →
      let L := mixedAxisPressure x v t s
      let K := mixedColorPressure x t (fun k => ‖u k‖) ξ
      ‖negativeDerivativeKernel x (emptyCountCutoff x.a δ) t u -
          negativeDerivativeKernelOn x (emptyCountWindow x.a δ ε s) t u‖ ≤ a^(-N)*Real.exp (L+K-s*ξ) := by
  filter_upwards [emptyCount_centeredMoment_tail r hδ hε hε' (N+(P+6)) 0] with a ha
  intro x t u v s hx hb ht hs hu hp
  dsimp only
  intro hstat hPole
  let ξ := interpolatedCountTilt x.a x.b v t s
  let L := mixedAxisPressure x v t s
  let K := mixedColorPressure x t (fun k => ‖u k‖) ξ
  let J := emptyCountCutoff x.a δ
  let T := emptyCountWindow x.a δ ε s
  let S := range (J+1) \ T
  let F (j : ℕ) :=
    axisMixInsertionValue x j t (u 0)*MvPolynomial.eval₂Hom Complex.ofRealHom u (mixedColorCoeff x j t)+
      axisMixValue x j t (u 0)*MvPolynomial.eval₂Hom Complex.ofRealHom u (mixedColorDerivative x j t)
  let f (j : ℕ) := ‖emptyCountColorTerm x t u ξ j‖+‖emptyCountColorDerivativeTerm x t u ξ j‖
  have ha₀ : 0 < a := hx ▸ x.a_pos
  have hv : v < 0 :=
    Real.exp_lt_one_iff.mp (by linarith only [hp,Real.rpow_pos_of_pos ha₀ (-P)])
  have hsa : s < (x.a:ℝ)+1 := by
    rw [hx]
    have hmul := mul_pos hδ ha₀
    linarith only [hs,hmul]
  have hsb : s < (x.b:ℝ)+1 := hsa.trans_le
    (add_le_add_left (Nat.cast_le.mpr x.a_le_b) 1)
  have hJ : J ≤ x.a := emptyCountCutoff_le x.a hδ.le
  have hT : T ⊆ range (J+1) := filter_subset _ _
  have hCut : negativeDerivativeKernel x J t u-negativeDerivativeKernelOn x T t u =
      -(∑ j ∈ S, F j) := by
    change -(∑ j ∈ range (J+1), F j) - -(∑ j ∈ T, F j) = -(∑ j ∈ S, F j)
    have he : (∑ j ∈ S, F j)+(∑ j ∈ T, F j) = ∑ j ∈ range (J+1), F j :=
      sum_sdiff hT
    rw [← he]
    ring
  obtain ⟨⟨hc,hd⟩, htail⟩ := ha x t u ξ s hx hb ht hs hstat hPole
  simp only [pow_zero,one_mul] at hc hd htail
  have hf : Summable (fun j : {j // j ∉ T} => f j.val) := (hc.add hd).subtype _
  have hSum : (∑ j ∈ S, f j) ≤ ∑' j : {j // j ∉ T}, f j.val := by
    let S' := S.subtype (· ∉ T)
    have he : (∑ j ∈ S', f j.val) = ∑ j ∈ S, f j := by
      dsimp only [S']
      rw [sum_subtype_eq_sum_filter,filter_true_of_mem (fun _ h => (mem_sdiff.mp h).2)]
    rw [← he]
    exact hf.sum_le_tsum _ (fun j _ => add_nonneg (norm_nonneg _) (norm_nonneg _))
  rw [hCut,norm_neg]
  calc
    _ ≤ ∑ j ∈ S, ‖F j‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ S, (a^(P+6)*Real.exp (L-s*ξ)*f j) := by
      apply sum_le_sum
      intro j hj
      have hja := (Nat.lt_succ_iff.mp (mem_range.mp (mem_sdiff.mp hj).1)).trans hJ
      simpa only [hx,F,f,ξ,L] using norm_trueCountTerm_le x u hv hu ht hsa hsb hb
        (by rwa [hx]) j hja (hja.trans x.a_le_b)
    _ = a^(P+6)*Real.exp (L-s*ξ)*(∑ j ∈ S, f j) := by rw [mul_sum]
    _ ≤ a^(P+6)*Real.exp (L-s*ξ)*(a^(-(N+(P+6)))*Real.exp K) :=
      mul_le_mul_of_nonneg_left (hSum.trans htail) (by positivity)
    _ = _ := by
      change _ = a^(-N)*Real.exp (L+K-s*ξ)
      rw [show L+K-s*ξ = (L-s*ξ)+K by ring,Real.exp_add,
        show a^(P+6)*Real.exp (L-s*ξ)*(a^(-(N+(P+6)))*Real.exp K) =
          (a^(P+6)*a^(-(N+(P+6))))*(Real.exp (L-s*ξ)*Real.exp K) by ring,← Real.rpow_add ha₀]
      congr 2
      ring

end
end Foulkes.FixedScale.Transition
