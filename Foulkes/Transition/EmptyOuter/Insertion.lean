import Foulkes.Transition.CountColorBox
import Foulkes.Transition.EmptyLocal.Actual

namespace Foulkes.FixedScale.Transition.EmptyOuter

open Finset Real Spatial Foulkes.Finite EmptyLocal
open scoped Classical
noncomputable section

variable {r d : ℕ}

theorem norm_mixedPoint (ν φ : Fin (r+2) → ℝ) (i : Fin (r+2)) :
    ‖mixedPoint ν φ i‖ = exp (ν i) := by
  rw [mixedPoint,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _),Complex.norm_exp]
  simp

private theorem norm_log_one_sub_le_width {z : ℂ} {v : ℝ} (hv : v < 0) (hz : ‖z‖ ≤ exp v) :
    ‖Complex.log (1-z)‖ ≤ 2*(1-exp v)⁻¹ := by
  have hv' := exp_lt_one_iff.mpr hv
  have hz' := hz.trans_lt hv'
  have he := Complex.norm_log_one_add_le (z:=-z) (by simpa only [norm_neg] using hz')
  rw [← sub_eq_add_neg,norm_neg] at he
  have hI := inv_anti₀ (sub_pos.mpr hv') (sub_le_sub_left hz 1)
  have h₁ : 1 ≤ (1-exp v)⁻¹ := (one_le_inv₀ (sub_pos.mpr hv')).mpr (sub_le_self _ (exp_pos _).le)
  have hP := pow_le_pow_left₀ (norm_nonneg z) hz'.le 2
  rw [one_pow] at hP
  have h₂ := mul_le_mul hP hI (inv_nonneg.mpr (sub_pos.mpr hz').le) zero_le_one
  linarith only [he,hz',h₁,h₂]

private theorem axis_numerator_bound {p : ℂ} {P : ℝ} (hp : p.re < 0)
    (hP : (1-exp p.re)⁻¹ ≤ P) (d n j : ℕ) (hj : j ≤ n) :
    ‖axisNumeratorAt p d n j 0‖ ≤ (d:ℝ)*(2*P) := by
  unfold axisNumeratorAt
  refine (norm_sum_le _ _).trans ((sum_le_sum (g:=fun _ => 2*P) (fun i _ => ?_)).trans_eq ?_)
  · have h := numeratorAtom_norm_le p n i j 0 0 (by simp)
    have he : exp (p.re*((n:ℝ)-j+1)+‖p‖*0) ≤ exp p.re := by
      apply exp_le_exp.mpr
      have hc : (j:ℝ) ≤ n := Nat.cast_le.mpr hj
      have ht := mul_le_mul_of_nonpos_left (show (1:ℝ) ≤ (n:ℝ)-j+1 by linarith only [hc]) hp.le
      simpa only [mul_zero,add_zero,mul_one] using ht
    have hs := pow_le_one₀ (exp_pos p.re).le (exp_le_one_iff.mpr hp.le) (n:=i)
    have hn := h.trans ((mul_le_mul he hs (pow_nonneg (exp_pos _).le _) (exp_pos _).le).trans_eq (mul_one _))
    exact (norm_log_one_sub_le_width hp hn).trans (mul_le_mul_of_nonneg_left hP (by norm_num))
  · simp

private theorem positive_card_le (r d : ℕ) : Fintype.card (PositiveAlphabet r d) ≤ (d+1)^(r+3) := by
  let f (a : Box.Atom r d) (i : Fin (r+3)) : Fin (d+1) :=
    ⟨a.val i,Nat.lt_succ_of_le (by
      have hh := single_le_sum (f:=a.val) (s:=univ) (fun _ _ => Nat.zero_le _) (mem_univ i)
      exact hh.trans_eq (mem_piAntidiag.mp a.property).1)⟩
  have hf : Function.Injective f := by
    intro a b h
    apply Subtype.ext
    funext i
    exact congrArg Fin.val (congrFun h i)
  let G := positiveAlphabetEquivBox r d
  have h₀ := Fintype.card_le_of_injective (f ∘ Subtype.val ∘ G.symm)
    (hf.comp (Subtype.val_injective.comp G.symm.injective))
  simpa only [Fintype.card_fun,Fintype.card_fin] using h₀

private theorem color_pressure_bound (ν φ : Fin (r+2) → ℝ)
    (hν : ∀ i, ν i < 0) {z : ℂ} (hz : ‖z‖ ≤ 1)
    {P : ℝ} (hP₀ : 0 ≤ P) (hP : ∀ i, width ν i ≤ P) :
    ‖complexPositiveCountPressure d (mixedPoint ν φ) z‖ ≤ ((d:ℝ)+1)^(r+3)*(2*P) := by
  unfold complexPositiveCountPressure
  refine (norm_sum_le _ _).trans ((sum_le_sum (g:=fun _ => 2*P) (fun a _ => ?_)).trans ?_)
  · obtain ⟨i,hi⟩ := a.property
    have hN : ‖z*positiveWeight (mixedPoint ν φ) a‖ ≤ exp (ν i.succ) := by
      simp only [norm_mul,positiveWeight,norm_prod,norm_pow,norm_mixedPoint]
      have hp (k : Fin (r+2)) : exp (ν k)^a.val.2.val k ≤ 1 :=
        pow_le_one₀ (exp_pos _).le (exp_le_one_iff.mpr (hν k).le)
      rw [← mul_prod_erase _ _ (mem_univ i.succ)]
      have h₁ : ‖z‖* (exp (ν i.succ)^a.val.2.val i.succ * ∏ k ∈ univ.erase i.succ, exp (ν k)^a.val.2.val k)
          ≤ exp (ν i.succ)^a.val.2.val i.succ := by
        calc
          _ ≤ _ * (exp (ν i.succ)^a.val.2.val i.succ*1) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (prod_le_one₀ (fun k _ => by positivity) (fun k _ => hp k))
              (by positivity)) (norm_nonneg _)
          _ ≤ _ := by rw [mul_one]; exact mul_le_of_le_one_left (by positivity) hz
      exact h₁.trans (by
        simpa only [pow_one] using pow_le_pow_of_le_one (exp_pos _).le
          (exp_le_one_iff.mpr (hν i.succ).le) (show 1 ≤ a.val.2.val i.succ from hi))
    rw [norm_neg]
    exact (norm_log_one_sub_le_width (hν i.succ) hN).trans (mul_le_mul_of_nonneg_left (hP i.succ) (by norm_num))
  · rw [sum_const,card_univ,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast positive_card_le r d) (by positivity)

/-- An all-phase bound for the finite logarithmic insertion. -/
theorem insertion_bound (q : Configuration r) (ν φ : Fin (r+2) → ℝ)
    (hν : ∀ i, ν i < 0) {z : ℂ} (hz : ‖z‖ ≤ 1)
    {P : ℝ} (hP : ∀ i, width ν i ≤ P) {j : ℕ} (hj : j ≤ q.a) :
    ‖complexCountInsertion q.a q.b ((ν 0:ℂ)+Complex.I*(φ 0:ℂ)) (mixedPoint ν φ) z j 0‖ ≤
      (12*P)*((q.b:ℝ)+1)^(r+3) := by
  let p : ℂ := (ν 0:ℂ)+Complex.I*(φ 0:ℂ)
  have hp : p.re = ν 0 := by simp [p,Complex.mul_re]
  have hP₀ : 0 ≤ P := (zero_le_one.trans (width_ge hν 0)).trans (hP 0)
  have A (d n j : ℕ) (hj : j ≤ n) : ‖axisNumeratorAt p d n j 0‖ ≤ (d:ℝ)*(2*P) :=
    axis_numerator_bound (hp.symm ▸ hν 0) (hp.symm ▸ hP 0) d n j hj
  have hA := (norm_sub_le _ _).trans (add_le_add (A q.a q.b j (hj.trans q.a_le_b)) (A q.a 0 0 le_rfl))
  have hB := (norm_sub_le _ _).trans (add_le_add (A q.b q.a j hj) (A q.b 0 0 le_rfl))
  have hC := color_pressure_bound (d:=q.a) ν φ hν hz hP₀ hP
  have hD := color_pressure_bound (d:=q.b) ν φ hν hz hP₀ hP
  have hab : (q.a:ℝ) ≤ q.b := Nat.cast_le.mpr q.a_le_b
  have hb : (q.b:ℝ) ≤ ((q.b:ℝ)+1)^(r+3) := by
    refine (le_add_of_nonneg_right zero_le_one).trans ?_
    simpa only [pow_one] using pow_le_pow_right₀
      (le_add_of_nonneg_left (Nat.cast_nonneg (α:=ℝ) q.b)) (show 1 ≤ r+3 by omega)
  have hpw := pow_le_pow_left₀ (by positivity : 0 ≤ (q.a:ℝ)+1) (add_le_add_left hab 1) (r+3)
  unfold complexCountInsertion
  change ‖axisLogComplex p q.a q.b j 0-axisLogComplex p q.b q.a j 0 -
    (complexPositiveCountPressure q.b (mixedPoint ν φ) z-complexPositiveCountPressure q.a (mixedPoint ν φ) z)‖ ≤ _
  unfold axisLogComplex
  simp only [← Nat.cast_zero (R:=ℝ)]
  refine ((norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add hA hB))
    ((norm_sub_le _ _).trans (add_le_add hD hC)))).trans ?_
  nlinarith only [mul_le_mul_of_nonneg_right (hab.trans hb) hP₀,
    mul_le_mul_of_nonneg_right hb hP₀,mul_le_mul_of_nonneg_right hpw hP₀]

end
end Foulkes.FixedScale.Transition.EmptyOuter
