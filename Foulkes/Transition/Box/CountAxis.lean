import Foulkes.Transition.Box.CountVariance

namespace Foulkes.FixedScale.Transition.Box
open Finset Real Filter Topology Foulkes.Finite
open scoped Classical
noncomputable section

variable {r d : ℕ}

def axisAtom (i : Fin (r+2)) (j : ℕ) (hj : j ≤ d) : Atom r d :=
  Rectangle.complete (Rectangle.translation i j) (by rwa [Rectangle.sum_translation])

theorem axisAtom_count (i l : Fin (r+2)) (j : ℕ) (hj : j ≤ d) :
    (axisAtom i j hj).val l.succ = Rectangle.translation i j l := rfl

theorem axisAtom_log (i : Fin (r+2)) (j : ℕ) (hj : j ≤ d)
    (u : ℝ) (v : Fin (r+3) → ℝ) (hφ : v 0 = 0) :
    affineColorLog (axisAtom i j hj) u v = u+(j:ℝ)*v i.succ := by
  rw [Rectangle.affine_of_succ _ _ _ hφ]
  simp only [axisAtom_count,Rectangle.translation,Nat.cast_ite,Nat.cast_zero,ite_mul,zero_mul,
    sum_ite_eq',mem_univ,ite_true]

theorem axisAtom_nonSingleton (i : Fin (r+2)) {j : ℕ} (hj : j ≤ d) (h₂ : 2 ≤ j) :
    axisAtom i j hj ∈ nonSingletonAtoms r d := by
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  simpa only [axisAtom_count,Rectangle.sum_translation] using h₂

def axisVarianceRate (C ξ₀ : ℝ) := exp (-(1+2*C)*ξ₀)/(2*(1+2*C)^2)

theorem axisVarianceRate_pos {C ξ₀ : ℝ} (hC : 0 ≤ C) : 0 < axisVarianceRate C ξ₀ := by
  unfold axisVarianceRate
  positivity

theorem countVariance_axis_lower {S : Finset (Atom r d)} {v : Fin (r+3) → ℝ}
    {A ξ C ξ₀ : ℝ} (hA : 0 < A) (hξ : 0 < ξ) (hξ₀ : ξ ≤ ξ₀) (hC : 0 ≤ C)
    (hv₀ : v 0 = 0) (i : Fin (r+2)) (hvi : -(C/A) ≤ v i.succ) (hvi₀ : v i.succ ≤ 0)
    (m : ℕ) (hlo : A*ξ/2 ≤ (m:ℝ)) (hhi : (m:ℝ) ≤ A*ξ) (hd : 2*m ≤ d)
    (hS : ∀ j (hj : j ∈ Ico m (2*m)), axisAtom i j (((mem_Ico.mp hj).2.le).trans hd) ∈ S) :
    axisVarianceRate C ξ₀ * (A/ξ) ≤ countVariance S (-ξ) v := by
  let J := Ico m (2*m)
  let f (j : J) : Atom r d := axisAtom i j.val (((mem_Ico.mp j.2).2.le).trans hd)
  let g := 1+2*C
  let p₀ := exp (-g*ξ₀)
  have hg : 0 < g := by unfold g; positivity
  have hp₀ : 0 < p₀ := exp_pos _
  have hf : Function.Injective f := by
    intro j j' h
    have hh := congrArg (fun α : Atom r d => α.val i.succ) h
    apply Subtype.ext
    simpa only [f,axisAtom_count,Rectangle.translation,ite_true] using hh
  have hsubset : univ.image f ⊆ S := by
    intro α hα
    obtain ⟨j,_,rfl⟩ := mem_image.mp hα
    exact hS j.val j.2
  have hterm (j : J) : p₀/(g*ξ)^2 ≤ binaryCurvature (affineColorLog (f j) (-ξ) v) := by
    let a := affineColorLog (f j) (-ξ) v
    have ha : a = -ξ+(j.val:ℝ)*v i.succ := axisAtom_log i _ _ _ _ hv₀
    have hj : (j.val:ℝ) ≤ (2:ℝ)*m := by exact_mod_cast (mem_Ico.mp j.2).2.le
    have hj' : (j.val:ℝ) ≤ 2*(A*ξ) := hj.trans (mul_le_mul_of_nonneg_left hhi (by norm_num))
    have hs₁ := mul_le_mul_of_nonneg_left hvi (Nat.cast_nonneg (α:=ℝ) j.val)
    have hsign : -(C/A) ≤ 0 := neg_nonpos.mpr (div_nonneg hC hA.le)
    have hs₂ := mul_le_mul_of_nonpos_right hj' hsign
    have hn : (2*(A*ξ)) * -(C/A) = -2*C*ξ := by field_simp
    have hl : -g*ξ ≤ a := by
      unfold g
      linarith only [ha,hs₁,hs₂,hn]
    have hn' : a < 0 := by
      rw [ha]
      exact add_neg_of_neg_of_nonpos (neg_neg_of_pos hξ)
        (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hvi₀)
    have hple : p₀ ≤ exp a := exp_le_exp.mpr
      ((mul_le_mul_of_nonpos_left hξ₀ (neg_nonpos.mpr hg.le)).trans hl)
    have hgap : 0 < 1-exp a := sub_pos.mpr (exp_lt_one_iff.mpr hn')
    have hupper : 1-exp a ≤ g*ξ := by linarith only [add_one_le_exp a,hl]
    exact div_le_div₀ (exp_pos _).le hple (sq_pos_of_pos hgap) (pow_le_pow_left₀ hgap.le hupper _)
  have hs := sum_le_sum (s:=univ) (fun j _ => hterm j)
  have hsum : ∑ α ∈ univ.image f, binaryCurvature (affineColorLog α (-ξ) v) =
      ∑ j, binaryCurvature (affineColorLog (f j) (-ξ) v) := sum_image hf.injOn
  rw [sum_const,card_univ,nsmul_eq_mul,← hsum] at hs
  have hJ : Fintype.card J = m := by
    rw [Fintype.card_coe,Nat.card_Ico]
    omega
  rw [hJ] at hs
  have hsub := sum_le_sum_of_subset_of_nonneg
    (f:=fun α : Atom r d => binaryCurvature (affineColorLog α (-ξ) v)) hsubset
      (fun α _ _ => binaryCurvature_nonneg _)
  exact ((mul_le_mul_of_nonneg_right hlo (div_nonneg hp₀.le (sq_nonneg _))).trans
    (hs.trans hsub)).trans_eq' (by unfold axisVarianceRate p₀ g; field_simp)

theorem countPole_ge_ratio {ξ : ℝ} (hξ : 0 < ξ) : ξ/(1+ξ) ≤ countPole (-ξ) := by
  have hp : 0 < 1+ξ := by positivity
  have he := add_one_le_exp ξ
  have hh : exp (-ξ) ≤ (1+ξ)⁻¹ := by
    rw [exp_neg]
    exact inv_anti₀ hp (by linarith only [he])
  unfold countPole
  refine (le_of_eq ?_).trans (sub_le_sub_left hh _)
  field_simp
  ring

theorem variance_pole_tendsto {A ξ V : ℕ → ℝ} {ξ₀ c : ℝ} (hξ₀ : 0 < ξ₀) (hc : 0 < c)
    (hA : Tendsto (fun n => A n*ξ n) atTop atTop)
    (h : ∀ᶠ n in atTop, 0 < A n ∧ 0 < ξ n ∧ ξ n ≤ ξ₀ ∧ c*(A n/ξ n) ≤ V n) :
    Tendsto (fun n => V n*(countPole (-ξ n))^2) atTop atTop := by
  have hbase := hA.const_mul_atTop (show 0 < c/(1+ξ₀)^2 by positivity)
  refine tendsto_atTop_mono' atTop ?_ hbase
  filter_upwards [h] with n hn
  have hξ := hn.2.1
  have hlow : ξ n/(1+ξ₀) ≤ countPole (-ξ n) :=
    (div_le_div_of_nonneg_left hξ.le (show 0 < 1+ξ n by positivity)
      (add_le_add le_rfl hn.2.2.1)).trans (countPole_ge_ratio hξ)
  have hV := mul_nonneg hc.le (div_nonneg hn.1.le hξ.le)
  have hsq := pow_le_pow_left₀ (div_nonneg hξ.le (by positivity)) hlow 2
  calc
    _ = c*(A n/ξ n)*(ξ n/(1+ξ₀))^2 := by field_simp
    _ ≤ _ := mul_le_mul hn.2.2.2 hsq (sq_nonneg _) (hV.trans hn.2.2.2)

end
end Foulkes.FixedScale.Transition.Box
