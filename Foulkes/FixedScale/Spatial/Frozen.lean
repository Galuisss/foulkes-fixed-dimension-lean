import Foulkes.FixedScale.Spatial.Symmetrize
import Foulkes.FixedScale.Diagonal.Poisson

namespace Foulkes.FixedScale.Spatial
open Finset Real Filter Topology Saddle Transition
open LargeBox (Phases jump)
open LargeBox.Saddle (chord chord_zero norm_chord chord_bound)
open scoped Classical
noncomputable section
variable {r : ℕ} {s : ℕ → Sample r} {B : Finset (Fin (r+2))} {L : Fin (r+2) → ℕ}
    {i j : Fin (r+2)} {M : ℝ} {joint : Bool}

open Diagonal Sample

def endRatio (B : Finset (Fin (r+2))) (L : Fin (r+2) → ℕ) (i j : Fin (r+2)) :=
  if i ∈ B then ((L j:ℝ)+1)/((L i:ℝ)+1) else 0

theorem Profile.endRatio_lt (h : Profile s B L) (hr : Regime s M) (hij : i < j) :
    endRatio B L i j < 1 := by
  unfold endRatio
  split_ifs with hi
  · apply (div_lt_one (by positivity)).mpr
    exact add_lt_add_left (Nat.cast_lt.mpr (h.strict hr hi (h.last hr hi hij.le) hij)) _
  exact zero_lt_one

theorem Profile.ratio_limit (h : Profile s B L) (hr : Regime s M) (hj : j ∈ B) (i) :
    Tendsto (fun t => exp ((s t).z.v j)/exp ((s t).z.v i)) atTop (𝓝 (endRatio B L i j)) := by
  unfold endRatio
  split_ifs with hi
  · exact h.radius_ratio hr hi hj
  exact h.cross_zero hr hi hj

def pointRatio (L : Fin (r+2) → ℕ) (v : Phases r) (i j : Fin (r+2)) :=
  (poissonPoint (L i) (v i.succ)-poissonPoint (L j) (v j.succ)) /
    ((poissonEta (L i):ℂ)-(poissonEta (L j):ℂ))

def Sample.tailPair (x : Sample r) (B : Finset (Fin (r+2))) (φ : Fin (r+2) → ℝ)
    (i j : Fin (r+2)) : ℂ :=
  let R := exp (x.z.v j)/exp (x.z.v i)
  (chord (kept B φ i) - R*chord (kept B φ j))/(1-(R:ℂ))

theorem Sample.tailPair_one (x : Sample r) (φ : Fin (r+2) → ℝ) (hij : i < j)
    (hi : i ∉ B) (hj : j ∉ B) : x.tailPair B φ i j = 1 := by
  have ht := (div_lt_one (exp_pos _)).mpr (exp_lt_exp.mpr (x.z.strict hij))
  have he : (1:ℂ)-((exp (x.z.v j)/exp (x.z.v i):ℝ):ℂ) ≠ 0 := sub_ne_zero.mpr
    (by exact_mod_cast ht.ne')
  simp only [tailPair,kept,blank,mem_compl,hi,hj,not_false_eq_true,ite_true,chord_zero,
    mul_one,div_self he]

theorem Sample.tail_prod (x : Sample r) (joint : Bool) (B : Finset (Fin (r+2)))
    (φ : Fin (r+2) → ℝ) :
    x.inversionWeylRatio joint (kept B φ) =
      ∏ e ∈ edges r joint, x.tailPair B φ e.1 e.2 := by
  rw [inversionWeylRatio,← edges_prod,← edges_prod,Complex.ofReal_prod,← prod_div_distrib]
  apply prod_congr rfl
  rintro ⟨i,j⟩ _
  have hn := Complex.ofReal_ne_zero.mpr (exp_pos (x.z.v i)).ne'
  simp only [tailPair,inversionPoint,inversionRadius,Complex.ofReal_sub,Complex.ofReal_div]
  conv_rhs => rw [← mul_div_mul_left _ _ hn,mul_sub,mul_sub,mul_one,← mul_assoc,mul_div_cancel₀ _ hn]
  rfl

theorem Profile.tailPair_limit (h : Profile s B L) (hr : Regime s M) (joint : Bool)
    (v : Phases r) (hij : i < j) :
    Tendsto (fun t => (s t).tailPair B ((s t).phi joint v) i j) atTop
      (𝓝 (if i ∈ B then pointRatio L v i j else 1)) := by
  by_cases hj : j ∈ B
  · have hf (k : Fin (r+2)) : Tendsto (fun t => chord (kept B ((s t).phi joint v) k)) atTop
        (𝓝 (if k ∈ B then chord (tailPhase L v k) else 1)) := by
      by_cases hk : k ∈ B
      · simp only [kept,blank,mem_compl,hk,not_true_eq_false,ite_false,ite_true]
        have hc : Continuous chord := by unfold chord;fun_prop
        exact (hc.tendsto _).comp (h.phi_limit joint hr v hk)
      · simp [kept,blank,hk]
    have ht := (Complex.continuous_ofReal.tendsto _).comp (h.ratio_limit hr hj i)
    have he : (1:ℂ)-endRatio B L i j ≠ 0 :=
      sub_ne_zero.mpr (by exact_mod_cast (h.endRatio_lt hr hij).ne')
    have hh := ((hf i).sub (ht.mul (hf j))).div ((tendsto_const_nhds (x:=(1:ℂ))).sub ht) he
    simp only [Function.comp_def,hj,ite_true] at hh
    unfold tailPair
    convert hh using 2
    unfold endRatio
    by_cases hi : i ∈ B
    · simp only [hi,ite_true,Complex.ofReal_div]
      have hn := Complex.ofReal_ne_zero.mpr (poissonEta_pos (L i)).ne'
      symm
      unfold poissonEta at hn
      rw [← mul_div_mul_left _ _ hn,mul_sub,mul_sub,mul_one,← mul_assoc,mul_div_cancel₀ _ hn]
      rfl
    simp [hi]
  have hi : i ∉ B := fun hi => hj (h.last hr hi hij.le)
  rw [ite_eq_right hi]
  exact tendsto_const_nhds.congr fun t => ((s t).tailPair_one _ hij hi hj).symm

def tailCost (B : Finset (Fin (r+2))) (L : Fin (r+2) → ℕ) (i j : Fin (r+2)) :=
  1+4/(1-endRatio B L i j)

theorem Profile.tailPair_bound (h : Profile s B L) (hr : Regime s M) (hij : i < j) :
    ∀ᶠ t in atTop, ∀ φ, ‖(s t).tailPair B φ i j‖ ≤ tailCost B L i j := by
  have hu := h.endRatio_lt hr hij
  by_cases hj : j ∈ B
  · filter_upwards [(h.ratio_limit hr hj i).eventually
      (ge_mem_nhds (show endRatio B L i j < (1+endRatio B L i j)/2 by linarith))] with t ht φ
    let y := exp ((s t).z.v j)/exp ((s t).z.v i)
    have hl : 0 < y := by unfold y;positivity
    have hq : y < 1 := lt_of_le_of_lt ht (by linarith)
    change ‖(chord _ - (y:ℂ)*chord _)/(1-(y:ℂ))‖ ≤ _
    rw [norm_div,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos (sub_pos.mpr hq)]
    have hm : ‖chord (kept B φ i) - (y:ℂ)*chord (kept B φ j)‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_chord,norm_mul,norm_chord,Complex.norm_real,norm_eq_abs,abs_of_pos hl]
      linarith
    unfold tailCost
    refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
    rw [div_le_div_iff₀ (sub_pos.mpr hq) (sub_pos.mpr hu)]
    change y ≤ _ at ht
    linarith only [ht,mul_le_mul_of_nonneg_right hm (sub_pos.mpr hu).le]
  have hi : i ∉ B := fun hi => hj (h.last hr hi hij.le)
  filter_upwards with t φ
  rw [(s t).tailPair_one φ hij hi hj,norm_one]
  exact le_add_of_nonneg_right (div_nonneg (by norm_num) (sub_pos.mpr hu).le)

end
end Foulkes.FixedScale.Spatial
