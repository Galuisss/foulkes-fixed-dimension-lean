import Foulkes.Transition.EmptyLocal.Principal
import Foulkes.Transition.EmptyLocal.Actual

namespace Foulkes.FixedScale.Transition.EmptyLocal

open Finset Real Filter Topology MeasureTheory Spatial Spatial.Sample Spatial.Saddle
open LargeBox (Phases atomPhase window)
open LargeBox.Saddle (chord chord_zero norm_chord chord_bound)
open scoped Classical
noncomputable section

variable {r : ℕ}

def keptWeylRatio (ν : Fin (r+2) → ℝ) (B : Finset (Fin (r+2))) (φ : Fin (r+2) → ℝ) : ℂ :=
  inversionWeyl true (mixedPoint ν (kept B φ)) / (weylAt ν:ℂ)

def singletonRatioAt (ν φ : Fin (r+2) → ℝ) : ℂ :=
  inversionSingletons true (mixedPoint ν φ) / (singletonsAt ν:ℂ)

private def pairRatio (ν : Fin (r+2) → ℝ) (B : Finset (Fin (r+2))) (φ : Fin (r+2) → ℝ)
    (i j : Fin (r+2)) : ℂ :=
  let R := exp (ν j)/exp (ν i)
  (chord (kept B φ i) - R*chord (kept B φ j))/(1-(R:ℂ))

private theorem pairRatio_one {ν : Fin (r+2) → ℝ} (hn : StrictAnti ν)
    (B : Finset (Fin (r+2))) (φ : Fin (r+2) → ℝ) {i j : Fin (r+2)} (hij : i < j)
    (hi : i ∉ B) (hj : j ∉ B) : pairRatio ν B φ i j = 1 := by
  have ht := (div_lt_one (exp_pos _)).mpr (exp_lt_exp.mpr (hn hij))
  have he : (1:ℂ)-((exp (ν j)/exp (ν i):ℝ):ℂ) ≠ 0 := sub_ne_zero.mpr
    (by exact_mod_cast ht.ne')
  simp only [pairRatio,kept,blank,mem_compl,hi,hj,not_false_eq_true,ite_true,chord_zero,mul_one,div_self he]

private theorem keptWeylRatio_prod (ν : Fin (r+2) → ℝ) (B : Finset (Fin (r+2)))
    (φ : Fin (r+2) → ℝ) :
    keptWeylRatio ν B φ = ∏ e ∈ edges r true, pairRatio ν B φ e.1 e.2 := by
  unfold keptWeylRatio weylAt
  rw [← edges_prod,← edges_prod,Complex.ofReal_prod,← prod_div_distrib]
  apply prod_congr rfl
  rintro ⟨i,j⟩ _
  have hn := Complex.ofReal_ne_zero.mpr (exp_pos (ν i)).ne'
  simp only [pairRatio,mixedPoint,chord,Complex.ofReal_sub,Complex.ofReal_div]
  conv_rhs => rw [← mul_div_mul_left _ _ hn,mul_sub,mul_sub,mul_one,← mul_assoc,mul_div_cancel₀ _ hn]

variable {s : ℕ → Sample r} {B : Finset (Fin (r+2))} {L : Fin (r+2) → ℕ} {M : ℝ}
  {ν : ℕ → Fin (r+2) → ℝ}

private theorem ratio_limitAt (h : Profile s B L) (hr : Regime s M)
    (hNear : ∀ i, Tendsto (fun t => exp (ν t i-(s t).z.v i)) atTop (𝓝 1))
    {j : Fin (r+2)} (hj : j ∈ B) (i : Fin (r+2)) :
    Tendsto (fun t => exp (ν t j)/exp (ν t i)) atTop (𝓝 (endRatio B L i j)) := by
  have ht := ((hNear j).div (hNear i) one_ne_zero).mul (h.ratio_limit hr hj i)
  rw [one_div_one,one_mul] at ht
  refine ht.congr (fun t => ?_)
  change exp (ν t j-(s t).z.v j)/exp (ν t i-(s t).z.v i) *
    (exp ((s t).z.v j)/exp ((s t).z.v i)) = exp (ν t j)/exp (ν t i)
  simp only [exp_sub]
  have hi : (exp ((s t).z.v i)) ≠ 0 := (exp_pos _).ne'
  have hj' : (exp ((s t).z.v j)) ≠ 0 := (exp_pos _).ne'
  have hun : exp (ν t i) ≠ 0 := (exp_pos _).ne'
  field_simp

private theorem pairRatio_limit (h : Profile s B L) (hr : Regime s M)
    (hNear : ∀ i, Tendsto (fun t => exp (ν t i-(s t).z.v i)) atTop (𝓝 1))
    (hν : ∀ᶠ t in atTop, StrictAnti (ν t)) (v : Phases r)
    {i j : Fin (r+2)} (hij : i < j) :
    Tendsto (fun t => pairRatio (ν t) B ((s t).phi false v) i j) atTop
      (𝓝 (if i ∈ B then pointRatio L v i j else 1)) := by
  by_cases hj : j ∈ B
  · have hf (k : Fin (r+2)) : Tendsto (fun t => chord (kept B ((s t).phi false v) k)) atTop
        (𝓝 (if k ∈ B then chord (tailPhase L v k) else 1)) := by
      by_cases hk : k ∈ B
      · simp only [kept,blank,mem_compl,hk,not_true_eq_false,ite_false,ite_true]
        have hc : Continuous chord := by unfold chord; fun_prop
        exact (hc.tendsto _).comp (h.phi_limit false hr v hk)
      · simp [kept,blank,hk]
    have ht := (Complex.continuous_ofReal.tendsto _).comp (ratio_limitAt h hr hNear hj i)
    have he : (1:ℂ)-endRatio B L i j ≠ 0 :=
      sub_ne_zero.mpr (by exact_mod_cast (h.endRatio_lt hr hij).ne')
    have hh := ((hf i).sub (ht.mul (hf j))).div ((tendsto_const_nhds (x:=(1:ℂ))).sub ht) he
    simp only [Function.comp_def,hj,ite_true] at hh
    unfold pairRatio
    convert hh using 2
    unfold endRatio
    by_cases hi : i ∈ B
    · simp only [hi,ite_true,Complex.ofReal_div]
      have hn := Complex.ofReal_ne_zero.mpr (Diagonal.poissonEta_pos (L i)).ne'
      symm
      unfold Diagonal.poissonEta at hn
      rw [← mul_div_mul_left _ _ hn,mul_sub,mul_sub,mul_one,← mul_assoc,mul_div_cancel₀ _ hn]
      rfl
    simp [hi]
  have hi : i ∉ B := fun hi => hj (h.last hr hi hij.le)
  rw [ite_eq_right hi]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hν] with t ht
  exact (pairRatio_one ht B _ hij hi hj).symm

theorem keptWeylRatio_limit (h : Profile s B L) (hr : Regime s M)
    (hNear : ∀ i, Tendsto (fun t => exp (ν t i-(s t).z.v i)) atTop (𝓝 1))
    (hν : ∀ᶠ t in atTop, StrictAnti (ν t)) (v : Phases r) :
    Tendsto (fun t => keptWeylRatio (ν t) B ((s t).phi false v)) atTop (𝓝 (endProduct B L v)) := by
  simp_rw [keptWeylRatio_prod,← h.end_edges hr true]
  exact tendsto_finsetProd _ fun _ he => pairRatio_limit h hr hNear hν v (edge_mem.mp he).1

private theorem pairRatio_bound (h : Profile s B L) (hr : Regime s M)
    (hNear : ∀ i, Tendsto (fun t => exp (ν t i-(s t).z.v i)) atTop (𝓝 1))
    (hν : ∀ᶠ t in atTop, StrictAnti (ν t)) {i j : Fin (r+2)} (hij : i < j) :
    ∀ᶠ t in atTop, ∀ φ, ‖pairRatio (ν t) B φ i j‖ ≤ tailCost B L i j := by
  have hu := h.endRatio_lt hr hij
  by_cases hj : j ∈ B
  · filter_upwards [(ratio_limitAt h hr hNear hj i).eventually
      (ge_mem_nhds (show endRatio B L i j < (1+endRatio B L i j)/2 by linarith))] with t ht φ
    let y := exp (ν t j)/exp (ν t i)
    have hl : 0 < y := by unfold y; positivity
    have hq : y < 1 := lt_of_le_of_lt ht (by linarith)
    change ‖(chord _ - (y:ℂ)*chord _)/(1-(y:ℂ))‖ ≤ _
    rw [norm_div,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos (sub_pos.mpr hq)]
    have hm : ‖chord (kept B φ i) - (y:ℂ)*chord (kept B φ j)‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_chord,norm_mul,norm_chord,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hl]
      linarith
    unfold tailCost
    refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
    rw [div_le_div_iff₀ (sub_pos.mpr hq) (sub_pos.mpr hu)]
    change y ≤ _ at ht
    linarith only [ht,mul_le_mul_of_nonneg_right hm (sub_pos.mpr hu).le]
  have hi : i ∉ B := fun hi => hj (h.last hr hi hij.le)
  filter_upwards [hν] with t hn φ
  rw [pairRatio_one hn B φ hij hi hj,norm_one]
  exact le_add_of_nonneg_right (div_nonneg (by norm_num) (sub_pos.mpr hu).le)

theorem eventually_keptWeylRatio_bound (h : Profile s B L) (hr : Regime s M)
    (hNear : ∀ i, Tendsto (fun t => exp (ν t i-(s t).z.v i)) atTop (𝓝 1))
    (hν : ∀ᶠ t in atTop, StrictAnti (ν t)) :
    ∃ K > 0, ∀ᶠ t in atTop, ∀ φ, ‖keptWeylRatio (ν t) B φ‖ ≤ K := by
  have hh : ∀ᶠ t in atTop, ∀ i j, i < j → ∀ φ,
      ‖pairRatio (ν t) B φ i j‖ ≤ tailCost B L i j := by
    simp only [eventually_all]
    exact fun _ _ hij => pairRatio_bound h hr hNear hν hij
  refine ⟨∏ e ∈ edges r true,tailCost B L e.1 e.2,prod_pos fun e he =>
    add_pos zero_lt_one (div_pos (by norm_num) (sub_pos.mpr (h.endRatio_lt hr (edge_mem.mp he).1))),?_⟩
  filter_upwards [hh] with t ht φ
  rw [keptWeylRatio_prod,norm_prod]
  exact prod_le_prod₀ (fun _ _ => norm_nonneg _) fun _ he => ht _ _ (edge_mem.mp he).1 φ

private theorem singleton_factor_error {ν φ b : Fin (r+2) → ℝ} (hν : ∀ i, ν i < 0)
    (hb : ∀ i, b i ≤ 2*slack ν i) (i : Fin (r+2)) (hbi : 0 < b i) :
    ‖(1-mixedPoint ν φ i)/((1-exp (ν i):ℝ):ℂ)-1‖ ≤ 4*(|φ i|/b i) := by
  have hs : 0 < slack ν i := slack_pos hν i
  change ‖(1-(exp (ν i):ℂ)*chord (φ i))/((slack ν i:ℝ):ℂ)-1‖ ≤ _
  rw [div_sub_one (Complex.ofReal_ne_zero.mpr hs.ne')]
  have he : 1-(exp (ν i):ℂ)*chord (φ i) - (slack ν i:ℝ) =
      -(exp (ν i):ℂ)*(chord (φ i)-1) := by
    simp only [slack,Complex.ofReal_sub,Complex.ofReal_one]
    ring
  rw [he,norm_div,norm_mul,norm_neg,Complex.norm_real,Complex.norm_real]
  simp only [Real.norm_eq_abs,abs_of_pos (exp_pos _),abs_of_pos hs]
  refine (div_le_div_of_nonneg_right ((mul_le_of_le_one_left (norm_nonneg _)
    (exp_le_one_iff.mpr (hν i).le)).trans (chord_bound _)) hs.le).trans ?_
  calc
    _ ≤ (2*|φ i|)/(b i/2) := div_le_div_of_nonneg_left (by positivity)
      (by positivity) (by linarith only [hb i])
    _ = _ := by field_simp; ring

private theorem singleton_factor_limit (h : Profile s B L) (hr : Regime s M)
    (hNear : ∀ i, Tendsto (fun t => exp (ν t i-(s t).z.v i)) atTop (𝓝 1))
    (hν : ∀ᶠ t in atTop, ∀ i, ν t i < 0)
    (hSlack : ∀ᶠ t in atTop, ∀ i, slack (s t).z.v i ≤ 2*slack (ν t) i)
    (v : Phases r) (i : Fin (r+2)) :
    Tendsto (fun t => (1-mixedPoint (ν t) ((s t).phi false v) i) /
      ((1-exp (ν t i):ℝ):ℂ)) atTop (𝓝 1) := by
  by_cases hi : i ∈ B
  · have hu := (hNear i).mul (h.radius_zero hr hi)
    rw [mul_zero] at hu
    have hR : Tendsto (fun t => exp (ν t i)) atTop (𝓝 0) := by
      refine hu.congr (fun t => ?_)
      rw [← exp_add,sub_add_cancel]
    have hc := (Complex.continuous_ofReal.tendsto _).comp hR
    have hf := (show Continuous chord by unfold chord; fun_prop).tendsto (tailPhase L v i)
    have ht := hc.mul (hf.comp (h.phi_limit false hr v hi))
    have hu := ((tendsto_const_nhds (x:=(1:ℂ))).sub ht).div
      ((tendsto_const_nhds (x:=(1:ℂ))).sub hc) (by simp)
    simpa only [Function.comp_def,Complex.ofReal_zero,zero_mul,sub_zero,div_one,mixedPoint,
      Complex.ofReal_sub,Complex.ofReal_one,chord] using! hu
  rw [← tendsto_sub_nhds_zero_iff]
  have hZ := (h.scaled_phi_zero false hr v hi).abs.const_mul 4
  rw [abs_zero,mul_zero] at hZ
  refine squeeze_zero_norm' ?_ hZ
  filter_upwards [hν,hSlack] with t ht hs
  have hb := slack_pos (s t).z.neg i
  refine (singleton_factor_error ht hs i hb).trans_eq ?_
  rw [abs_mul,abs_of_pos ((s t).z.width_pos i)]
  unfold width slack
  ring

theorem singletonRatioAt_limit (h : Profile s B L) (hr : Regime s M)
    (hNear : ∀ i, Tendsto (fun t => exp (ν t i-(s t).z.v i)) atTop (𝓝 1))
    (hν : ∀ᶠ t in atTop, ∀ i, ν t i < 0)
    (hSlack : ∀ᶠ t in atTop, ∀ i, slack (s t).z.v i ≤ 2*slack (ν t) i) (v : Phases r) :
    Tendsto (fun t => singletonRatioAt (ν t) ((s t).phi false v)) atTop (𝓝 1) := by
  simp only [singletonRatioAt,singletonsAt,inversionSingletons,ite_true,Complex.ofReal_prod,
    ← prod_div_distrib]
  simpa using tendsto_finsetProd univ fun i _ => singleton_factor_limit h hr hNear hν hSlack v i

theorem singletonRatioAt_bound (x : Sample r) {ν : Fin (r+2) → ℝ} (hν : ∀ i, ν i < 0)
    (hSlack : ∀ i, slack x.z.v i ≤ 2*slack ν i)
    (v : Phases r) (hi : x.Inside (1+‖v‖^2) (x.phi false v)) :
    ‖singletonRatioAt ν (x.phi false v)‖ ≤ (9*(1+‖v‖^2))^(r+2) := by
  simp only [singletonRatioAt,singletonsAt,inversionSingletons,ite_true,Complex.ofReal_prod,
    ← prod_div_distrib,norm_prod]
  rw [show (9*(1+‖v‖^2))^(r+2) = ∏ _ : Fin (r+2), 9*(1+‖v‖^2) by simp]
  apply prod_le_prod₀ (fun _ _ => norm_nonneg _)
  intro i _
  let a := (1-mixedPoint ν (x.phi false v) i) / ((1-exp (ν i):ℝ):ℂ)
  have he : ‖a‖ ≤ ‖a-1‖+1 := by
    simpa only [norm_one,sub_add_cancel] using norm_add_le (a-1) (1:ℂ)
  have h := singleton_factor_error (φ:=x.phi false v) hν hSlack i (slack_pos x.z.neg i)
  have hPhase : |x.phi false v i|/(slack x.z.v i) ≤ 2*(1+‖v‖^2) :=
    (div_le_iff₀ (slack_pos x.z.neg i)).mpr (hi i)
  have h' : ‖a-1‖ ≤ 4*(|x.phi false v i|/slack x.z.v i) := h
  exact he.trans (by linarith only [h',hPhase,sq_nonneg ‖v‖])

end
end Foulkes.FixedScale.Transition.EmptyLocal
