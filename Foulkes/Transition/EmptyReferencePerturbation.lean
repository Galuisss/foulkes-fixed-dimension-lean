import Foulkes.Transition.ReferenceChartVolume
import Foulkes.Transition.ReferencePositiveMoments
import Foulkes.Transition.MixedReferencePressure
import Foulkes.Transition.SingletonLoad
import Foulkes.Transition.AxisCountScale
import Foulkes.Transition.CountProfileHessian
import Foulkes.FixedScale.Spatial.Sizes

namespace Foulkes.FixedScale.Transition

open Finset Real Spatial
open scoped BigOperators
noncomputable section

/-- The quantitative perturbation of the non-singleton reference load. -/
def emptyReferenceLoadError {r : ℕ} (a : ℕ) (b : Fin (r+2) → ℝ) (δ : ℝ) : ℝ :=
  let P := 1-exp (b (Fin.succ 0)/2)
  let G := exp ((b 0/4)*(δ*a))
  let S := exp ((b 0/4)*(a:ℝ))
  let F := (2:ℝ)^(r+2)
  let K := Spatial.Saddle.lowerConstant r 0
  8*exp 1*F*K*(P^2)⁻¹*G+32*exp 1*K*G+8*exp 1*F^2*K*S+2*exp 1*K/volume b

/-- At each point of the real chart, a count below the interior buffer
has a count tilt controlled by the exponential long-axis horizon. -/
theorem referenceChart_abs_tilt_le {r : ℕ} (x : Configuration r) (b v : Fin (r+2) → ℝ)
    (hb : ∀ i, b i < 0) (hb₀ : -1/2 ≤ b 0) (hv : ‖v‖ ≤ 1/2)
    {t δ s : ℝ} (ht : t ∈ Set.Icc 0 1) (hδ : 0 ≤ δ) (hs : s ≤ (1-δ)*x.a)
    (hsmall : exp ((b 0/4)*(δ*x.a)) ≤ 1/2) :
    let w := referenceChart b v
    |interpolatedCountTilt x.a x.b (w 0) t s| ≤ 4*exp ((b 0/4)*(δ*x.a)) := by
  let w := referenceChart b v
  have hi (i : Fin (r+2)) : |v i| ≤ 1/2 := by rw [← Real.norm_eq_abs]; exact (norm_le_pi_norm v i).trans hv
  have hwb := referenceChart_width_comparable b v hb hi 0
  have hw : w 0 < 0 := hwb.2.1.trans_lt (div_neg_of_neg_of_pos (hb 0) (by norm_num))
  have hw₀ : -1 ≤ w 0 := by linarith only [hwb.1,hb₀]
  have hE (n : ℕ) (hn : x.a ≤ n) : exp (w 0*((n:ℝ)-s+1)) ≤ exp ((b 0/4)*(δ*x.a)) := by
    apply exp_le_exp.mpr
    have hn' : (x.a:ℝ) ≤ n := by exact_mod_cast hn
    have hx : δ*x.a ≤ (n:ℝ)-s+1 := by linarith only [hs,hn']
    have hn₀ : 0 ≤ δ*x.a := mul_nonneg hδ x.a_pos.le
    have he := mul_le_mul_of_nonpos_left hx hw.le
    have hq := mul_le_mul_of_nonneg_right hwb.2.1 hn₀
    have hp := mul_le_mul_of_nonneg_right (show b 0/2 ≤ b 0/4 by linarith only [hb 0]) hn₀
    exact he.trans (hq.trans hp)
  have hA := (abs_axisCountDeriv_le hw hw₀ x.a x.b s ((hE x.b x.a_le_b).trans hsmall)).trans
    (mul_le_mul_of_nonneg_left (hE x.b x.a_le_b) (by norm_num))
  have hB := (abs_axisCountDeriv_le hw hw₀ x.b x.a s ((hE x.a le_rfl).trans hsmall)).trans
    (mul_le_mul_of_nonneg_left (hE x.a le_rfl) (by norm_num))
  unfold interpolatedCountTilt
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr ht.2),abs_of_nonneg ht.1]
  exact (add_le_add (mul_le_mul_of_nonneg_left hA (sub_nonneg.mpr ht.2))
    (mul_le_mul_of_nonneg_left hB ht.1)).trans_eq (by ring)

set_option maxHeartbeats 600000 in
/-- The exact mixed real spatial equations differ from the non-singleton
reference by a uniform, relative rowwise error on the full chart. -/
theorem referenceChart_mixedLoad_error {r : ℕ} (x : Configuration r)
    {L : Fin (r+2) → ℝ} (z : Spatial.Saddle x.a L 0) (hL : 2^(r+3) < L 0)
    (hb₀ : -1/2 ≤ z.v 0) (v : Fin (r+2) → ℝ) (hv : ‖v‖ ≤ 1/2)
    {t δ s : ℝ} (ht : t ∈ Set.Icc 0 1) (hδ : 0 ≤ δ) (hs : s ≤ (1-δ)*x.a)
    (hsmall : exp ((z.v 0/4)*(δ*x.a)) ≤ 1/2)
    (hcapSmall : exp ((z.v 0/2)*(x.a:ℝ)) ≤ 1/2) (i : Fin (r+2)) :
    let w := referenceChart z.v v
    let ξ := interpolatedCountTilt x.a x.b (w 0) t s
    |mixedSpatialLoad x t s ξ w i-load (parts (r+2) x.a 2) 0 w i| ≤ emptyReferenceLoadError x.a z.v δ * L i := by
  let b := z.v
  let w := referenceChart b v
  let P := 1-exp (b (Fin.succ 0)/2)
  let G := exp ((b 0/4)*(δ*x.a))
  let S := exp ((b 0/4)*(x.a:ℝ))
  let F := (2:ℝ)^(r+2)
  let K := Spatial.Saddle.lowerConstant r 0
  let ξ := interpolatedCountTilt x.a x.b (w 0) t s
  let c := b 0/2
  let w' (j : Fin (r+2)) := w j-c/2
  have hP : 0 < P := sub_pos.mpr (exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (z.neg _) (by norm_num)))
  have hV : 0 < volume b := z.volume_pos
  have hc : c < 0 := div_neg_of_neg_of_pos (z.neg 0) (by norm_num)
  have hn (j : Fin (r+2)) : |v j| ≤ 1/2 := by rw [← Real.norm_eq_abs]; exact (norm_le_pi_norm v j).trans hv
  have hcmp (j : Fin (r+2)) := referenceChart_width_comparable b v z.neg hn j
  have hcap (j : Fin (r+2)) : w j ≤ c := (hcmp j).2.1.trans
    (div_le_div_of_nonneg_right (z.strict.antitone (Fin.zero_le j)) (by norm_num))
  have hw (j : Fin (r+2)) : w j < 0 := (hcap j).trans_lt hc
  have hw' (j : Fin (r+2)) : w' j < 0 := by unfold w'; linarith only [hcap j,hc]
  have hsa : s < (x.a:ℝ)+1 := by
    have hh := mul_nonneg hδ x.a_pos.le
    linarith only [hs,hh]
  have hab : (x.a:ℝ) ≤ x.b := by exact_mod_cast x.a_le_b
  have hsb : s < (x.b:ℝ)+1 := by linarith only [hsa,hab]
  have hξ : ξ ≤ 0 := interpolatedCountTilt_nonpos (hw 0) ht hsa hsb
  have hξB : -ξ ≤ 4*G := (neg_le_abs ξ).trans (referenceChart_abs_tilt_le x b v z.neg hb₀ hv ht hδ hs hsmall)
  have hHalf (n : ℕ) (hn : x.a ≤ n) : exp ((w 0/2)*((n:ℝ)-s+1)) ≤ G := by
    apply exp_le_exp.mpr
    have hn' : (x.a:ℝ) ≤ n := by exact_mod_cast hn
    have hx : δ*x.a ≤ (n:ℝ)-s+1 := by linarith only [hs,hn']
    have he := mul_le_mul_of_nonpos_left hx (by linarith only [hw 0] : w 0/2 ≤ 0)
    have hp : w 0 ≤ b 0/2 := hcap 0
    exact he.trans (mul_le_mul_of_nonneg_right (by linarith only [hp] : w 0/2 ≤ b 0/4)
      (mul_nonneg hδ x.a_pos.le))
  have hFull (n : ℕ) (hn : x.a ≤ n) : exp (w 0*((n:ℝ)-s+1)) ≤ 1/2 := by
    refine (le_trans ?_ (hHalf n hn)).trans hsmall
    apply exp_le_exp.mpr
    have hn' : (x.a:ℝ) ≤ n := by exact_mod_cast hn
    have hh : 0 ≤ (n:ℝ)-s+1 := by linarith only [hn',hsa]
    exact mul_le_mul_of_nonneg_right (by linarith only [hw 0] : w 0 ≤ w 0/2) hh
  have hWt (d : ℕ) (α : PositiveAlphabet r d) : positiveWeight (fun k => exp (w k)) α ≤ 1-P := by
    have H := referenceChart_positiveWeight_le b v z.neg z.strict.antitone hn (ξ:=0) le_rfl α
    simpa only [exp_zero,one_mul,P,sub_sub_cancel] using H
  have hVol : volume w ≤ F*volume b := referenceChart_volume_le b v z.neg hv
  have hVol' : volume w' ≤ F^2*volume b := by
    have he := (shifted_volume_le_of_cap w hc hcap).trans (mul_le_mul_of_nonneg_left hVol (by positivity : 0 ≤ (2:ℝ)^(r+2)))
    exact he.trans_eq (by unfold F; ring)
  have hE (j : Fin (r+2)) : exp (w j) ≤ exp 1*exp (b j) :=
    (referenceChart_exp_le b v z.neg hv j).trans
      (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by norm_num)) (exp_pos _).le)
  have hE' (j : Fin (r+2)) : exp (w' j) ≤ exp 1*exp (b j) := by
    rw [← exp_add,exp_le_exp]
    have h := ((le_abs_self (v j)).trans (hn j))
    have ht := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr (exp_le_one_iff.mpr (z.neg j).le))
    have ht' := mul_le_mul_of_nonneg_right (sub_le_self 1 (exp_pos (b j)).le) (by norm_num : (0:ℝ) ≤ 1/2)
    unfold w' w referenceChart c
    linarith only [ht,ht',hb₀]
  have hRow (j : Fin (r+2)) : exp (b j)*width b j*volume b ≤ K*L j := by
    rw [Spatial.width_div z.neg j]
    exact z.lower hL (M:=0) (by norm_num) j
  have hPack (j : Fin (r+2)) : exp (w j)*width w j*volume w ≤ 2*exp 1*F*(K*L j) := by
    have h₁ := mul_le_mul (hE j) (hcmp j).2.2.2 (zero_le_one.trans (width_ge hw j)) (by positivity)
    have h₂ := mul_le_mul h₁ hVol (zero_le_one.trans (volume_ge hw)) (by
      have := z.width_pos j
      positivity)
    exact h₂.trans ((by ring : _ = 2*exp 1*F*(exp (b j)*width b j*volume b)).le.trans
      (mul_le_mul_of_nonneg_left (hRow j) (by unfold F; positivity)))
  have hPack' (j : Fin (r+2)) : exp (w' j)*width w' j*volume w' ≤ 4*exp 1*F^2*(K*L j) := by
    have hWidth := (shifted_width_le_of_cap w hc hcap j).trans
      (mul_le_mul_of_nonneg_left (hcmp j).2.2.2 (by norm_num))
    have h₁ := mul_le_mul (hE' j) hWidth (zero_le_one.trans (width_ge hw' j)) (by positivity)
    have h₂ := mul_le_mul h₁ hVol' (zero_le_one.trans (volume_ge hw')) (by
      have := z.width_pos j
      positivity)
    exact h₂.trans ((by ring : _ = 4*exp 1*F^2*(exp (b j)*width b j*volume b)).le.trans
      (mul_le_mul_of_nonneg_left (hRow j) (by unfold F; positivity)))
  have hCur (d : ℕ) : positiveSpatialCurvature d w 0 i ≤ (P^2)⁻¹*(2*exp 1*F*(K*L i)) :=
    (positiveSpatialCurvature_le_of_pole w hw hP (hWt d) i).trans
      (mul_le_mul_of_nonneg_left (hPack i) (by positivity))
  have hMixCur : (1-t)*positiveSpatialCurvature x.a w 0 i+t*positiveSpatialCurvature x.b w 0 i ≤
      (P^2)⁻¹*(2*exp 1*F*(K*L i)) := by
    exact (add_le_add (mul_le_mul_of_nonneg_left (hCur x.a) (sub_nonneg.mpr ht.2))
      (mul_le_mul_of_nonneg_left (hCur x.b) ht.1)).trans_eq (by ring)
  have hTilt : (-ξ)*((1-t)*positiveSpatialCurvature x.a w 0 i+t*positiveSpatialCurvature x.b w 0 i) ≤
      (8*exp 1*F*K*(P^2)⁻¹*G)*L i := by
    have hp₀ (d : ℕ) : 0 ≤ positiveSpatialCurvature d w 0 i := by
      unfold positiveSpatialCurvature binaryCurvature
      exact sum_nonneg fun _ _ => by positivity
    have h₁ := add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (hp₀ x.a)) (mul_nonneg ht.1 (hp₀ x.b))
    exact (mul_le_mul hξB hMixCur h₁ (by unfold G; positivity)).trans_eq (by ring)
  have hAxis : (if i=0 then ((1-t)*(4*exp ((w 0/2)*((x.b:ℝ)-s+1)))+
      t*(4*exp ((w 0/2)*((x.a:ℝ)-s+1)))) / ((-w 0)*(1-exp (w 0/2))) else 0) ≤
      (32*exp 1*K*G)*L i := by
    by_cases hi : i=0
    · subst i
      simp only [ite_true]
      have hNum : (1-t)*(4*exp ((w 0/2)*((x.b:ℝ)-s+1)))+t*(4*exp ((w 0/2)*((x.a:ℝ)-s+1))) ≤ 4*G :=
        (add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hHalf x.b x.a_le_b) (by norm_num)) (sub_nonneg.mpr ht.2))
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hHalf x.a le_rfl) (by norm_num)) ht.1)).trans_eq (by ring)
      have hn₀ : 0 < -w 0 := neg_pos.mpr (hw 0)
      have hd₀ : 0 < 1-exp (w 0/2) := sub_pos.mpr (exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (hw 0) (by norm_num)))
      have hInv₀ : (-w 0)⁻¹ ≤ width w 0 := by
        rw [← one_div,div_le_iff₀ hn₀,mul_comm]
        exact width_lower hw 0
      have hInv₁ : (1-exp (w 0/2))⁻¹ ≤ 2*width w 0 := by
        rw [width,← one_div,← one_div,mul_one_div,div_le_div_iff₀ hd₀
          (sub_pos.mpr (exp_lt_one_iff.mpr (hw 0)))]
        have he : exp (w 0/2)^2 = exp (w 0) := by rw [pow_two,← exp_add,add_halves]
        nlinarith only [he,sq_nonneg (1-exp (w 0/2))]
      have hDen := mul_le_mul hInv₀ hInv₁ (inv_nonneg.mpr hd₀.le) (zero_le_one.trans (width_ge hw 0))
      have hWsq : (width w 0)^2 ≤ 4*(width b 0)^2 := by
        have he := pow_le_pow_left₀ (zero_le_one.trans (width_ge hw 0)) (hcmp 0).2.2.2 2
        exact he.trans_eq (by ring)
      have hWV : width b 0 ≤ volume b := by
        rw [volume,← mul_prod_erase _ _ (mem_univ (0:Fin (r+2)))]
        exact le_mul_of_one_le_right (z.width_pos 0).le (one_le_prod₀ fun j _ => width_ge z.neg j)
      have hW : (width b 0)^2 ≤ exp 1*(K*L 0) := by
        have hh := mul_le_mul_of_nonneg_left hWV (z.width_pos 0).le
        have hb : -1/2 ≤ b 0 := hb₀
        have he : 1 ≤ exp 1*exp (b 0) := calc
          1 = exp 0 := exp_zero.symm
          _ ≤ _ := by rw [← exp_add,exp_le_exp]; linarith only [hb]
        have he' := mul_le_mul_of_nonneg_right he ((mul_nonneg (z.width_pos 0).le hV.le))
        have hh' := mul_le_mul_of_nonneg_left (hRow 0) (exp_pos 1).le
        nlinarith only [hh,he',hh']
      rw [div_eq_mul_inv,mul_inv]
      refine (mul_le_mul hNum hDen (mul_nonneg (inv_nonneg.mpr hn₀.le) (inv_nonneg.mpr hd₀.le))
        (by unfold G; positivity)).trans ?_
      have hQ : width w 0*(2*width w 0) ≤ 8*(exp 1*(K*L 0)) := by nlinarith only [hWsq,hW]
      exact (mul_le_mul_of_nonneg_left hQ (by unfold G; positivity : 0 ≤ 4*G)).trans_eq (by ring)
    · simp only [hi,ite_false]
      exact mul_nonneg (by unfold K G; have := Saddle.lowerConstant_pos r 0; positivity) (z.weight_pos i).le
  have hMain := mixedReferenceLoad_sub_mixedSpatialLoad_le x t s ξ w hw hξ ht.1 ht.2 hsa hsb (hFull x.a le_rfl) (hFull x.b x.a_le_b) i
  have hd := referenceLoad_degree_increment_le_of_cap x.a_le_b (u:=0) le_rfl w hc hcap hcapSmall i
  have hD : load (parts (r+2) x.b 1) 0 w i-load (parts (r+2) x.a 1) 0 w i ≤
      (8*exp 1*F^2*K*S)*L i := by
    have hh := hd.2
    change _ ≤ 2*exp (0+(b 0/2/2)*(x.a:ℝ))*(exp (w' i)*width w' i*volume w') at hh
    rw [zero_add,show b 0/2/2 = b 0/4 by ring] at hh
    exact hh.trans ((mul_le_mul_of_nonneg_left (hPack' i) (by unfold S; positivity : 0 ≤ 2*S)).trans_eq (by ring))
  have hSingle : width w i-1 ≤ (2*exp 1*K/volume b)*L i := by
    rw [← width_div hw i]
    have hh := mul_le_mul (hE i) (hcmp i).2.2.2 (zero_le_one.trans (width_ge hw i)) (by positivity)
    rw [div_mul_eq_mul_div,le_div_iff₀ hV]
    have hh' := mul_le_mul_of_nonneg_right hh hV.le
    exact hh'.trans ((by ring : _ = 2*exp 1*(exp (b i)*width b i*volume b)).le.trans
      ((mul_le_mul_of_nonneg_left (hRow i) (by positivity : 0 ≤ 2*exp 1)).trans_eq (by ring)))
  have hRef : mixedReferenceLoad x t w i-load (parts (r+2) x.a 2) 0 w i =
      (width w i-1)+t*(load (parts (r+2) x.b 1) 0 w i-load (parts (r+2) x.a 1) 0 w i) := by
    unfold mixedReferenceLoad
    have he := referenceLoad_one_sub_two_zero ((by decide : 1 ≤ 2).trans x.a_ge_two) w hw i
    linarith only [he]
  have hR : 0 ≤ mixedReferenceLoad x t w i-load (parts (r+2) x.a 2) 0 w i := by
    rw [hRef]
    exact add_nonneg (sub_nonneg.mpr (width_ge hw i)) (mul_nonneg ht.1 hd.1)
  have hR' := add_le_add hSingle ((mul_le_of_le_one_left hd.1 ht.2).trans hD)
  dsimp only
  rw [show mixedSpatialLoad x t s ξ w i-load (parts (r+2) x.a 2) 0 w i =
    -(mixedReferenceLoad x t w i-mixedSpatialLoad x t s ξ w i)+
      (mixedReferenceLoad x t w i-load (parts (r+2) x.a 2) 0 w i) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg,abs_of_nonneg hMain.1,abs_of_nonneg hR,hRef]
  have hB := hMain.2.trans (add_le_add hTilt hAxis)
  change _ ≤ (8*exp 1*F*K*(P^2)⁻¹*G+32*exp 1*K*G+8*exp 1*F^2*K*S+2*exp 1*K/volume b)*L i
  linarith only [hB,hR']

end
end Foulkes.FixedScale.Transition
