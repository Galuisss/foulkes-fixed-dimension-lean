import Foulkes.FixedScale.Spatial.InversionKernel
import Foulkes.Transition.Box.CountAxis

namespace Foulkes.FixedScale.Spatial.Sample

open Finset Real Foulkes.Finite
open scoped Classical
noncomputable section

variable {r : ℕ} (x : Sample r)

private theorem degree_ge : 2 ≤ x.d := by
  have h := x.z.fits
  unfold Fits at h
  omega

private def degreeBase := (x.d:ℝ)+2

private theorem degreeBase_ge : 4 ≤ x.degreeBase := by
  have hd : (2:ℝ) ≤ x.d := by exact_mod_cast x.degree_ge
  unfold degreeBase
  linarith only [hd]

private theorem degreeBase_pos : 0 < x.degreeBase := (by norm_num : (0:ℝ) < 4).trans_le x.degreeBase_ge

private theorem radius_lower (i : Fin (r+2)) : 1/x.degreeBase^(r+4) ≤ x.inversionRadius i := by
  let D := (x.d:ℝ)+1
  have hD : 0 < D := by unfold D; positivity
  have h := (x.z.mem_box (fun i => le_add_of_nonneg_left (Nat.cast_nonneg (x.L i)))).1 i
  change log (1/(2*D*D^(r+2))) ≤ x.z.v i at h
  have hh := exp_le_exp.mpr h
  rw [exp_log (by positivity)] at hh
  refine (div_le_div_of_nonneg_left zero_le_one (by positivity) ?_).trans hh
  have h' : D ≤ x.degreeBase := by unfold D degreeBase; linarith
  have h2 : (2:ℝ) ≤ x.degreeBase := (by norm_num : (2:ℝ) ≤ 4).trans x.degreeBase_ge
  calc
    2*D*D^(r+2) ≤ x.degreeBase*x.degreeBase*x.degreeBase^(r+2) :=
      mul_le_mul (mul_le_mul h2 h' hD.le x.degreeBase_pos.le)
        (pow_le_pow_left₀ hD.le h' (r+2)) (pow_nonneg hD.le _) (by positivity)
    _ = _ := by rw [show r+4 = r+2+1+1 by omega,pow_succ,pow_succ]; ring

private theorem radiusGap_lower (i : Fin (r+2)) : 1/x.degreeBase ≤ 1-x.inversionRadius i := by
  have h := x.z.width_le i
  have hg : 0 < 1-x.inversionRadius i := sub_pos.mpr (exp_lt_one_iff.mpr (x.z.neg i))
  have hi : (1-x.inversionRadius i)⁻¹ ≤ x.degreeBase := h.trans
    (by unfold degreeBase; linarith)
  simpa only [one_div,inv_inv] using inv_anti₀ (inv_pos.mpr hg) hi

private theorem parts_card_le :
    ((parts (r+2) x.d 2).card:ℝ) ≤ x.degreeBase^(r+2) := by
  let f (α : ↥(parts (r+2) x.d 2)) (i : Fin (r+2)) : Fin (x.d+1) :=
    ⟨part α.val i,Nat.lt_succ_of_le (part_le α.val i)⟩
  have hf : Function.Injective f := by
    intro a b h
    apply Subtype.ext
    apply part_injective
    funext i
    exact congrArg Fin.val (congrFun h i)
  have hh := Fintype.card_le_of_injective f hf
  rw [Fintype.card_coe,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin] at hh
  refine (show ((parts (r+2) x.d 2).card:ℝ) ≤ ((x.d:ℝ)+1)^(r+2) by exact_mod_cast hh).trans ?_
  exact pow_le_pow_left₀ (by positivity) (by unfold degreeBase; linarith) _

private theorem logAt_le_box {v : Fin (r+2) → ℝ} (hv : v ∈ saddleBox r x.d)
    (α : Atom (r+2) x.d) (hα : α ∈ parts (r+2) x.d 2) :
    logAt α x.u v ≤ -(1/((x.d:ℝ)+1)) := by
  let D := (x.d:ℝ)+1
  have hD : 0 < D := by unfold D; positivity
  have hP : (1:ℝ) ≤ (∑ i, part α i : ℕ) := by exact_mod_cast nonsingleton _ _ α hα
  have h := sum_le_sum (s:=univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (hv.2 i) (Nat.cast_nonneg (α:=ℝ) (part α i)))
  rw [← sum_mul,← Nat.cast_sum] at h
  have hg := mul_le_mul_of_nonpos_right hP (show -(1/D) ≤ 0 by
    exact neg_nonpos.mpr (div_nonneg zero_le_one hD.le))
  have hu := x.z.count
  unfold logAt
  linarith only [h,hg,hu]

private theorem curvature_box {v : Fin (r+2) → ℝ} (hv : v ∈ saddleBox r x.d)
    (α : Atom (r+2) x.d) (hα : α ∈ parts (r+2) x.d 2) :
    binaryCurvature (logAt α x.u v) ≤ x.degreeBase^2 := by
  let ξ := 1/((x.d:ℝ)+1)
  have hξ : 0 < ξ := by unfold ξ; positivity
  have ha : logAt α x.u v ≤ -ξ := x.logAt_le_box hv α hα
  have hp := exp_le_exp.mpr ha
  have hδ := Transition.Box.countPole_ge_ratio hξ
  unfold Transition.Box.countPole at hδ
  have he : ξ/(1+ξ) = 1/x.degreeBase := by
    unfold ξ degreeBase
    field_simp
    ring
  rw [he] at hδ
  have hgap : 1/x.degreeBase ≤ 1-exp (logAt α x.u v) := hδ.trans (sub_le_sub_left hp _)
  have h1 := (exp_le_one_iff.mpr (ha.trans (neg_nonpos.mpr hξ.le)))
  unfold binaryCurvature
  refine (div_le_div₀ zero_le_one h1 (sq_pos_of_pos (div_pos zero_lt_one x.degreeBase_pos))
    (pow_le_pow_left₀ (div_nonneg zero_le_one x.degreeBase_pos.le) hgap 2)).trans_eq ?_
  field_simp

private theorem variance_polynomial : x.z.variance ≤ x.degreeBase^(r+4) := by
  have hv := x.z.mem_box (fun i => le_add_of_nonneg_left (Nat.cast_nonneg (x.L i)))
  have hsum := sum_le_sum (s:=parts (r+2) x.d 2)
    (fun α hα => x.curvature_box hv α hα)
  rw [sum_const,nsmul_eq_mul] at hsum
  exact hsum.trans ((mul_le_mul_of_nonneg_right x.parts_card_le (sq_nonneg _)).trans_eq
    (by rw [← pow_add]))

private theorem density_abs_le {a b : ℝ} (ha : a < 0) (hb : b < 0) :
    |binaryDensity a-binaryDensity b| ≤ (binaryCurvature a+binaryCurvature b)*|a-b| := by
  let q := binaryDensity a-binaryDensity b
  let s := binaryCurvature a+binaryCurvature b
  have hs : 0 < s := add_pos (curvature_pos ha) (curvature_pos hb)
  by_cases hq : |q| = 0
  · change |q| ≤ s*|a-b|
    rw [hq]
    positivity
  have hh : q^2 ≤ (a-b)*q*s := (div_le_iff₀ hs).mp (density_change ha hb)
  have hu := mul_le_mul_of_nonneg_right (le_abs_self ((a-b)*q)) hs.le
  rw [abs_mul] at hu
  change |q| ≤ s*|a-b|
  apply le_of_mul_le_mul_left _ (lt_of_le_of_ne (abs_nonneg _) (Ne.symm hq))
  rw [← sq, sq_abs]
  exact hh.trans (hu.trans_eq (by ring))

private theorem log_swap_le {i j : Fin (r+2)} (hij : i < j) (α : Atom (r+2) x.d) :
    |logAt α x.u x.z.v-logAt α x.u (x.z.v ∘ Equiv.swap i j)| ≤
      (r+2:ℝ)*x.degreeBase*(x.z.v i-x.z.v j) := by
  let v := x.z.v
  let σ := Equiv.swap i j
  have hδ : 0 ≤ v i-v j := sub_nonneg.mpr (x.z.strict.antitone hij.le)
  have hswap (l : Fin (r+2)) : |v l-v (σ l)| ≤ v i-v j := by
    by_cases hi : l = i
    · subst l
      simp [σ,abs_of_nonneg hδ]
    by_cases hj : l = j
    · subst l
      rw [show σ j = i by simp [σ],abs_sub_comm,abs_of_nonneg hδ]
    rw [show σ l = l from Equiv.swap_apply_of_ne_of_ne hi hj,sub_self,abs_zero]
    exact hδ
  have he : logAt α x.u v-logAt α x.u (v ∘ σ) =
      ∑ l, (part α l:ℝ)*(v l-v (σ l)) := by
    simp only [logAt,Function.comp_apply,mul_sub,sum_sub_distrib,add_sub_add_left_eq_sub]
  rw [he]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h := sum_le_sum (s:=univ) (fun l (_ : l ∈ univ) => show
      |(part α l:ℝ)*(v l-v (σ l))| ≤ x.degreeBase*(v i-v j) from by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    have hpl : (part α l:ℝ) ≤ x.degreeBase := (Nat.cast_le.mpr (part_le α l)).trans
      (by unfold degreeBase; linarith)
    exact mul_le_mul hpl (hswap l) (abs_nonneg _) x.degreeBase_pos.le)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_ofNat] at h
  exact h.trans_eq (by unfold v; ring)

private theorem gap_polynomial (hL : StrictAnti x.L) {i j : Fin (r+2)} (hij : i < j) :
    1/x.degreeBase^(3*r+13) ≤ x.inversionRadius i-x.inversionRadius j := by
  let D := x.degreeBase
  let δ := x.z.v i-x.z.v j
  let v := x.z.v
  let v' := v ∘ Equiv.swap i j
  let S := parts (r+2) x.d 2
  have hD : 0 < D := x.degreeBase_pos
  have hδ : 0 < δ := sub_pos.mpr (x.z.strict hij)
  have hv : v ∈ saddleBox r x.d :=
    x.z.mem_box (fun i => le_add_of_nonneg_left (Nat.cast_nonneg (x.L i)))
  have hv' : v' ∈ saddleBox r x.d := ⟨fun l => hv.1 _,fun l => hv.2 _⟩
  have h1 : (1:ℝ) ≤ x.w i-x.w j := by
    have h := hL hij
    have hh : (x.L j:ℝ)+1 ≤ x.L i := by exact_mod_cast Nat.succ_le_of_lt h
    unfold w
    linarith only [hh]
  have hload : x.w i-x.w j = ∑ α ∈ S, (part α i:ℝ)*
      (binaryDensity (logAt α x.u v)-binaryDensity (logAt α x.u v')) := by
    have hh := load_relabel (d:=x.d) (l:=2) (u:=x.u) (v:=v) (Equiv.swap i j) i
    rw [Equiv.swap_apply_left] at hh
    change _ = load S x.u v j at hh
    rw [w,w,← x.z.eqs i,← x.z.eqs j,← hh,load,load,← sum_sub_distrib]
    simp only [mul_sub,v,v',S]
  have hterm (α : Atom (r+2) x.d) (hα : α ∈ S) :
      (part α i:ℝ)*(binaryDensity (logAt α x.u v)-binaryDensity (logAt α x.u v')) ≤
        2*(r+2:ℝ)*D^4*δ := by
    have ha := logAt_neg x.z.count x.z.neg (nonsingleton _ _ α hα)
    have hb := logAt_neg x.z.count (box_neg hv') (nonsingleton _ _ α hα)
    have he := (density_abs_le ha hb).trans (mul_le_mul
      (add_le_add (x.curvature_box hv α hα) (x.curvature_box hv' α hα))
      (x.log_swap_le hij α) (abs_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _)))
    have hp : (part α i:ℝ) ≤ D := (Nat.cast_le.mpr (part_le α i)).trans
      (by unfold D degreeBase; linarith)
    calc
      _ ≤ (part α i:ℝ)*|binaryDensity (logAt α x.u v)-binaryDensity (logAt α x.u v')| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg _)
      _ ≤ D*((D^2+D^2)*((r+2:ℝ)*D*δ)) := mul_le_mul hp he (abs_nonneg _) hD.le
      _ = _ := by ring
  have hs := sum_le_sum (s:=S) hterm
  rw [← hload,sum_const,nsmul_eq_mul] at hs
  have ht := mul_le_mul_of_nonneg_right x.parts_card_le
    (show 0 ≤ 2*(r+2:ℝ)*D^4*δ by positivity)
  have hk : (2:ℝ)*(r+2:ℝ) ≤ D^(r+3) := by
    have hr : (r+2:ℝ) ≤ (2:ℝ)^(r+2) := by
      exact_mod_cast (show r+2 < (2:ℕ)^(r+2) from Nat.lt_pow_self (by decide)).le
    have hh := mul_le_mul_of_nonneg_left hr (by norm_num : (0:ℝ) ≤ 2)
    have hd : (2:ℝ) ≤ D := (by norm_num : (2:ℝ) ≤ 4).trans x.degreeBase_ge
    exact (hh.trans_eq (pow_succ' (2:ℝ) (r+2)).symm).trans
      (pow_le_pow_left₀ (by norm_num) hd _)
  have hp : 1 ≤ D^(2*r+9)*δ := by
    refine (h1.trans (hs.trans ht)).trans ?_
    have hh := mul_le_mul_of_nonneg_right hk (show 0 ≤ D^(r+2)*D^4*δ by positivity)
    convert hh using 1
    · ring
    · rw [← mul_assoc,← pow_add,← pow_add]
      congr 2
      omega
  have hδ' : 1/D^(2*r+9) ≤ δ :=
    (div_le_iff₀ (pow_pos hD _)).mpr (hp.trans_eq (mul_comm _ _))
  have hg := mul_le_mul hδ' (x.radius_lower j) (by positivity : 0 ≤ 1/D^(r+4)) hδ.le
  have ha := mul_le_mul_of_nonneg_right (add_one_le_exp δ) (exp_pos (v j)).le
  rw [← exp_add,show δ+v j = v i by unfold δ v; ring] at ha
  have hb : δ*exp (v j) ≤ exp (v i)-exp (v j) := by linarith only [ha]
  refine (show 1/D^(3*r+13) ≤ δ*exp (v j) from ?_).trans hb
  change (1/D^(2*r+9))*(1/D^(r+4)) ≤ δ*exp (v j) at hg
  simp only [one_div,← mul_inv,← pow_add,show (2*r+9)+(r+4)=3*r+13 by omega] at hg ⊢
  exact hg

private theorem base_inv_pos : 0 < x.degreeBase⁻¹ := inv_pos.mpr x.degreeBase_pos

private theorem base_inv_le_one : x.degreeBase⁻¹ ≤ 1 :=
  inv_le_one_of_one_le₀ ((by norm_num : (1:ℝ) ≤ 4).trans x.degreeBase_ge)

private theorem weyl_polynomial (hL : StrictAnti x.L) (joint : Bool) :
    (x.degreeBase⁻¹)^((3*r+13)*(r+2)*(r+2)) ≤ inversionWeyl joint x.inversionRadius := by
  let f (i j : Fin (r+2)) :=
    if joint = true ∨ i ≠ 0 then x.inversionRadius i-x.inversionRadius j else 1
  let b := x.degreeBase⁻¹
  have he (i : Fin (r+2)) : ∏ j ∈ Ioi i, f i j = ∏ j, if i < j then f i j else 1 := by
    have hf : (univ : Finset (Fin (r+2))).filter (fun j => i < j) = Ioi i := by
      ext j
      simp
    rw [← hf]
    exact prod_filter _ _
  change _ ≤ ∏ i, ∏ j ∈ Ioi i, f i j
  simp_rw [he]
  have hh : (∏ _i : Fin (r+2), ∏ _j : Fin (r+2), b^(3*r+13)) ≤
      ∏ i, ∏ j, if i < j then f i j else 1 := by
    apply prod_le_prod₀ (fun _ _ => prod_nonneg fun _ _ => pow_nonneg x.base_inv_pos.le _)
    intro i _
    apply prod_le_prod₀ (fun _ _ => pow_nonneg x.base_inv_pos.le _)
    intro j _
    have hb : b^(3*r+13) ≤ 1 := pow_le_one₀ x.base_inv_pos.le x.base_inv_le_one
    by_cases hij : i < j
    · rw [ite_eq_left hij]
      unfold f
      split_ifs
      · simpa only [b,inv_pow,one_div] using x.gap_polynomial hL hij
      · exact hb
    · rw [ite_eq_right hij]
      exact hb
  simpa only [prod_const,card_univ,Fintype.card_fin,← pow_mul,b] using hh

private theorem singletons_polynomial (joint : Bool) :
    (x.degreeBase⁻¹)^(r+2) ≤ inversionSingletons joint x.inversionRadius := by
  cases joint with
  | false => exact pow_le_one₀ x.base_inv_pos.le x.base_inv_le_one
  | true =>
    have hh := prod_le_prod₀ (s:=univ) (fun _ : Fin (r+2) => fun _ => x.base_inv_pos.le)
      (fun i _ => by simpa only [one_div] using x.radiusGap_lower i)
    simpa only [prod_const,card_univ,Fintype.card_fin,inversionSingletons,ite_true] using hh

private theorem radii_polynomial :
    (x.degreeBase⁻¹)^((r+4)*(r+2)) ≤ ∏ i, x.inversionRadius i := by
  have hh := prod_le_prod₀ (s:=univ) (fun _ : Fin (r+2) => fun _ =>
    pow_nonneg x.base_inv_pos.le (r+4)) (fun i _ => by
      simpa only [inv_pow,one_div] using x.radius_lower i)
  simpa only [prod_const,card_univ,Fintype.card_fin,← pow_mul] using hh

private theorem jacobian_polynomial (joint : Bool) (hL : StrictAnti x.L) (hw : x.w 0 ≤ (x.d:ℝ)^2) :
    (x.degreeBase⁻¹)^((r+4)*(r+3)) ≤ (x.z.scale joint).det := by
  let D := x.degreeBase
  have hD : 0 < D := x.degreeBase_pos
  have hD₁ : 1 ≤ D := (by norm_num : (1:ℝ) ≤ 4).trans x.degreeBase_ge
  have hN : 0 ≤ (x.d:ℝ) := Nat.cast_nonneg _
  have hND : (x.d:ℝ) ≤ D := by unfold D degreeBase; linarith
  have hsize (i : Fin (r+3)) : x.z.sizes joint i ≤ D^(r+4) := by
    cases i using Fin.cases with
    | zero =>
      rw [Saddle.sizes,Fin.cons_zero,Saddle.countSize]
      have hp : 1 ≤ D^(r+4) := one_le_pow₀ hD₁
      split_ifs
      · refine (sqrt_le_sqrt x.variance_polynomial).trans (sqrt_le_iff.mpr ⟨by positivity,?_⟩)
        simpa only [pow_two] using le_mul_of_one_le_right (by positivity : 0 ≤ D^(r+4)) hp
      · exact hp
    | succ i =>
      have hw' : x.w i ≤ x.w 0 := by
        have hi : (x.L i:ℝ) ≤ x.L 0 := Nat.cast_le.mpr (hL.antitone (Fin.zero_le i))
        unfold w
        linarith only [hi]
      have hm : x.z.mass i ≤ D^2 :=
        (div_le_self (x.z.weight_pos i).le (width_ge x.z.neg i)).trans
          ((hw'.trans hw).trans (pow_le_pow_left₀ hN hND 2))
      have hsq : √(x.z.mass i) ≤ D :=
        (sqrt_le_sqrt hm).trans_eq (sqrt_sq hD.le)
      have hwi : width x.z.v i ≤ D := (x.z.width_le i).trans (by unfold D degreeBase; linarith)
      rw [Saddle.sizes,Fin.cons_succ,Saddle.lengths]
      calc
        _ ≤ D*D := mul_le_mul hwi hsq (sqrt_nonneg _) hD.le
        _ = D^2 := (pow_two _).symm
        _ ≤ _ := pow_le_pow_right₀ hD₁ (by omega)
  have hp : (∏ i,x.z.sizes joint i) ≤ D^((r+4)*(r+3)) := by
    have hh := prod_le_prod₀ (s:=univ) (fun i _ => (x.z.sizes_pos joint i).le)
      (fun i _ => hsize i)
    simpa only [prod_const,card_univ,Fintype.card_fin,← pow_mul] using hh
  rw [x.z.scale_det,inv_pow]
  exact inv_anti₀ (prod_pos fun i _ => x.z.sizes_pos joint i) hp

private theorem normalization_polynomial (joint : Bool) :
    inversionNormalization (r:=r) joint ≤ x.degreeBase^(2*(r+3)+1) := by
  let D := x.degreeBase
  have hD : 4 ≤ D := x.degreeBase_ge
  have hD₁ : 1 ≤ D := (by norm_num : (1:ℝ) ≤ 4).trans hD
  have hπ : 0 < π := pi_pos
  have hbase : 2*π ≤ D^2 := by nlinarith only [hD,pi_lt_four,sq_nonneg (D-4)]
  have hs : √π ≤ D := by
    have hh : π ≤ D^2 := by linarith only [hbase,hπ]
    exact (sqrt_le_sqrt hh).trans_eq (sqrt_sq (zero_le_one.trans hD₁))
  cases joint with
  | false =>
    change (2*π)^(r+2)*√π ≤ _
    have hh := mul_le_mul (pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 2*π) hbase
      (r+2)) hs (sqrt_nonneg _) (by positivity)
    rw [← pow_mul,← pow_succ] at hh
    exact hh.trans (pow_le_pow_right₀ hD₁ (by omega))
  | true =>
    change (2*π)^(r+3) ≤ _
    exact (pow_le_pow_left₀ (by positivity) hbase (r+3)).trans
      (by rw [← pow_mul]; exact pow_le_pow_right₀ hD₁ (by omega))

def prefactorDegree (r : ℕ) : ℕ :=
  (r+4)*(r+2)+((3*r+13)*(r+2)*(r+2))+(r+2)+(r+4)*(r+3)+(2*(r+3)+1)

theorem inversionPrefactor_polynomial (joint : Bool) (hL : StrictAnti x.L)
    (hw : x.w 0 ≤ (x.d:ℝ)^2) :
    exp (x.inversionPressure-(if joint then (x.n:ℝ)*x.u else 0) -
      (∑ i, x.w i*x.z.v i)-2*(prefactorDegree r:ℝ)*log (x.d:ℝ)) ≤ x.inversionPrefactor joint := by
  let N := prefactorDegree r
  let b := x.degreeBase⁻¹
  let A := x.inversionPressure-(if joint then (x.n:ℝ)*x.u else 0) - ∑ i, x.w i*x.z.v i
  let B := x.inversionLeading joint*(x.z.scale joint).det/inversionNormalization (r:=r) joint
  have he : x.inversionPressure-x.inversionLogRadius joint = A+∑ i, x.z.v i := by
    simp only [inversionLogRadius,A,w,add_mul,one_mul,sum_add_distrib]
    ring
  have hNorm := inv_anti₀ (inversionNormalization_pos (r:=r) joint) (x.normalization_polynomial joint)
  rw [← inv_pow] at hNorm
  have hB : b^N ≤ (∏ i,x.inversionRadius i)*B := by
    have hb := x.base_inv_pos.le
    have h₁ := mul_le_mul (x.radii_polynomial) (x.weyl_polynomial hL joint)
      (pow_nonneg hb _) (prod_nonneg (fun i _ => (exp_pos (x.z.v i)).le))
    have h₂ := mul_le_mul h₁ (x.singletons_polynomial joint) (pow_nonneg hb _)
      (mul_nonneg (prod_nonneg (fun i _ => (exp_pos (x.z.v i)).le))
        (x.inversionWeyl_pos joint).le)
    have h₃ := mul_le_mul h₂ (x.jacobian_polynomial joint hL hw) (pow_nonneg hb _)
      (mul_nonneg (mul_nonneg (prod_nonneg (fun i _ => (exp_pos (x.z.v i)).le))
        (x.inversionWeyl_pos joint).le) (x.inversionSingletons_pos joint).le)
    have h₄ := mul_le_mul h₃ hNorm (pow_nonneg hb _)
      (mul_nonneg (mul_nonneg (mul_nonneg (prod_nonneg (fun i _ => (exp_pos (x.z.v i)).le))
        (x.inversionWeyl_pos joint).le) (x.inversionSingletons_pos joint).le) (x.z.scale_pos joint).le)
    simp only [←pow_add] at h₄
    exact h₄.trans_eq (by unfold B inversionLeading; ring)
  have hd : (2:ℝ) ≤ x.d := by exact_mod_cast x.degree_ge
  have hdd : 0 < (x.d:ℝ) := zero_lt_two.trans_le hd
  have hD : x.degreeBase ≤ (x.d:ℝ)^2 := by unfold degreeBase; nlinarith only [hd,sq_nonneg ((x.d:ℝ)-2)]
  have hpow := pow_le_pow_left₀ (inv_nonneg.mpr (sq_nonneg (x.d:ℝ)))
    (inv_anti₀ x.degreeBase_pos hD) N
  change exp (A-2*(N:ℝ)*log (x.d:ℝ)) ≤ _
  have hlog : exp (-(2*(N:ℝ)*log (x.d:ℝ))) = (((x.d:ℝ)^2)⁻¹)^N := by
    rw [show -(2*(N:ℝ)*log (x.d:ℝ)) = -(N:ℝ)*log ((x.d:ℝ)^2) by
      rw [log_pow]; push_cast; ring,neg_mul,exp_neg,exp_nat_mul,exp_log (sq_pos_of_pos hdd),inv_pow]
  rw [sub_eq_add_neg,exp_add,hlog,inversionPrefactor,he,exp_add,exp_sum]
  have hh := mul_le_mul_of_nonneg_left (hpow.trans hB) (exp_pos A).le
  exact hh.trans_eq (by unfold B inversionRadius; ring)

end
end Foulkes.FixedScale.Spatial.Sample
