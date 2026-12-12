import Foulkes.FixedScale.Diagonal.Weighted
import Foulkes.FixedScale.Diagonal.ShiftLoad

namespace Foulkes.FixedScale.Diagonal
open Finset Real Filter Topology Foulkes.Finite LargeBox
noncomputable section

variable {r n d : ℕ} {x : Configuration r} {A T Θ δ : ℝ}

def tiltedDensity (p t : ℝ) := (t*p)/(1-t*p)

theorem tilted_eq (u v : ℝ) :
    tiltedDensity (exp u) (exp v) = binaryDensity (u+v) := by
  simp [tiltedDensity,binaryDensity,exp_add,mul_comm]

theorem tilted_sub {p q t : ℝ} (hp : t*p < 1) (hq : t*q < 1) :
    tiltedDensity p t-tiltedDensity q t = (t*(p-q))/((1-t*p)*(1-t*q)) := by
  have hp' := (sub_pos.mpr hp).ne'
  have hq' := (sub_pos.mpr hq).ne'
  unfold tiltedDensity
  field_simp
  ring

theorem tilted_param_lower {p t s : ℝ} (hp : 0 ≤ p) (ht : 0 ≤ t)
    (hts : t ≤ s) (hs : s*p < 1) :
    p*(s-t) ≤ tiltedDensity p s-tiltedDensity p t := by
  have htp := (mul_le_mul_of_nonneg_right hts hp).trans_lt hs
  have hsp := sub_pos.mpr hs
  have htp' := sub_pos.mpr htp
  have he : tiltedDensity p s-tiltedDensity p t = (p*(s-t))/((1-s*p)*(1-t*p)) := by
    have hu := tilted_sub (p:=s) (q:=t) (t:=p) (by rwa [mul_comm]) (by rwa [mul_comm])
    unfold tiltedDensity at hu ⊢
    simpa only [mul_comm p s,mul_comm p t] using hu
  rw [he]
  exact le_div_self (mul_nonneg hp (sub_nonneg.mpr hts)) (mul_pos hsp htp')
    ((mul_le_of_le_one_right hsp.le (sub_le_self _ (mul_nonneg ht hp))).trans
      (sub_le_self _ (mul_nonneg (ht.trans hts) hp)))

theorem tilted_abs_sub {p q t : ℝ} (hA : 1 ≤ A) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hp0 : 0 ≤ p) (hq0 : 0 ≤ q) (hp : p ≤ exp (-A⁻¹)) (hq : q ≤ exp (-A⁻¹)) :
    |tiltedDensity p t-tiltedDensity q t| ≤ t * (poleGap A)⁻¹^2 * |p-q| := by
  have hpg := poleGap_pos hA
  have hp' : poleGap A ≤ 1-t*p := sub_le_sub_left ((mul_le_of_le_one_left hp0 ht').trans hp) _
  have hq' : poleGap A ≤ 1-t*q := sub_le_sub_left ((mul_le_of_le_one_left hq0 ht').trans hq) _
  rw [tilted_sub (sub_pos.mp (hpg.trans_le hp')) (sub_pos.mp (hpg.trans_le hq')),
    abs_div, abs_mul, abs_of_nonneg ht, abs_of_pos (mul_pos (hpg.trans_le hp') (hpg.trans_le hq'))]
  refine (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hpg) ?_).trans_eq ?_
  · rw [pow_two]
    exact mul_le_mul hp' hq' hpg.le (hpg.trans_le hp').le
  · rw [div_eq_mul_inv,inv_pow]
    ring

def shiftedRow (r b d : ℕ) (P : (Fin r → ℕ) → ℕ → ℝ) (i : Fin r) (t : ℝ) :=
  tableSum r b d (fun f j => ((f i:ℝ)+1) * tiltedDensity (P f j) t)

theorem shiftedRow_load (z : Saddle x n d) {b : ℕ} (hb : d-1 ≤ b) (i : Fin (r+1)) :
    shiftedRow (r+1) b (d-1) (expAt z) i (exp (z.v i.succ.succ)) =
      weight x i.succ.succ := by
  rw [load_shifted z hb i]
  simp only [shiftedRow,expAt,tilted_eq]

theorem shiftedRow_param {k b e : ℕ} (P : (Fin k → ℕ) → ℕ → ℝ) (i : Fin k)
    {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s)
    (hP : ∀ f j, 0 ≤ P f j) (htP : ∀ f j, t*P f j < 1) (hsP : ∀ f j, s*P f j < 1) :
    |s-t| * tableSum k b e (fun f j => ((f i:ℝ)+1) * P f j) ≤
      |shiftedRow k b e P i s-shiftedRow k b e P i t| := by
  wlog hts : t ≤ s generalizing t s
  · rw [abs_sub_comm s t, abs_sub_comm (shiftedRow k b e P i s) _]
    exact this hs ht hsP htP (le_of_not_ge hts)
  rw [abs_of_nonneg (sub_nonneg.mpr hts)]
  refine le_trans ?_ (le_abs_self _)
  unfold shiftedRow
  rw [← table_sub,← table_mul]
  apply table_le
  intro f _ j _
  simp only [← mul_sub]
  have hh := mul_le_mul_of_nonneg_left (tilted_param_lower (hP f j) ht hts (hsP f j))
    (show 0 ≤ (f i:ℝ)+1 by positivity)
  linarith only [hh]

theorem shiftedRow_count (hs : Controls (src x) A T Θ δ) (i : Fin (r+1)) :
    (x.a:ℝ) * exp (-T-Θ) ≤ tableSum (r+1) x.b (x.b-1)
      (fun f j => ((f i:ℝ)+1) * expAt (src x) f j) := by
  let F (f : Fin (r+1) → ℕ) (j : ℕ) := ((f i:ℝ)+1) * expAt (src x) f j
  have hr := table_ray_le (d:=x.b-1) F (fun f j => by unfold F expAt; positivity)
    (Color.zero_mem (r:=r+1) (b:=x.b))
  have hpos : 0 < x.b := (by have := x.a_ge_two; have := x.a_le_b; omega)
  have hdeg : x.b-1+1 = x.b := by omega
  rw [Color.size_zero,tsub_zero,hdeg] at hr
  refine le_trans ?_ ((sum_le_sum_of_subset_of_nonneg (range_mono x.a_le_b)
    (fun f _ _ => by unfold F expAt; positivity)).trans hr)
  rw [show (x.a:ℝ) * exp (-T-Θ) = ∑ _j ∈ range x.a, exp (-T-Θ) by simp]
  apply sum_le_sum
  intro j hj
  simp only [F,Pi.zero_apply,Nat.cast_zero,zero_add,one_mul,expAt]
  exact exp_le_exp.mpr (ray_lower _ hs (mem_range.mp hj).le)

def tailRatio (x : Configuration r) (i : Fin (r+1)) :=
  exp ((src x).v i.succ.succ) / exp ((tgt x).v i.succ.succ)

theorem tailRatio_bound (hs : Controls (src x) A T Θ δ)
    (ht : Controls (tgt x) A T Θ δ) (hδ : 0 < δ) (i : Fin (r+1)) :
    |tailRatio x i-1| ≤ exp (T+Θ) * ((poleGap A)⁻¹^2 *
      (weightedExpDelta x (x.a-1) i / x.a) +
      (poleGap A)⁻¹ * momentConstant (r+1) δ 1 * (((x.b:ℝ)-x.a)/x.a)) := by
  let P := expAt (src x)
  let Q := expAt (tgt x)
  let R := exp ((src x).v i.succ.succ)
  let S := exp ((tgt x).v i.succ.succ)
  let D := (poleGap A)⁻¹
  have hR : 0 < R := exp_pos _
  have hS : 0 < S := exp_pos _
  have hR1 : R ≤ 1 := exp_le_one_iff.mpr ((src x).v_nonpos _)
  have hS1 : S ≤ 1 := exp_le_one_iff.mpr ((tgt x).v_nonpos _)
  have hP f j : 0 ≤ P f j := (exp_pos _).le
  have hQ f j : 0 ≤ Q f j := (exp_pos _).le
  have hpole := poleGap_pos hs.regular.one
  have hlow f j : poleGap A ≤ 1-S*P f j :=
    sub_le_sub_left ((mul_le_of_le_one_left (hP f j) hS1).trans (expAt_pole _ hs _ _)) _
  have hps f j : S*P f j < 1 := sub_pos.mp (hpole.trans_le (hlow f j))
  have hpr f j : R*P f j < 1 := sub_pos.mp (hpole.trans_le
    (sub_le_sub_left ((mul_le_of_le_one_left (hP f j) hR1).trans (expAt_pole _ hs _ _)) _))
  have hcommon : |shiftedRow (r+1) x.b (x.a-1) P i S -
      shiftedRow (r+1) x.b (x.a-1) Q i S| ≤ S*D^2 * weightedExpDelta x (x.a-1) i := by
    unfold shiftedRow weightedExpDelta
    rw [← table_sub, ← table_mul]
    refine (table_abs_le _).trans ?_
    apply table_le
    intro f _ j _
    have hf : 0 ≤ (f i:ℝ)+1 := by positivity
    rw [← mul_sub,abs_mul,abs_of_nonneg hf]
    exact (mul_le_mul_of_nonneg_left (tilted_abs_sub hs.regular.one hS.le hS1 (hP f j) (hQ f j)
      (expAt_pole _ hs _ _) (expAt_pole _ ht _ _)) hf).trans_eq (by unfold D; ring)
  let F (f : Fin (r+1) → ℕ) (j : ℕ) := ((f i:ℝ)+1) * tiltedDensity (P f j) S
  let M := S*D*((2/δ)^1 * (Nat.factorial 1 : ℝ) * exp (δ/2))
  have hmajor (f : Fin (r+1) → ℕ) (j : ℕ) :
      |F f j| ≤ M * exp (-(δ/2*Color.size f)) := by
    have hf : (f i:ℝ)+1 ≤ 1+Color.size f := by
      have hh : (f i:ℝ) ≤ Color.size f := Nat.cast_le.mpr
        (single_le_sum (f:=f) (fun _ _ => Nat.zero_le _) (mem_univ i))
      linarith only [hh]
    have htilt : tiltedDensity (P f j) S ≤ S*D*exp (-(δ*Color.size f)) := by
      unfold tiltedDensity D
      rw [mul_right_comm,← div_eq_mul_inv]
      exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (expAt_geom _ hs _ _) hS.le)
        hpole (hlow f j)
    have hnon : 0 ≤ tiltedDensity (P f j) S :=
      div_nonneg (mul_nonneg hS.le (hP f j)) (sub_pos.mpr (hps f j)).le
    rw [abs_of_nonneg (mul_nonneg (by positivity) hnon : 0 ≤ F f j)]
    have hg := polynomial_geom hδ 1 (Nat.cast_nonneg (α:=ℝ) (Color.size f))
    simp only [pow_one] at hg
    calc
      F f j ≤ (1+Color.size f)*(S*D*exp (-(δ*Color.size f))) :=
        mul_le_mul hf htilt hnon (by positivity)
      _ = S*D*((1+Color.size f)*exp (-(δ*Color.size f))) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hg (by unfold D; positivity)).trans_eq (by unfold M; ring)
  have ha : x.a-1 ≤ x.b-1 := Nat.sub_le_sub_right x.a_le_b _
  have hh := strip_abs_le (b:=x.b) (half_pos hδ) (show 0 ≤ M by unfold M D; positivity)
    ha F (fun f j _ => hmajor f j)
  have hab : x.b-1-(x.a-1) = x.b-x.a := by have := x.a_ge_two; have := x.a_le_b; omega
  rw [hab,Nat.cast_sub x.a_le_b] at hh
  have hstrip : |shiftedRow (r+1) x.b (x.b-1) P i S -
      shiftedRow (r+1) x.b (x.a-1) P i S| ≤
      S*D*momentConstant (r+1) δ 1 * ((x.b:ℝ)-x.a) := by
    change |tableSum (r+1) x.b (x.b-1) F-tableSum (r+1) x.b (x.a-1) F| ≤ _
    rw [table_split ha,add_sub_cancel_left]
    exact hh.trans_eq (by unfold M momentConstant; ring)
  have htest := shiftedRow_param (b:=x.b) (e:=x.b-1) P i hR.le hS.le hP hpr hps
  have hsrc : shiftedRow (r+1) x.b (x.b-1) P i R = weight x i.succ.succ :=
    shiftedRow_load (src x) (Nat.sub_le _ _) i
  have htgt : shiftedRow (r+1) x.b (x.a-1) Q i S = weight x i.succ.succ :=
    shiftedRow_load (tgt x) ((Nat.sub_le _ _).trans x.a_le_b) i
  rw [hsrc,← htgt] at htest
  have hf := (mul_le_mul_of_nonneg_left (shiftedRow_count hs i) (abs_nonneg (S-R))).trans
    (htest.trans ((abs_sub_le _ (shiftedRow (r+1) x.b (x.a-1) P i S) _).trans
      (add_le_add hstrip hcommon)))
  have he : exp (-T-Θ)*exp (T+Θ) = 1 := by
    rw [← exp_add,show -T-Θ+(T+Θ) = 0 by ring,exp_zero]
  let B := D^2 * (weightedExpDelta x (x.a-1) i / x.a) +
    D * momentConstant (r+1) δ 1 * (((x.b:ℝ)-x.a) / x.a)
  have hB : B*(x.a:ℝ) = D^2 * weightedExpDelta x (x.a-1) i +
      D * momentConstant (r+1) δ 1 * ((x.b:ℝ)-x.a) := by
    unfold B
    rw [add_mul,mul_assoc,mul_assoc, div_mul_cancel₀ _ x.a_pos.ne', div_mul_cancel₀ _ x.a_pos.ne']
  change |R/S-1| ≤ exp (T+Θ) * B
  rw [show R/S-1=(R-S)/S by rw [sub_div,div_self hS.ne'], abs_div, abs_of_pos hS, div_le_iff₀ hS]
  apply le_of_mul_le_mul_right _ (mul_pos x.a_pos (exp_pos (-T-Θ)))
  calc
    _ ≤ S * D * momentConstant (r+1) δ 1 * ((x.b:ℝ)-x.a) +
        S * D^2 * weightedExpDelta x (x.a-1) i := by rwa [abs_sub_comm R S]
    _ = S*(B*(x.a:ℝ)) := by rw [hB]; ring
    _ = _ := by
      rw [show exp (T+Θ)*B*S*((x.a:ℝ)*exp (-T-Θ)) =
          (exp (-T-Θ)*exp (T+Θ)) * (S*(B*(x.a:ℝ))) by ring, he,one_mul]

variable {s : CaseSequence r}

theorem weightedExpDelta_vanish (h : ∀ᶠ t in atTop,
    Controls (src (s t)) A T Θ δ ∧ Controls (tgt (s t)) A T Θ δ)
    (hδ : 0 < δ) (he : Tendsto (fun t => energy (s t)/(s t).a) atTop (𝓝 0))
    (i : Fin (r+1)) :
    Tendsto (fun t => weightedExpDelta (s t) ((s t).a-1) i / (s t).a) atTop (𝓝 0) := by
  let M := momentConstant (r+1) δ 2
  have hM : 0 ≤ M := by
    have hp : 0 < 1-exp (-(δ/2)) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith only [hδ]))
    unfold M momentConstant
    positivity
  have hh := (he.mul_const M).sqrt
  simp only [zero_mul,Real.sqrt_zero] at hh
  refine squeeze_zero_norm' ?_ hh
  filter_upwards [h] with t ht
  let x := s t
  have hW : 0 ≤ weightedExpDelta x (x.a-1) i :=
    table_nonneg _ fun f _ => mul_nonneg (by positivity) (abs_nonneg _)
  have hc : ((x.a-1:ℕ):ℝ)+1 = x.a := by
    exact_mod_cast (show x.a-1+1 = x.a by have := x.a_ge_two; omega)
  have hq := weightedExpDelta_sq ht.1 ht.2 hδ (Nat.sub_le x.a 1) i
  rw [hc] at hq
  change ‖weightedExpDelta x (x.a-1) i / x.a‖ ≤ _
  rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg hW x.a_pos.le),Real.le_sqrt
    (div_nonneg hW x.a_pos.le) (mul_nonneg (div_nonneg (energy_nonneg x) x.a_pos.le) hM),
    div_pow,div_le_iff₀ (sq_pos_of_pos x.a_pos)]
  refine hq.trans_eq ?_
  change energy x * (x.a:ℝ) * M = energy x / x.a * M * (x.a:ℝ)^2
  field_simp

theorem tailRatio_limit (h : ∀ᶠ t in atTop,
    Controls (src (s t)) A T Θ δ ∧ Controls (tgt (s t)) A T Θ δ)
    (hδ : 0 < δ) (he : Tendsto (fun t => energy (s t)/(s t).a) atTop (𝓝 0))
    (hratio : Tendsto (fun t => ((s t).b:ℝ)/(s t).a) atTop (𝓝 1)) (i : Fin (r+1)) :
    Tendsto (fun t => tailRatio (s t) i) atTop (𝓝 1) := by
  have hv := weightedExpDelta_vanish h hδ he i
  have hrate := ((hv.const_mul ((poleGap A)⁻¹^2)).add
    ((degreeGap_vanish hratio).const_mul ((poleGap A)⁻¹ * momentConstant (r+1) δ 1))).const_mul
      (exp (T+Θ))
  simp only [mul_zero,add_zero] at hrate
  have hdiff : Tendsto (fun t => tailRatio (s t) i-1) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hrate
    filter_upwards [h] with t ht
    rw [Real.norm_eq_abs]
    exact tailRatio_bound ht.1 ht.2 hδ i
  simpa only [zero_add,sub_add_cancel] using hdiff.add_const 1

theorem tailLog_vanish (h : ∀ᶠ t in atTop,
    Controls (src (s t)) A T Θ δ ∧ Controls (tgt (s t)) A T Θ δ)
    (hδ : 0 < δ) (he : Tendsto (fun t => energy (s t)/(s t).a) atTop (𝓝 0))
    (hratio : Tendsto (fun t => ((s t).b:ℝ)/(s t).a) atTop (𝓝 1)) (i : Fin (r+1)) :
    Tendsto (fun t => (src (s t)).v i.succ.succ-(tgt (s t)).v i.succ.succ) atTop (𝓝 0) := by
  have hl := (continuousAt_log one_ne_zero).tendsto.comp (tailRatio_limit h hδ he hratio i)
  simpa only [Function.comp_def,log_one,tailRatio,← exp_sub,log_exp] using hl

end
end Foulkes.FixedScale.Diagonal
