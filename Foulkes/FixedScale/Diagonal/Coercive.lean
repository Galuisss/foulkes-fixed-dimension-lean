import Foulkes.FixedScale.Diagonal.Energy

namespace Foulkes.FixedScale.Diagonal
open Finset Real Filter Topology Foulkes.Finite LargeBox
noncomputable section

variable {r n d : ℕ} {x : Configuration r} {A C T Θ δ : ℝ}

def poleGap (A : ℝ) : ℝ := 1-exp (-A⁻¹)

theorem poleGap_pos (hA : 1 ≤ A) : 0 < poleGap A :=
  sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos (inv_pos.mpr (zero_lt_one.trans_le hA))))

theorem density_geom (z : Saddle x n d) (h : Controls z A T Θ δ)
    (f : Fin (r+1) → ℕ) (j : ℕ) :
    binaryDensity (logAt z f j) ≤ (poleGap A)⁻¹ * exp (-(δ * Color.size f)) := by
  have hu := logAt_upper z h f j
  have ha := inv_pos.mpr (zero_lt_one.trans_le h.regular.one)
  have hs : logAt z f j ≤ z.u := by
    rw [logAt,logAtom_eq]
    exact add_le_of_nonpos_right
      (sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (z.v_nonpos _))
  have hg := hs.trans h.regular.pole
  unfold binaryDensity
  rw [mul_comm, ← div_eq_mul_inv]
  exact div_le_div₀ (exp_pos _).le (exp_le_exp.mpr (by linarith only [hu,ha]))
    (poleGap_pos h.regular.one) (sub_le_sub_left (exp_le_exp.mpr hg) _)

theorem polynomial_geom (hδ : 0 < δ) (p : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    (1+s)^p * exp (-(δ*s)) ≤ ((2/δ)^p * p.factorial * exp (δ/2)) * exp (-(δ/2*s)) := by
  have hp := pow_div_factorial_le_exp ((1+s)/(2/δ))
    (div_nonneg (by positivity) (by positivity)) p
  rw [div_pow, div_div] at hp
  have hp' := (div_le_iff₀ (by positivity : 0 < (2/δ)^p * (p.factorial:ℝ))).mp hp
  have he : (1+s)/(2/δ) = δ/2 + δ/2*s := by field_simp
  refine (mul_le_mul_of_nonneg_right hp' (exp_pos _).le).trans_eq ?_
  rw [he]
  calc
    _ = ((2/δ)^p * p.factorial) * exp ((δ/2 + δ/2*s) + -(δ*s)) := by rw [exp_add ((δ/2 + δ/2*s)), exp_add (δ/2)]; ring
    _ = _ := by rw [show (δ/2 + δ/2*s) + -(δ*s) = δ/2 + -(δ/2*s) by ring, exp_add]; ring

def energyConstant (r : ℕ) (A C T Θ δ : ℝ) :=
  T + ((T+C*Θ+log (Saddle.radiusConstant A C)) * (poleGap A)⁻¹ *
    ((2/δ)^1 * (Nat.factorial 1 : ℝ) * exp (δ/2))) * ((1-exp (-(δ/2)))⁻¹)^(r+1)

theorem energy_bound (hs : Controls (src x) A T Θ δ) (ht : Controls (tgt x) A T Θ δ)
    (hC : 1 ≤ C) (hb : (x.b:ℝ) ≤ C*x.a) (hδ : 0 < δ) :
    energy x ≤ energyConstant r A C T Θ δ * ((x.b:ℝ)-x.a) := by
  have hT : 0 ≤ T := by linarith only [hs.count,(src x).data.1]
  have hΘ : 0 ≤ Θ := (mul_nonneg (Color.tilt_nonneg (src x)) x.a_pos.le).trans hs.head
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  let L := log (Saddle.radiusConstant A C)
  let K := T+C*Θ+L
  let M := K * (poleGap A)⁻¹ * ((2/δ)^1 * (Nat.factorial 1 : ℝ) * exp (δ/2))
  have hL : 0 ≤ L := log_nonneg (Saddle.radiusConstant_ge hs.regular.one hC)
  have hpg := poleGap_pos hs.regular.one
  have hM : 0 ≤ M := by unfold M K; positivity
  have hh (f : Fin (r+1) → ℕ) (j : ℕ) (hj : j ≤ x.b) :
      |changeLog x f j * binaryDensity (logAt (src x) f j)| ≤ M * exp (-(δ/2 * Color.size f)) := by
    have hD := Color.density_nonneg (logAt_neg (src x) f j)
    have hu := changeLog_bound hs ht hC hb f hj
    have hsum : T+C*Θ+L*(Color.size f:ℝ) ≤ K*(1+Color.size f) := by
      have hl := mul_nonneg (add_nonneg hT (mul_nonneg hC0 hΘ)) (Nat.cast_nonneg (α:=ℝ) (Color.size f))
      unfold K
      linarith only [hl,hL]
    rw [abs_mul,abs_of_nonneg hD]
    refine (mul_le_mul (hu.trans hsum) (density_geom _ hs f j) hD (by positivity)).trans ?_
    have hg := polynomial_geom hδ 1 (Nat.cast_nonneg (α:=ℝ) (Color.size f))
    simp only [pow_one] at hg
    calc
      _ = (K*(poleGap A)⁻¹)*((1+Color.size f)*exp (-(δ*Color.size f))) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hg
        (show 0 ≤ K*(poleGap A)⁻¹ by unfold K; positivity)).trans_eq (by unfold M; ring)
  have hs' := strip_abs_le (b:=x.b) (half_pos hδ) hM x.a_le_b _ hh
  rw [Nat.cast_sub x.a_le_b] at hs'
  rw [energy_eq]
  have hzm : |changeLog x 0 0| ≤ T := by
    simp only [changeLog,logAt,logAtom,Color.parameter_zero,Nat.cast_zero,mul_zero,sub_zero]
    exact abs_le.mpr ⟨by linarith only [hs.count,(tgt x).data.1],
      by linarith only [ht.count,(src x).data.1]⟩
  have hgap : 0 ≤ (x.b:ℝ)-x.a := sub_nonneg.mpr (Nat.cast_le.mpr x.a_le_b)
  have hhead := mul_le_mul_of_nonneg_right ((neg_le_abs _).trans hzm) hgap
  have hstrip := (neg_le_abs _).trans hs'
  unfold energyConstant
  change _ ≤ (T + M * ((1-exp (-(δ/2)))⁻¹)^(r+1))*_
  linarith only [hhead,hstrip]

theorem ray_l2_le (a : ℕ) (ha : 2 ≤ a) (u v : ℝ) :
    (a:ℝ)*(u^2+((a:ℝ)*v)^2) ≤ 72 * ∑ j ∈ range a, (u+(j:ℝ)*v)^2 := by
  let k := a/2
  let W (j : ℕ) := (u+(j:ℝ)*v)^2
  let S := ∑ j ∈ range a, W j
  have hk : 0 < k := by dsimp [k]; omega
  have hka : 2*k ≤ a ∧ a ≤ 3*k := by dsimp [k] at hk ⊢; omega
  have hle : (∑ j ∈ range k, W j) + (∑ j ∈ range k, W (k+j)) ≤ S := by
    rw [← sum_range_add]
    exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun _ _ _ => sq_nonneg _)
  have hpair (j : ℕ) : ((k:ℝ)*v)^2 ≤ 2*(W j+W (k+j)) := by
    dsimp [W]
    push_cast
    nlinarith only [sq_nonneg ((u+(j:ℝ)*v)+(u+((k:ℝ)+(j:ℝ))*v))]
  have hkv : (k:ℝ)*((k:ℝ)*v)^2 ≤ 2*S := by
    have he := sum_le_sum (s:=range k) (fun j _ => hpair j)
    rw [sum_const, card_range, nsmul_eq_mul, ← mul_sum, sum_add_distrib] at he
    linarith only [he,hle]
  have hp (j : ℕ) (hj : j ∈ range k) : u^2 ≤ 2*W j+2*((k:ℝ)*v)^2 := by
    have hm : (j:ℝ)^2 ≤ (k:ℝ)^2 := pow_le_pow_left₀ (Nat.cast_nonneg _)
      (Nat.cast_le.mpr (mem_range.mp hj).le) 2
    have hs := mul_le_mul_of_nonneg_right hm (sq_nonneg v)
    dsimp [W]
    nlinarith only [hs,sq_nonneg (u+2*(j:ℝ)*v)]
  have hku : (k:ℝ)*u^2 ≤ 6*S := by
    have he := sum_le_sum (s:=range k) (fun j hj => hp j hj)
    rw [sum_const, card_range, nsmul_eq_mul, sum_add_distrib, ← mul_sum,
      sum_const, card_range, nsmul_eq_mul] at he
    have hn : 0 ≤ ∑ j ∈ range k, W (k+j) := sum_nonneg fun _ _ => sq_nonneg _
    linarith only [he,hkv,hle,hn]
  have ha' : (a:ℝ) ≤ 3*(k:ℝ) := by exact_mod_cast hka.2
  have hka' := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) a) ha' 2
  have hquad : ((a:ℝ)*v)^2 ≤ 9*((k:ℝ)*v)^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right hka' (sq_nonneg v)]
  have h₁ := mul_le_mul_of_nonneg_right ha' (sq_nonneg u)
  have h₂ := mul_le_mul ha' hquad (sq_nonneg ((a:ℝ)*v)) (by positivity : 0 ≤ 3*(k:ℝ))
  linarith only [h₁,h₂,hku,hkv]

theorem dense_bound (hs : Controls (src x) A T Θ δ) (ht : Controls (tgt x) A T Θ δ) :
    (x.a:ℝ)*(((src x).u-(tgt x).u)^2 +
      ((x.a:ℝ)*(Color.tilt (src x).v-Color.tilt (tgt x).v))^2) ≤
      72 * exp (T+Θ) * energy x := by
  let F (f : Fin (r+1) → ℕ) (j : ℕ) := discrepancy (logAt (src x) f j) (logAt (tgt x) f j)
  have hray := table_ray_le (d:=x.a) F
    (fun f j => discrepancy_nonneg (logAt_neg _ f j) (logAt_neg _ f j))
    (Color.zero_mem (r:=r+1) (b:=x.b))
  simp only [Color.size_zero,tsub_zero] at hray
  have hcomp :
      ∑ j ∈ range x.a, exp (-T-Θ) * (changeLog x 0 j)^2 ≤ ∑ j ∈ range x.a, F 0 j := by
    apply sum_le_sum
    intro j hj
    have hsj := ray_lower (src x) hs (mem_range.mp hj).le
    have htj := ray_lower (tgt x) ht (mem_range.mp hj).le
    exact (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (le_min hsj htj)) (sq_nonneg _)).trans
      (exp_min_mul_sq_le (logAt_neg _ _ _) (logAt_neg _ _ _))
  have hsum := hcomp.trans ((sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_succ _))
    (fun j _ _ => discrepancy_nonneg (logAt_neg (src x) 0 j) (logAt_neg (tgt x) 0 j))).trans hray)
  rw [← mul_sum] at hsum
  have hlim : ∑ j ∈ range x.a, (changeLog x 0 j)^2 ≤ exp (T+Θ)*energy x := by
    apply le_of_mul_le_mul_left _ (exp_pos (-T-Θ))
    rw [← mul_assoc, ← exp_add, show -T-Θ+(T+Θ)=0 by ring,exp_zero,one_mul]
    exact hsum
  have hlog (j : ℕ) : changeLog x 0 j =
      (src x).u-(tgt x).u+(j:ℝ)*(-(Color.tilt (src x).v-Color.tilt (tgt x).v)) := by
    simp only [changeLog,logAt,logAtom,Color.parameter_zero]
    ring
  have hh := ray_l2_le x.a x.a_ge_two ((src x).u-(tgt x).u)
    (-(Color.tilt (src x).v-Color.tilt (tgt x).v))
  simp only [← hlog] at hh
  simpa only [mul_neg,neg_sq,mul_assoc] using hh.trans (mul_le_mul_of_nonneg_left hlim
    (show (0:ℝ) ≤ 72 by norm_num))

variable {s : CaseSequence r}

theorem degreeGap_vanish
    (h : Tendsto (fun t => ((s t).b:ℝ)/(s t).a) atTop (𝓝 1)) :
    Tendsto (fun t => (((s t).b:ℝ)-(s t).a)/(s t).a) atTop (𝓝 0) := by
  have ht := h.sub_const 1
  simp only [sub_self] at ht
  refine ht.congr (fun t => ?_)
  rw [sub_div, div_self (s t).a_pos.ne']

theorem energy_vanish (h : ∀ᶠ t in atTop,
    Controls (src (s t)) A T Θ δ ∧ Controls (tgt (s t)) A T Θ δ)
    (hC : 1 ≤ C) (hb : ∀ᶠ t in atTop, ((s t).b:ℝ) ≤ C*(s t).a) (hδ : 0 < δ)
    (hratio : Tendsto (fun t => ((s t).b:ℝ)/(s t).a) atTop (𝓝 1)) :
    Tendsto (fun t => energy (s t)/(s t).a) atTop (𝓝 0) := by
  have hu := (degreeGap_vanish hratio).const_mul (energyConstant r A C T Θ δ)
  simp only [mul_zero] at hu
  refine squeeze_zero' (Eventually.of_forall fun t => div_nonneg (energy_nonneg _) (s t).a_pos.le) ?_ hu
  filter_upwards [h,hb] with t hz ht
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (energy_bound hz.1 hz.2 hC ht hδ) (s t).a_pos.le

theorem dense_vanish (h : ∀ᶠ t in atTop,
    Controls (src (s t)) A T Θ δ ∧ Controls (tgt (s t)) A T Θ δ)
    (he : Tendsto (fun t => energy (s t)/(s t).a) atTop (𝓝 0)) :
    Tendsto (fun t => (src (s t)).u-(tgt (s t)).u) atTop (𝓝 0) ∧
    Tendsto (fun t => ((s t).a:ℝ)*(Color.tilt (src (s t)).v-Color.tilt (tgt (s t)).v))
      atTop (𝓝 0) := by
  have hlim := he.const_mul (72 * exp (T+Θ))
  simp only [mul_zero] at hlim
  have hbound : ∀ᶠ t in atTop, ((src (s t)).u-(tgt (s t)).u)^2 +
      (((s t).a:ℝ)*(Color.tilt (src (s t)).v-Color.tilt (tgt (s t)).v))^2 ≤
      (72 * exp (T+Θ)) * (energy (s t)/(s t).a) := by
    filter_upwards [h] with t ht
    rw [← mul_div_assoc,le_div_iff₀ (s t).a_pos,mul_comm _ ((s t).a:ℝ)]
    exact dense_bound ht.1 ht.2
  have hlim' := hlim.sqrt
  simp only [Real.sqrt_zero] at hlim'
  have hp (t : ℕ) : 0 ≤ (72 * exp (T+Θ)) * (energy (s t)/(s t).a) :=
    mul_nonneg (by positivity) (div_nonneg (energy_nonneg _) (s t).a_pos.le)
  refine ⟨squeeze_zero_norm' ?_ hlim', squeeze_zero_norm' ?_ hlim'⟩
  · filter_upwards [hbound] with t ht
    rw [Real.norm_eq_abs,Real.le_sqrt (abs_nonneg _) (hp t),sq_abs]
    linarith only [ht,sq_nonneg (((s t).a:ℝ)*(Color.tilt (src (s t)).v-Color.tilt (tgt (s t)).v))]
  · filter_upwards [hbound] with t ht
    rw [Real.norm_eq_abs,Real.le_sqrt (abs_nonneg _) (hp t),sq_abs]
    linarith only [ht,sq_nonneg ((src (s t)).u-(tgt (s t)).u)]

end
end Foulkes.FixedScale.Diagonal
