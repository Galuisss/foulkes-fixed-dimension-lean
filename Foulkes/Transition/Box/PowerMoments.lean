import Foulkes.Transition.Box.Moments

namespace Foulkes.FixedScale.Transition.Box
open Finset Foulkes.Finite Real
open scoped Classical
noncomputable section

variable {r d : ℕ}

def supportCoefficient (c U : ℝ) (k : ℕ) : ℝ :=
  U*exp c*((4/c)^k*k.factorial)*(2/c)

theorem geometric_tail_le {a : ℝ} (ha : 0 < a) (d : ℕ) :
    ∑ n ∈ range d, exp (-a)^ (n+1) ≤ 1/a := by
  let q := exp (-a)
  have hq : 0 < q := exp_pos _
  have hq1 : q < 1 := exp_lt_one_iff.mpr (neg_neg_of_pos ha)
  have hs := (summable_geometric_of_lt_one hq.le hq1).sum_le_tsum (range d) (fun n _ => pow_nonneg hq.le n)
  rw [tsum_geometric_of_lt_one hq.le hq1] at hs
  change ∑ n ∈ range d, q^(n+1) ≤ _
  simp_rw [pow_succ',← mul_sum]
  refine (mul_le_mul_of_nonneg_left hs hq.le).trans ?_
  have he : q*(1-q)⁻¹ = (exp a-1)⁻¹ := by
    have hd := (sub_pos.mpr hq1).ne'
    have he := (sub_pos.mpr (one_lt_exp_iff.mpr ha)).ne'
    field_simp
    rw [mul_sub,← exp_add,neg_add_cancel,exp_zero,mul_one]
  rw [he,one_div]
  apply inv_anti₀ ha
  linarith only [add_one_le_exp a]

theorem row_power_point {M v e c U : ℝ} (hM : 1 ≤ M) (hc : 0 < c) (hU : 0 ≤ U)
    (he : 0 ≤ e) (hv : v ≤ -(c/M)) (hve : exp v ≤ U*e)
    (H n k : ℕ) (hH : 0 < H) (hn : 0 < n) :
    ((n:ℝ)/M)^k * exp ((H:ℝ)*n*v) ≤
      (U*e*exp c*((4/c)^k*k.factorial)/(H:ℝ)^k) *
        exp (-(c*(H:ℝ)/(4*M))) * exp (-(c*(H:ℝ)/(2*M))*(n:ℝ)) := by
  have hM' := zero_lt_one.trans_le hM
  have hH' : (0:ℝ) < H := Nat.cast_pos.mpr hH
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hh₁ : (1:ℝ) ≤ H := by exact_mod_cast Nat.succ_le_of_lt hH
  have hn₁ : (1:ℝ) ≤ n := by exact_mod_cast Nat.succ_le_of_lt hn
  have hHN : 1 ≤ ((H:ℝ)*n) := one_le_mul_of_one_le_of_one_le hh₁ hn₁
  let t := c*(H:ℝ)/(4*M)
  have ht : 0 < t := by unfold t; positivity
  have hp := pow_div_factorial_le_exp (t*(n:ℝ)) (mul_nonneg ht.le hn'.le) k
  have hEq : t*(n:ℝ) = ((n:ℝ)/M) / (4/(c*(H:ℝ))) := by unfold t; field_simp
  rw [hEq,div_pow,div_div] at hp
  have hp' := (div_le_iff₀ (by positivity : 0 < (4/(c*(H:ℝ)))^k*(k.factorial:ℝ))).mp hp
  have hdec : exp (((H:ℝ)*n-1)*v) ≤ exp c*exp (-(c*(H:ℝ)/M)*(n:ℝ)) := by
    rw [← exp_add]
    apply exp_le_exp.mpr
    have hv' := mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr hHN)
    have hfrac := div_le_self hc.le hM
    have hEq : ((H:ℝ)*n-1)* -(c/M) = c/M + -(c*(H:ℝ)/M)*(n:ℝ) := by ring
    exact hv'.trans (by rw [hEq]; exact add_le_add hfrac le_rfl)
  have hpexp : exp ((H:ℝ)*n*v) ≤ U*e*exp c*exp (-(c*(H:ℝ)/M)*(n:ℝ)) := by
    rw [show (H:ℝ)*n*v = v+(((H:ℝ)*n-1)*v) by ring,exp_add]
    exact (mul_le_mul hve hdec (exp_pos _).le (mul_nonneg hU he)).trans_eq (by ring)
  refine (mul_le_mul hp' hpexp (exp_pos _).le (by positivity)).trans ?_
  rw [← hEq]
  have hexp : exp ((-(c*(H:ℝ)/(4*M)))*(n:ℝ)) ≤ exp (-(c*(H:ℝ)/(4*M))) :=
    exp_le_exp.mpr (by simpa only [mul_one,t] using mul_le_mul_of_nonpos_left hn₁ (neg_nonpos.mpr ht.le))
  have hpow : (4/(c*(H:ℝ)))^k = (4/c)^k/(H:ℝ)^k := by rw [← div_pow,div_div]
  have hcomb : exp (t*(n:ℝ))*exp (-(c*(H:ℝ)/M)*(n:ℝ)) =
      exp (-(c*(H:ℝ)/(4*M))*(n:ℝ))*exp (-(c*(H:ℝ)/(2*M))*(n:ℝ)) := by
    rw [← exp_add,← exp_add]
    congr 1
    unfold t
    ring
  calc
    _ = (U*e*exp c*((4/c)^k*k.factorial)/(H:ℝ)^k) *
        (exp (t*(n:ℝ))*exp (-(c*(H:ℝ)/M)*(n:ℝ))) := by rw [hpow]; ring
    _ = _ := by rw [hcomb]
    _ ≤ _ := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hexp (exp_pos _).le)
      (by positivity)).trans_eq (by ring)

theorem row_power_sum_le {M v e c U : ℝ} (hM : 1 ≤ M) (hc : 0 < c) (hU : 0 ≤ U)
    (he : 0 ≤ e) (hv : v ≤ -(c/M)) (hve : exp v ≤ U*e)
    (H d k : ℕ) (hH : 0 < H) :
    (∑ n ∈ range d, (((n+1:ℕ):ℝ)/M)^k * exp ((H:ℝ)*(n+1:ℕ)*v)) ≤
      supportCoefficient c U k * e * M / (H:ℝ)^(k+1) * exp (-(c*(H:ℝ)/(4*M))) := by
  have hM' := zero_lt_one.trans_le hM
  have hH' : (0:ℝ) < H := Nat.cast_pos.mpr hH
  let a := c*(H:ℝ)/(2*M)
  let F := (U*e*exp c*((4/c)^k*k.factorial)/(H:ℝ)^k) * exp (-(c*(H:ℝ)/(4*M)))
  have ha : 0 < a := by unfold a; positivity
  have hF : 0 ≤ F := by unfold F; positivity
  calc
    _ ≤ ∑ n ∈ range d, F*(exp (-a))^(n+1) := by
      apply sum_le_sum
      intro n _
      rw [← exp_nat_mul,mul_comm _ (-a)]
      exact row_power_point hM hc hU he hv hve H (n+1) k hH (Nat.succ_pos n)
    _ ≤ F*(1/a) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (geometric_tail_le ha d) hF
    _ = _ := by unfold F a supportCoefficient; rw [pow_succ]; field_simp

def occupied (α : Atom r d) : Finset (Fin (r+2)) :=
  univ.filter fun i => 0 < α.val i.succ

def powerMoment (S : Finset (Atom r d)) (M : Fin (r+2) → ℕ) (u : ℝ) (v : Fin (r+3) → ℝ)
    (H : ℕ) (k : Fin (r+2) → ℕ) : ℝ :=
  ∑ α ∈ S, (atomRadius u v α)^H * ∏ i, ((α.val i.succ:ℝ)/M i)^k i

namespace Rectangle
variable (B : Rectangle r d) {S : Finset (Atom r d)}
    {u c U : ℝ} {v : Fin (r+3) → ℝ} {e : Fin (r+2) → ℝ}

def supportMomentBound (c U : ℝ) (e : Fin (r+2) → ℝ)
    (I : Finset (Fin (r+2))) (H : ℕ) (k : Fin (r+2) → ℕ) : ℝ :=
  (∏ i ∈ I, supportCoefficient c U (k i) * e i * (B.width i:ℝ) / (H:ℝ)^(k i+1) *
    exp (-(c*(H:ℝ)/(4*(B.width i:ℝ))))) *
    (∏ i ∈ univ \ I, (if k i=0 then 1 else 0))

/-- An exact support keeps the decay in the expansion index for each occupied row. -/
theorem powerMoment_onSupport_le (h : B.UpperRadii u v e c U)
    (I : Finset (Fin (r+2))) (H : ℕ) (k : Fin (r+2) → ℕ) (hH : 0 < H) :
    powerMoment (S.filter fun α => occupied α=I) B.width u v H k ≤
      exp ((H:ℝ)*u) * B.supportMomentBound c U e I H k := by
  let Q := S.filter (fun α => occupied α=I)
  let f (i : Fin (r+2)) (n : ℕ) : ℝ :=
    if (i ∈ I ↔ 0 < n) then ((n:ℝ)/B.width i)^k i * exp ((H:ℝ)*n*v i.succ) else 0
  have hf (i n) : 0 ≤ f i n := by unfold f; split <;> positivity
  have hp (α : Atom r d) (hα : α ∈ Q) :
      atomRadius u v α ^ H * (∏ i, ((α.val i.succ:ℝ)/B.width i)^k i) =
        exp ((H:ℝ)*u) * ∏ i, f i (Spatial.part α i) := by
    unfold atomRadius
    rw [← exp_nat_mul,affine_of_succ _ _ _ h.gauge,mul_add,exp_add,mul_sum,exp_sum,mul_assoc,
      ← prod_mul_distrib]
    congr 1
    apply prod_congr rfl
    intro i _
    have hi : i ∈ I ↔ 0 < α.val i.succ := by
      have he := (mem_filter.mp hα).2
      rw [← he,occupied,mem_filter]
      simp
    simp only [f,Spatial.part,ite_eq_left hi,mul_assoc,mul_comm]
  have hrow (i : Fin (r+2)) : ∑ n ∈ range (d+1), f i n ≤
      if i ∈ I then supportCoefficient c U (k i)*e i*(B.width i:ℝ)/(H:ℝ)^(k i+1) *
        exp (-(c*(H:ℝ)/(4*(B.width i:ℝ)))) else if k i=0 then 1 else 0 := by
    have hw : (1:ℝ) ≤ B.width i := by exact_mod_cast Nat.succ_le_of_lt (B.width_pos i)
    by_cases hi : i ∈ I
    · rw [ite_eq_left hi,sum_range_succ',show f i 0 = 0 by simp [f,hi],add_zero]
      have hf' (n : ℕ) : f i (n+1) =
          (((n+1:ℕ):ℝ)/B.width i)^k i * exp ((H:ℝ)*(n+1:ℕ)*v i.succ) :=
        ite_eq_left (iff_of_true hi (Nat.succ_pos n))
      simp_rw [hf']
      exact row_power_sum_le hw h.decay h.multiple (h.odds i) (h.spatial i) (h.sparse i) H d (k i) hH
    · rw [ite_eq_right hi,sum_range_succ']
      have hz (n : ℕ) : f i (n+1) = 0 := by simp [f,hi]
      simp only [hz,sum_const_zero,zero_add]
      by_cases hk : k i=0 <;> simp [f,hi,hk,zero_pow]
  calc
    powerMoment Q B.width u v H k = exp ((H:ℝ)*u) * ∑ α ∈ Q, ∏ i, f i (Spatial.part α i) := by
      unfold powerMoment
      rw [mul_sum]
      exact sum_congr rfl hp
    _ ≤ exp ((H:ℝ)*u) * ∏ i, ∑ n ∈ range (d+1), f i n :=
      mul_le_mul_of_nonneg_left (Spatial.box_sum Q f hf) (exp_pos _).le
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
      refine (prod_le_prod₀ (fun i _ => sum_nonneg fun n _ => hf i n) (fun i _ => hrow i)).trans_eq ?_
      unfold supportMomentBound
      rw [← prod_filter_mul_prod_filter_not univ (fun i => i ∈ I)]
      have he : univ.filter (fun i => i∈I) = I := by ext i; simp
      have he' : univ.filter (fun i => i∉I) = univ \ I := by ext i; simp
      rw [he,he']
      congr 1
      · exact prod_congr rfl (fun i hi => ite_eq_left hi)
      · exact prod_congr rfl (fun i hi => ite_eq_right (mem_sdiff.mp hi).2)

end Rectangle
end
end Foulkes.FixedScale.Transition.Box
