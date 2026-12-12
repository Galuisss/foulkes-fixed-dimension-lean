import Foulkes.FixedScale.ShiftDense.HighPressure
import Foulkes.FixedScale.Spatial.Regime
import Foulkes.Transition.Box.CountAxis

namespace Foulkes.FixedScale.ShiftDense

open Finset Real Filter Topology Parts Spatial Foulkes.Finite
noncomputable section

private theorem pole_pressure_le {a u : ℝ} (ha : 2 ≤ a) (hu : u < 0)
    (P : ℕ) (hξ : 1/a^P ≤ -u) : binaryPotential u ≤ ((P:ℝ)+1)*log a := by
  have hap : 0 < a := zero_lt_two.trans_le ha
  let t := 1/a^P
  have ht : 0 < t := div_pos zero_lt_one (pow_pos hap _)
  have ht₁ : t ≤ 1 := div_le_one (pow_pos hap _)|>.mpr (one_le_pow₀ (one_le_two.trans ha))
  have hu' := neg_pos.mpr hu
  have hδ := Transition.Box.countPole_ge_ratio hu'
  rw [neg_neg,Transition.Box.countPole] at hδ
  have he : t/2 ≤ 1-exp u := calc
    _ ≤ t/(1+t) := div_le_div_of_nonneg_left ht.le (by positivity) (by linarith only [ht₁])
    _ ≤ (-u)/(1+(-u)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [hξ]
    _ ≤ _ := hδ
  have hh := neg_le_neg (log_le_log (div_pos ht (by norm_num)) he)
  have ht₂ : t/2 = (2*a^P)⁻¹ := by unfold t; field_simp
  rw [ht₂,log_inv,neg_neg,log_mul (by norm_num) (pow_ne_zero _ hap.ne'),log_pow] at hh
  exact hh.trans (by linarith only [log_le_log zero_lt_two ha])

private theorem shell_head_gain {r : ℕ} (x : Configuration r) (s : Sample r)
    {j : ℕ} (hj : x.a ≤ j) :
    (j+1:ℕ)*s.z.v 0 ≤ -(x.a:ℝ)/width s.z.v 0 := by
  have hp : 0 < width s.z.v 0 := s.z.width_pos 0
  have hv := width_lower s.z.neg 0
  have hneg : s.z.v 0 ≤ -(1/width s.z.v 0) := by
    rw [le_neg,div_le_iff₀ hp]
    exact hv
  have hj' : (x.a:ℝ) ≤ (j+1:ℕ) := by exact_mod_cast hj.trans (Nat.le_succ j)
  exact ((mul_le_mul_of_nonpos_right hj' (s.z.neg 0).le).trans
    (mul_le_mul_of_nonneg_left hneg (Nat.cast_nonneg _))).trans_eq (by ring)

private def upperDegree (r P : ℕ) : ℝ :=
  ((r+2).factorial:ℝ)+(r+2:ℝ)+3*(r+2:ℝ)+(2:ℝ)^(r+2)*((P:ℝ)+1)+1

/-- A count tilt pays for the empty part, and the geometric head width
pays for every shell from the original degree onward. -/
theorem sourceShells_le_at_saddle {r : ℕ} (x : Configuration r) (s : Sample r)
    (hx : x.Legal) (hd : s.d = x.a) (hn : s.n = x.a+1)
    (hL : s.L = youngShifted (fun i => x.rows i.succ))
    (hlog : 1 ≤ log (x.a:ℝ)) (hu : s.u < 0) {P : ℕ} (hξ : 1/(x.a:ℝ)^P ≤ -s.u)
    (hcut : (((3*(r+2)+1:ℕ):ℝ)*log (x.a:ℝ)) ≤ (x.a:ℝ)/width s.z.v 0)
    {K : ℝ} (hK : 0 < K) (hH : x.hScale ≤ K*((x.a:ℝ)/width s.z.v 0))
    (j : ℕ) (hj : x.a ≤ j) (hj' : j < min x.b x.second) :
    sourceShells x j ≤ exp (objective (parts (r+2) s.d 2) s.u s.w s.z.v -
      s.u*s.n + upperDegree r P*log (x.a:ℝ) - K⁻¹*x.hScale) := by
  let y := fun i => exp (s.z.v i)
  let k := r+2
  let a : ℝ := x.a
  let v := s.z.v
  let A := width v 0
  let Q := pressure (parts (r+2) x.a 2) s.u v
  let U := ∑ i : Fin (r+2), (x.rows i.succ:ℝ)*v i
  have ha : 2 ≤ a := by unfold a; exact_mod_cast x.a_ge_two
  have ha' : 0 < a := zero_lt_two.trans_le ha
  have hlog' : 0 ≤ log a := zero_le_one.trans hlog
  have hjB : (j:ℝ)+2 ≤ a^3 := by
    have hh : j+1 ≤ x.a^2 := (Nat.succ_le_of_lt (lt_of_lt_of_le hj' (min_le_right _ _))).trans
      (le_trans (Nat.le_add_left _ _) hx)
    have he : (j:ℝ)+1 ≤ a^2 := by unfold a; exact_mod_cast hh
    have ha2 : a^2 ≤ a^2*(a-1) :=
      le_mul_of_one_le_right (sq_nonneg a) (by linarith only [ha])
    have ha3 : 1 ≤ a^2 := one_le_pow₀ (one_le_two.trans ha)
    nlinarith only [he,ha2,ha3]
  have hγ : (a*v 0) ≤ -((3*k+1:ℕ):ℝ)*log a := by
    change ((3*k+1:ℕ):ℝ)*log a ≤ a/A at hcut
    have h₁ : a*v 0 ≤ -a/A := by
      have hA := s.z.width_pos 0
      have hW := width_lower s.z.neg 0
      have hV : v 0 ≤ -(1/A) := by
        rw [le_neg,div_le_iff₀ hA]
        exact hW
      exact (mul_le_mul_of_nonneg_left hV ha'.le).trans_eq (by ring)
    exact h₁.trans (by simpa only [neg_div,neg_mul] using neg_le_neg hcut)
  have htail0 : exp (a*v 0) ≤ (a^(3*k+1))⁻¹ := by
    refine (exp_le_exp.mpr hγ).trans_eq ?_
    rw [neg_mul,exp_neg,exp_nat_mul,exp_log ha']
  have htail_half : exp (a*v 0) ≤ 1/2 := htail0.trans (by
    rw [one_div]
    exact inv_anti₀ zero_lt_two (ha.trans (by
      have h := pow_le_pow_right₀ (one_le_two.trans ha) (show (1:ℕ) ≤ 3*k+1 by omega)
      simpa only [pow_one] using h)))
  have htail : 2*((j:ℝ)+2)^k*exp (a*v 0) ≤ 1 := by
    have hh := mul_le_mul (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity : 0 ≤ (j:ℝ)+2) hjB k) (by norm_num : (0:ℝ) ≤ 2))
      htail0 (exp_pos _).le (by positivity)
    refine hh.trans ?_
    rw [← pow_mul, pow_succ, mul_inv, ← mul_assoc]
    rw [show 2*a^(3*k)*(a^(3*k))⁻¹ = (2:ℝ) by
      rw [mul_assoc,mul_inv_cancel₀ (pow_pos ha' _).ne',mul_one]]
    rw [← div_eq_mul_inv]
    exact (div_le_one ha').mpr ha
  have hy (i) : 0 < y i := exp_pos _
  have hdesc : Antitone y := fun _ _ hij => exp_le_exp.mpr (s.z.strict.antitone hij)
  have hB (i) : 1+y i ≤ 2 := by
    have hh := exp_le_one_iff.mpr (s.z.neg i).le
    change 1+exp (v i) ≤ _
    linarith only [hh]
  have hprod : ∏ i, (1+y i) ≤ (2:ℝ)^k := by
    exact (prod_le_prod₀ (fun i _ => add_nonneg zero_le_one (hy i).le)
      (fun i _ => hB i)).trans_eq (by simp [k])
  have hfac : (k.factorial:ℝ) ≤ a^k.factorial := by
    have hh : (k.factorial:ℝ) ≤ (2:ℝ)^k.factorial := by
      exact_mod_cast (show k.factorial < (2:ℕ)^k.factorial from Nat.lt_pow_self (by decide)).le
    exact hh.trans (pow_le_pow_left₀ zero_le_two ha _)
  have hpole := pole_pressure_le ha hu P hξ
  have hE := shell_euler_le_pressure (B:=j+1) (a:=x.a) (u:=s.u) (v:=v) 0
    x.a_ge_two hu s.z.neg (fun i => s.z.strict.antitone (Fin.zero_le i)) htail_half
  push_cast at hE
  simp only [add_assoc,show (1:ℝ)+1=2 by norm_num] at hE
  have heuler : (∏ β : TailStability.FirstRowAlphabet (r+2) (j+1),
      (1-exp s.u*innerRealWeight y β.2)⁻¹) ≤
      exp (Q+(2:ℝ)^k*(((P:ℝ)+1)*log a)+log a) := hE.trans (exp_le_exp.mpr (by
    change Q+((2:ℝ)^k*binaryPotential s.u+2*((j:ℝ)+2)^k*exp (a*v 0)) ≤ _
    have hp := mul_le_mul_of_nonneg_left hpole (show 0 ≤ (2:ℝ)^k by positivity)
    linarith only [hp,htail,hlog]))
  have hsource := sourceShells_eval_mul_pow_le_euler x j hy hdesc (exp_pos s.u).le
    (shell_weight_lt hu (fun i => (s.z.neg i).le))
  change sourceShells x j * (∏ i,y i^x.rows i.succ) * exp s.u^(x.a-1) ≤ _ at hsource
  have hradii : (∏ i,y i^x.rows i.succ) = exp U := by
    unfold y U
    simp only [← exp_nat_mul,← exp_sum,v]
  rw [hradii,← exp_nat_mul, mul_assoc,← exp_add] at hsource
  have hshell : ((((j+2:ℕ):ℝ)^k)*y 0^(j+1)) ≤ a^(3*k)*exp (((j+1:ℕ):ℝ)*v 0) := by
    rw [show y 0^(j+1) = exp (((j+1:ℕ):ℝ)*v 0) from (exp_nat_mul _ _).symm, pow_mul]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hjB) _)
      (exp_pos _).le
  have hC : (k.factorial:ℝ)*(∏ i, (1+y i)) ≤ a^k.factorial*a^k :=
    mul_le_mul hfac (hprod.trans (pow_le_pow_left₀ zero_le_two ha _))
      (prod_nonneg (fun i _ => add_nonneg zero_le_one (hy i).le)) (pow_nonneg ha'.le _)
  have hCP : (k.factorial:ℝ)*(∏ i, (1+y i))*
      ((((j+2:ℕ):ℝ)^k)*y 0^(j+1)) ≤
      (a^k.factorial*a^k)*(a^(3*k)*exp (((j+1:ℕ):ℝ)*v 0)) :=
    mul_le_mul hC hshell (by
      exact mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg (hy 0).le _)) (by positivity)
  have hh := hsource.trans (mul_le_mul hCP heuler
    (prod_nonneg (fun β _ => inv_nonneg.mpr (sub_nonneg.mpr
      (shell_weight_lt hu (fun i => (s.z.neg i).le) β).le))) (by positivity))
  have hweight :
      sourceShells x j ≤ exp (Q-U-((x.a-1:ℕ):ℝ)*s.u + upperDegree r P*log a +
        ((j+1:ℕ):ℝ)*v 0) := by
    calc
      _ ≤ ((a^k.factorial*a^k)*(a^(3*k)*exp (((j+1:ℕ):ℝ)*v 0))*
          exp (Q+(2:ℝ)^k*(((P:ℝ)+1)*log a)+log a))/exp (U+((x.a-1:ℕ):ℝ)*s.u) :=
        (le_div_iff₀ (exp_pos _)).2 hh
      _ = _ := by
        have hpow (n : ℕ) : a^n = exp ((n:ℝ)*log a) := by rw [exp_nat_mul,exp_log ha']
        simp only [hpow,← exp_add,← exp_sub]
        congr 1
        unfold upperDegree k
        push_cast
        ring
  apply hweight.trans
  apply exp_le_exp.mpr
  have hn' : ((x.a-1:ℕ):ℝ) ≤ (s.n:ℝ) := by rw [hn]; exact_mod_cast (by omega : x.a-1 ≤ x.a+1)
  have hcount := mul_le_mul_of_nonpos_right hn' hu.le
  have hload : ∑ i,s.w i*v i ≤ U := by
    apply sum_le_sum
    intro i _
    apply mul_le_mul_of_nonpos_right _ (s.z.neg i).le
    simp only [Sample.w,hL,youngShifted,Nat.cast_add]
    linarith only [Nat.cast_nonneg (α:=ℝ) (weightStaircase (r+2) i)]
  have hpen : K⁻¹*x.hScale ≤ a/A := by
    rw [inv_mul_eq_div,div_le_iff₀ hK]
    exact hH.trans_eq (mul_comm _ _)
  have hgain := shell_head_gain x s hj
  change ((j+1:ℕ):ℝ)*v 0 ≤ -a/A at hgain
  have hgain' : ((j+1:ℕ):ℝ)*v 0 ≤ -(K⁻¹*x.hScale) :=
    hgain.trans ((show -a/A = -(a/A) by ring).trans_le (neg_le_neg hpen))
  rw [objective, show pressure (parts (r+2) s.d 2) s.u v = Q from
    congrArg (fun d => pressure (parts (r+2) d 2) s.u v) hd]
  simp only [mul_neg,sum_neg_distrib]
  change _ ≤ Q-(∑ i,s.w i*v i)-s.u*s.n+upperDegree r P*log a-K⁻¹*x.hScale
  linarith only [hcount,hload,hgain']

theorem eventually_sourceShells_le {r : ℕ} (x : ℕ → Configuration r) (s : ℕ → Sample r)
    (ha : Tendsto (fun t => (x t).a) atTop atTop)
    (hx : ∀ᶠ t in atTop, (x t).Legal)
    (hdata : ∀ᶠ t in atTop, (s t).d = (x t).a ∧ (s t).n = (x t).a+1 ∧
      (s t).L = youngShifted (fun i => (x t).rows i.succ))
    (hu : ∀ᶠ t in atTop, (s t).u < 0) {P : ℕ}
    (hpole : ∀ᶠ t in atTop, 1/((x t).a:ℝ)^P ≤ -(s t).u)
    (hwidth : Tendsto (fun t => width (s t).z.v 0*log ((x t).a:ℝ)/((x t).a:ℝ)) atTop (𝓝 0))
    {K : ℝ} (hK : 0 < K)
    (hH : ∀ᶠ t in atTop, (x t).hScale ≤ K*(((x t).a:ℝ)/width (s t).z.v 0)) :
    ∃ C c : ℝ, 0 < c ∧ ∀ᶠ t in atTop, ∀ j, (x t).a ≤ j → j < min (x t).b (x t).second →
      sourceShells (x t) j ≤ exp (objective (parts (r+2) (s t).d 2) (s t).u (s t).w (s t).z.v -
        (s t).u*(s t).n + C*log ((x t).a:ℝ) - c*(x t).hScale) := by
  let B : ℝ := (3*(r+2)+1:ℕ)
  have ht := hwidth.const_mul B
  rw [mul_zero] at ht
  have hlog := (tendsto_log_atTop.comp ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp ha))
  refine ⟨upperDegree r P,K⁻¹,inv_pos.mpr hK,?_⟩
  filter_upwards [hx,hdata,hu,hpole,hH,ht.eventually (gt_mem_nhds zero_lt_one),
      hlog.eventually_ge_atTop 1] with t hxt hdt hut hpt hHt hCt hlt
  intro j hj hj'
  have hcut : B*log ((x t).a:ℝ) ≤ ((x t).a:ℝ)/width (s t).z.v 0 := by
    have hh : (B*log ((x t).a:ℝ)*width (s t).z.v 0)/((x t).a:ℝ) ≤ 1 :=
      hCt.le.trans_eq' (by ring)
    apply (le_div_iff₀ ((s t).z.width_pos 0)).2
    exact ((div_le_iff₀ (x t).a_pos).1 hh).trans_eq (one_mul _)
  exact sourceShells_le_at_saddle (x t) (s t) hxt hdt.1 hdt.2.1 hdt.2.2 hlt hut hpt hcut hK hHt j hj hj'

end
end Foulkes.FixedScale.ShiftDense
