import Foulkes.FixedScale.LargeBox.Gauge

namespace Foulkes.FixedScale.LargeBox
open Finset Foulkes.Finite Real
noncomputable section
variable {r n d : ℕ} (x : Configuration r)

/-- Smooth the strictly decreasing Weyl exponents by one common unit and
rescale to preserve the degree. This makes the saddle parameters distinct
even on a wall of the partition chamber. -/
def offset (r : ℕ) (i : Fin (r+3)) : ℝ := (weightStaircase (r+3) i:ℝ)+1

def rescale := (x.a:ℝ)*x.b / ((x.a:ℝ)*x.b+∑ i, offset r i)
def weight (i : Fin (r+3)) : ℝ := ((x.rows i:ℝ)+offset r i) * rescale x

theorem offset_range (i : Fin (r+3)) : 1 ≤ offset r i ∧ offset r i ≤ r+3 := by
  unfold offset
  exact ⟨le_add_of_nonneg_left (by positivity),by
    exact_mod_cast (show weightStaircase (r+3) i + 1 ≤ r+3 by unfold weightStaircase; omega)⟩

theorem offset_sum : 0 < ∑ i, offset r i :=
  sum_pos (fun i _ => zero_lt_one.trans_le (offset_range i).1) univ_nonempty

theorem rescale_pos : 0 < rescale x := by
  have ha := x.a_pos
  have hb : (0:ℝ) < x.b := lt_of_lt_of_le ha (by exact_mod_cast x.a_le_b)
  have := offset_sum (r:=r)
  unfold rescale
  positivity

theorem rescale_le : rescale x ≤ 1 := by
  have := offset_sum (r:=r)
  exact (div_le_one (by positivity)).mpr (le_add_of_nonneg_right this.le)

theorem weight_sum : ∑ i, weight x i = (x.a:ℝ)*x.b := by
  have hs : ∑ i, (x.rows i:ℝ) = (x.a:ℝ)*x.b := by exact_mod_cast x.size
  have := offset_sum (r:=r)
  unfold weight rescale
  rw [← sum_mul,sum_add_distrib,hs,mul_div_cancel₀ _ (by positivity)]

theorem weight_pos (i : Fin (r+3)) : 0 < weight x i :=
  mul_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _)
    (zero_lt_one.trans_le (offset_range i).1)) (rescale_pos x)

theorem weight_strict : StrictAnti (weight x) := by
  intro i j h
  exact mul_lt_mul_of_pos_right (add_lt_add_of_le_of_lt (Nat.cast_le.mpr (x.sorted h.le))
    (add_lt_add_left (Nat.cast_lt.mpr (weightStaircase_strictAnti _ h)) _)) (rescale_pos x)

theorem weight_sorted : Antitone (weight x) := (weight_strict x).antitone

theorem weight_le (i : Fin (r+3)) : weight x i ≤ (r+3:ℝ)*((x.rows i:ℝ)+1) := by
  have ho := offset_range i
  refine (mul_le_of_le_one_right (by linarith [Nat.cast_nonneg (α:=ℝ) (x.rows i)] :
    0 ≤ (x.rows i:ℝ)+offset r i) (rescale_le x)).trans ?_
  nlinarith [Nat.cast_nonneg (α:=ℝ) r,Nat.cast_nonneg (α:=ℝ) (x.rows i)]

theorem half_le_rescale (ha : r+3 ≤ x.a) : 1/2 ≤ rescale x := by
  have h := sum_le_sum (s:=univ) fun i : Fin (r+3) => fun _ => (offset_range i).2
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_ofNat] at h
  have hh : ((r:ℝ)+3)*(r+3) ≤ (x.a:ℝ)*x.b := by
    exact_mod_cast (Nat.mul_le_mul ha (ha.trans x.a_le_b))
  have := offset_sum (r:=r)
  unfold rescale
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]
  linarith

theorem half_le_weight (ha : r+3 ≤ x.a) (i : Fin (r+3)) :
    ((x.rows i:ℝ)+1)/2 ≤ weight x i := by
  rw [div_eq_mul_one_div]
  exact mul_le_mul (add_le_add le_rfl (offset_range i).1) (half_le_rescale x ha) (by norm_num)
    (add_nonneg (Nat.cast_nonneg _) (zero_le_one.trans (offset_range i).1))

structure Saddle (n d : ℕ) where
  u : ℝ
  v : Fin (r+3) → ℝ
  mult : n*d = x.a*x.b
  hn : x.a ≤ n
  hd : x.a ≤ d
  eqs : EulerSaddleEquations d (weight x) u v

theorem exists_saddle (hm : n*d=x.a*x.b) (hn : x.a ≤ n) (hd : x.a ≤ d) :
    Nonempty (Saddle x n d) := by
  obtain ⟨⟨u,v⟩,he,_⟩ := existsUnique_eulerSaddleEquations
    (show 0 < d by have := x.a_ge_two; omega) (weight_pos x)
  exact ⟨⟨u,v,hm,hn,hd,he⟩⟩

def trialLog : Fin (r+3) → ℝ :=
  Fin.cons 0 (fun i => -(tailLength x i)⁻¹)

theorem trial_nonpos (i) : trialLog x i ≤ 0 := by
  cases i using Fin.cases with
  | zero => exact le_rfl
  | succ j => exact neg_nonpos.mpr (inv_nonneg.mpr (tailLength_pos _ _).le)

theorem trial_radius : (fun i => exp (trialLog x i)) = farEvaluationPoint x := by
  funext i
  cases i using Fin.cases with
  | zero => exact exp_zero
  | succ j => rfl

def cost (v : Fin (r+3) → ℝ) := ∑ i, weight x i * (-v i)

theorem trial_cost : cost x (trialLog x) ≤ ((r:ℝ)+2)*(r+3)*x.a := by
  unfold cost
  rw [Fin.sum_univ_succ]
  simp only [trialLog,Fin.cons_zero,Fin.cons_succ,neg_zero,neg_neg,mul_zero,zero_add]
  calc
    _ ≤ ∑ _i : Fin (r+2), (r+3:ℝ)*x.a := by
      apply sum_le_sum
      intro i _
      rw [← div_eq_mul_inv, div_le_iff₀ (tailLength_pos _ _)]
      have he : (x.a:ℝ)*tailLength x i = x.a + (x.rows i.succ:ℝ) := by
        rw [tailLength,mul_add,mul_one,mul_div_cancel₀ _ x.a_pos.ne']
      rw [mul_assoc,he]
      have h : (1:ℝ) ≤ x.a := by exact_mod_cast (show 1 ≤ x.a by have := x.a_ge_two; omega)
      exact (weight_le x i.succ).trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    _ = _ := by simp [mul_assoc]

theorem objective_split (u : ℝ) (v : Fin (r+3) → ℝ) :
    (point u v).objective n d (weight x) =
    discretePressure (fun i => exp (v i)) d (exp u) - n*u + cost x v := by
  simp only [DiscretePoint.objective,point,log_exp,cost,mul_neg,sum_neg_distrib,sub_eq_add_neg]

theorem trial_pressure {W : ℝ} (hw : 2 ≤ W) (hb : x.box ≤ W * x.a) (d : ℕ) :
    discretePressure (farEvaluationPoint x) d (exp (-log W)) ≤ (2*2^(r+2):ℝ)*x.a := by
  let t := exp (-log W)
  have ht : 0 < t := exp_pos _
  have ht' : t = W⁻¹ := by unfold t; rw [exp_neg,exp_log (by linarith : 0 < W)]
  have hs : t ≤ 1/2 := by rw [ht',← one_div]; exact one_div_le_one_div_of_le (by norm_num) hw
  have hle (i : Fin (r+3)) : farEvaluationPoint x i ≤ 1 :=
    i.cases le_rfl (fun j => (farEvaluationPoint_succ_lt x j).le)
  have hpos (α : InnerWeights (r+3) d) : 0 < 1-t*innerRealWeight (farEvaluationPoint x) α := by
    have hu : innerRealWeight (farEvaluationPoint x) α ≤ 1 :=
      prod_le_one₀ (fun i _ => pow_nonneg (farEvaluationPoint_pos x i).le _)
        (fun i _ => pow_le_one₀ (farEvaluationPoint_pos x i).le (hle i))
    exact sub_pos.mpr ((mul_le_of_le_one_right ht.le hu).trans_lt (by linarith))
  have he := log_inner_euler_product_le (d:=d) ht.le hs (show farEvaluationPoint x 0 = 1 from rfl)
    (fun i => (farEvaluationPoint_pos x i.succ).le) (farEvaluationPoint_succ_lt x)
  rw [log_prod (fun α _ => inv_ne_zero (hpos α).ne')] at he
  simp_rw [log_inv] at he
  rw [discretePressure,sum_weight_eq (f:=fun z => -log (1 - t*z))]
  refine he.trans ((mul_le_mul_of_nonneg_left (farEvaluation_tail_product_le x) (by positivity)).trans ?_)
  calc
    _ ≤ (2*t) * ((2:ℝ)^(r+2)*(W*x.a)) := by gcongr
    _ = _ := by
                rw [ht']
                have : W ≠ 0 := by linarith
                field_simp

def bound (r : ℕ) : ℝ := 2*2^(r+2) + (r+2:ℝ)*(r+3)

namespace Saddle
variable {x : Configuration r} (z : Saddle x n d)

include z in
theorem size : ∑ i, weight x i = (d:ℝ)*n :=
  (weight_sum x).trans (by exact_mod_cast z.mult.symm.trans (Nat.mul_comm n d))

theorem data : z.u < 0 ∧ Antitone z.v ∧ ∀ t : ℝ, t < 0 → ∀ y : Fin (r+3) → ℝ, (∀ i, y i ≤ 0) →
    (point z.u z.v).objective n d (weight x) ≤ (point t y).objective n d (weight x) :=
  min_data (by have := x.a_ge_two; have := z.hd; omega)
    (weight_sorted x) (weight_pos x) z.size z.eqs

theorem v_nonpos (i : Fin (r+3)) : z.v i ≤ 0 :=
  (z.data.2.1 (Fin.zero_le i)).trans_eq z.eqs.1

theorem cost_nonneg : 0 ≤ cost x z.v :=
  sum_nonneg fun i _ => mul_nonneg (weight_pos x i).le (neg_nonneg.mpr (z.v_nonpos i))

theorem positive_pressure :
    0 ≤ discretePressure (fun i => exp (z.v i)) d (exp z.u) := by
  rw [discretePressure,sum_weight_eq (f:=fun a => -log (1-exp z.u*a))]
  apply sum_nonneg
  intro α _
  rw [← exp_weight]
  exact binaryPotential_nonneg (z.eqs.2.1 α)

theorem trial_bound {W : ℝ} (hw : 2 ≤ W) (hb : x.box ≤ W*x.a) :
    cost x z.v ≤ (n:ℝ)*(z.u + log W + bound r) := by
  have he := z.data.2.2 (-log W) (neg_neg_of_pos (log_pos (by linarith)))
    (trialLog x) (trial_nonpos x)
  rw [objective_split,objective_split,trial_radius] at he
  have hn : (x.a:ℝ) ≤ n := by exact_mod_cast z.hn
  have h := mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ 2*2^(r+2)+(r+2:ℝ)*(r+3))
  unfold bound
  linarith only [z.positive_pressure,he,h,trial_pressure x hw hb d,trial_cost x]

end Saddle
end
end Foulkes.FixedScale.LargeBox
