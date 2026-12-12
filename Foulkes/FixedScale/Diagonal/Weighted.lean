import Foulkes.FixedScale.Diagonal.Coercive

namespace Foulkes.FixedScale.Diagonal
open Finset Real Filter Topology Foulkes.Finite LargeBox
noncomputable section

variable {r b d : ℕ} {x : Configuration r} {A T Θ δ : ℝ}

theorem table_nonneg (F : (Fin r → ℕ) → ℕ → ℝ) (h : ∀ f j, 0 ≤ F f j) :
    0 ≤ tableSum r b d F :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => h _ _

theorem table_abs_le (F : (Fin r → ℕ) → ℕ → ℝ) :
    |tableSum r b d F| ≤ tableSum r b d (fun f j => |F f j|) :=
  (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _)

theorem table_mono_degree {e : ℕ} (hde : d ≤ e) (F : (Fin r → ℕ) → ℕ → ℝ)
    (hF : ∀ f j, 0 ≤ F f j) :
    tableSum r b d F ≤ tableSum r b e F := by
  rw [table_split hde]
  exact le_add_of_nonneg_right (sum_nonneg fun f _ => sum_nonneg fun j _ => hF f j)

theorem table_geom_le (hδ : 0 < δ) {M : ℝ} (hM : 0 ≤ M)
    (F : (Fin r → ℕ) → ℕ → ℝ)
    (h : ∀ f j, j ≤ d → F f j ≤ M * exp (-(δ*Color.size f))) :
    tableSum r b d F ≤ ((d:ℝ)+1) * M * ((1-exp (-δ))⁻¹)^r := by
  unfold tableSum
  calc
    _ ≤ ∑ f ∈ Color.box r b, ((d:ℝ)+1) * (M * exp (-(δ*Color.size f))) := by
      apply sum_le_sum
      intro f _
      refine (sum_le_sum (fun j hj => h f j (by have := mem_range.mp hj; omega))).trans ?_
      rw [sum_const,card_range,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact (Nat.cast_le.mpr (Nat.sub_le _ _)).trans_eq (by push_cast; ring)
    _ ≤ _ := by
      simp_rw [← mul_assoc]
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (geom_color hδ) (by positivity)

def expAt (z : Saddle x d b) (f : Fin (r+1) → ℕ) (j : ℕ) : ℝ :=
  exp (logAt z f j)

theorem expAt_geom {n e : ℕ} (z : Saddle x n e)
    (h : Controls z A T Θ δ) (f : Fin (r+1) → ℕ) (j : ℕ) :
    expAt z f j ≤ exp (-(δ * Color.size f)) := by
  have hA := inv_nonneg.mpr (zero_le_one.trans h.regular.one)
  exact exp_le_exp.mpr ((logAt_upper z h f j).trans (by linarith only [hA]))

theorem expAt_pole {n e : ℕ} (z : Saddle x n e) (h : Controls z A T Θ δ)
    (f : Fin (r+1) → ℕ) (j : ℕ) : expAt z f j ≤ exp (-A⁻¹) := by
  apply exp_le_exp.mpr
  rw [logAt,logAtom_eq]
  exact (add_le_of_nonpos_right (sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos
    (Nat.cast_nonneg _) (z.v_nonpos _))).trans h.regular.pole

theorem exp_sq_le_discrepancy {p q : ℝ} (hp : p < 0) (hq : q < 0) :
    (exp p-exp q)^2 ≤ exp (max p q) * discrepancy p q := by
  wlog hqp : q ≤ p generalizing p q
  · rw [max_comm,discrepancy_symm,show (exp p-exp q)^2 = (exp q-exp p)^2 by ring]
    exact this hq hp (le_of_not_ge hqp)
  have h₁ : exp p-exp q ≤ binaryDensity p-binaryDensity q := by
    have hfrac : binaryDensity p-binaryDensity q = (exp p-exp q)/((1-exp p)*(1-exp q)) := by
      have hp' := (sub_pos.mpr (exp_lt_one_iff.mpr hp)).ne'
      have hq' := (sub_pos.mpr (exp_lt_one_iff.mpr hq)).ne'
      unfold binaryDensity
      field_simp
      ring
    have hp' := sub_pos.mpr (exp_lt_one_iff.mpr hp)
    have hq' := sub_pos.mpr (exp_lt_one_iff.mpr hq)
    rw [hfrac]
    exact le_div_self (sub_nonneg.mpr (exp_le_exp.mpr hqp)) (mul_pos hp' hq')
      ((mul_le_of_le_one_right hp'.le (sub_le_self _ (exp_pos _).le)).trans
        (sub_le_self _ (exp_pos _).le))
  have he := mul_le_mul_of_nonneg_left (add_one_le_exp (q-p)) (exp_pos p).le
  rw [mul_add,mul_one,← exp_add,add_sub_cancel] at he
  rw [max_eq_left hqp,discrepancy,pow_two]
  refine (mul_le_mul h₁ (show exp p-exp q ≤ exp p*(p-q) by linarith only [he])
    (sub_nonneg.mpr (exp_le_exp.mpr hqp)) (sub_nonneg.mpr (Color.density_le hqp hp))).trans_eq ?_
  ring

def weightedExpDelta (x : Configuration r) (d : ℕ) (i : Fin (r+1)) :=
  tableSum (r+1) x.b d (fun f j =>
    ((f i:ℝ)+1)*|expAt (src x) f j-expAt (tgt x) f j|)

def momentConstant (r : ℕ) (δ : ℝ) (p : ℕ) :=
  ((2/δ)^p * p.factorial * exp (δ/2)) * ((1-exp (-(δ/2)))⁻¹)^r

theorem weightedExpDelta_sq (hs : Controls (src x) A T Θ δ)
    (ht : Controls (tgt x) A T Θ δ) (hδ : 0 < δ) (hd : d ≤ x.a)
    (i : Fin (r+1)) :
    weightedExpDelta x d i ^ 2 ≤ energy x * ((d:ℝ)+1) * momentConstant (r+1) δ 2 := by
  let E (f : Fin (r+1) → ℕ) (j : ℕ) :=
    discrepancy (logAt (src x) f j) (logAt (tgt x) f j)
  let G (f : Fin (r+1) → ℕ) (_j : ℕ) := ((f i:ℝ)+1)^2 * exp (-(δ*Color.size f))
  let W (f : Fin (r+1) → ℕ) (j : ℕ) := ((f i:ℝ)+1)*|expAt (src x) f j-expAt (tgt x) f j|
  have he (f j) : 0 ≤ E f j := discrepancy_nonneg (logAt_neg _ _ _) (logAt_neg _ _ _)
  have hg (f j) : 0 ≤ G f j := by unfold G; positivity
  have hw (f j) : W f j ^ 2 ≤ E f j * G f j := by
    have hp := exp_sq_le_discrepancy (logAt_neg (src x) f j) (logAt_neg (tgt x) f j)
    have hm : exp (max (logAt (src x) f j) (logAt (tgt x) f j)) ≤ exp (-(δ*Color.size f)) := by
      apply exp_le_exp.mpr
      apply max_le <;> apply exp_le_exp.mp
      · exact expAt_geom _ hs _ _
      · exact expAt_geom _ ht _ _
    have hh := hp.trans (mul_le_mul_of_nonneg_right hm (he f j))
    unfold W G
    rw [mul_pow,sq_abs]
    exact (mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans_eq (by ring)
  have hc := sum_sq_le_sum_mul_sum_of_sq_le_mul (Color.table (r+1) x.b d)
    (r:=fun p => W p.1 p.2) (f:=fun p => E p.1 p.2) (g:=fun p => G p.1 p.2)
    (fun p _ => he p.1 p.2) (fun p _ => hg p.1 p.2) (fun p _ => hw p.1 p.2)
  simp only [Color.table,sum_sigma] at hc
  have hmajor (f : Fin (r+1) → ℕ) (j : ℕ) :
      G f j ≤ ((2/δ)^2 * (Nat.factorial 2:ℝ)*exp (δ/2))*exp (-(δ/2*Color.size f)) := by
    have hfi : (f i:ℝ) ≤ Color.size f := Nat.cast_le.mpr
      (single_le_sum (f:=f) (fun _ _ => Nat.zero_le _) (mem_univ i))
    have hgeom := polynomial_geom hδ 2 (Nat.cast_nonneg (α:=ℝ) (Color.size f))
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith only [hfi]) 2)
      (exp_pos _).le).trans hgeom
  have htot := table_geom_le (b:=x.b) (d:=d) (half_pos hδ)
    (show 0 ≤ (2/δ)^2 * (Nat.factorial 2:ℝ)*exp (δ/2) by positivity) G (fun f j _ => hmajor f j)
  have henergy : tableSum (r+1) x.b d E ≤ energy x := table_mono_degree hd E he
  change (weightedExpDelta x d i)^2 ≤ _ at hc
  refine hc.trans ((mul_le_mul henergy htot (table_nonneg G hg) (energy_nonneg x)).trans_eq ?_)
  unfold momentConstant
  ring

end
end Foulkes.FixedScale.Diagonal
