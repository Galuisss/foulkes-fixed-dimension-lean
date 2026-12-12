import Foulkes.FixedScale.Diagonal.Table

namespace Foulkes.FixedScale.Diagonal
open Finset Real Foulkes.Finite LargeBox
noncomputable section

variable {r n d : ℕ} {x : Configuration r} {A C T Θ δ : ℝ}

/-- The color bounds at either degree ordering. -/
structure Controls (z : Saddle x n d) (A T Θ δ : ℝ) : Prop where
  regular : z.Regular A
  count : -T ≤ z.u
  head : Color.tilt z.v * x.a ≤ Θ
  tail : ∀ i : Fin (r+1), z.v i.succ.succ ≤ -δ

theorem controls_of_color (z : Saddle x n d) {D : ℝ}
    (hC : 1 < C) (hε : 0 < δ) (ha : r+3 ≤ x.a)
    (hn : (n:ℝ) ≤ C*x.a) (hb : (x.b:ℝ) ≤ C*x.a)
    (hm : δ*x.a*x.b ≤ x.m) (hl : δ*x.a ≤ x.k) (hk : x.k ≤ D*x.a)
    {l : ℕ} (hl' : 2*C < (l:ℝ)*exp (-Color.countBound r C D-1-Color.slopeBound r C D δ))
    (hla : 2*l ≤ x.a) :
    Controls z (Saddle.colorScale r C D δ) (Color.countBound r C D)
      (Color.slopeBound r C D δ) (1/(l:ℝ)) := by
  obtain ⟨hu, hv, _⟩ := Color.controls z hC hε ha hn hb hm hl hk
  exact ⟨z.regular_color hC hε ha hn hb hm hl hk, hu, hv,
    Color.tail_separation z hn hu hv hl' hla⟩

def logAt (z : Saddle x n d) (f : Fin (r+1) → ℕ) (j : ℕ) : ℝ :=
  logAtom z.u z.v f j

theorem logAt_upper (z : Saddle x n d) (h : Controls z A T Θ δ) (f : Fin (r+1) → ℕ) (j : ℕ) :
    logAt z f j ≤ -A⁻¹ - δ * Color.size f := by
  have hp := Color.parameter_bound (q:=z.u) h.tail f
  unfold logAt logAtom
  linarith only [hp,h.regular.pole,
    mul_nonneg (Color.tilt_nonneg z) (Nat.cast_nonneg (α:=ℝ) j)]

theorem logAt_neg (z : Saddle x n d) (f : Fin (r+1) → ℕ) (j : ℕ) :
    logAt z f j < 0 := by
  unfold logAt logAtom Color.parameter
  exact sub_neg.mpr (lt_of_lt_of_le (add_neg_of_neg_of_nonpos z.data.1
    (sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (z.v_nonpos _)))
    (mul_nonneg (Color.tilt_nonneg z) (Nat.cast_nonneg _)))

theorem ray_lower (z : Saddle x n d) (h : Controls z A T Θ δ) {j : ℕ} (hj : j ≤ x.a) :
    -T - Θ ≤ logAt z 0 j := by
  unfold logAt logAtom
  rw [Color.parameter_zero]
  have hcast : (j:ℝ) ≤ x.a := by exact_mod_cast hj
  linarith only [h.count,h.head,mul_le_mul_of_nonneg_left hcast (Color.tilt_nonneg z)]

def changeLog (x : Configuration r) (f : Fin (r+1) → ℕ) (j : ℕ) : ℝ :=
  logAt (src x) f j - logAt (tgt x) f j

theorem table_center (z : Saddle x n d) (hd : d ≤ b)
    (u : ℝ) (v : Fin (r+3) → ℝ) (hv : v 0 = 0) :
    tableSum (r+1) b d (fun f j => logAtom u v f j * binaryDensity (logAt z f j)) =
      u*n + ∑ i, v i * weight x i := by
  rw [← sum_atoms hd]
  simp only [logAt, logAtom_atom _ u v hv, logAtom_atom _ z.u z.v z.eqs.1]
  exact z.centering u v

theorem changeLog_bound (hs : Controls (src x) A T Θ δ)
    (ht : Controls (tgt x) A T Θ δ) (hC : 1 ≤ C) (hb : (x.b:ℝ) ≤ C*x.a)
    (f : Fin (r+1) → ℕ) {j : ℕ} (hj : j ≤ x.b) :
    |changeLog x f j| ≤ T + C*Θ + log (Saddle.radiusConstant A C) * Color.size f := by
  let z := src x
  let y := tgt x
  have hc : z.Comparable y C := ⟨hC, (Nat.cast_le.mpr x.a_le_b).trans
    (le_mul_of_one_le_left y.n_pos.le hC), hb⟩
  have hp := zero_lt_one.trans_le (Saddle.radiusConstant_ge hs.regular.one hC)
  have hrad (i) : |z.v i-y.v i| ≤ log (Saddle.radiusConstant A C) := by
    have h₁ := log_le_log (exp_pos _) (z.compare_radius y hc hs.regular i)
    have h₂ := log_le_log (exp_pos _) (y.compare_radius z (z.comparable_symm y hc) ht.regular i)
    rw [log_mul hp.ne' (exp_pos _).ne', log_exp, log_exp] at h₁ h₂
    exact abs_le.mpr ⟨by linarith only [h₂],by linarith only [h₁]⟩
  have hu : |z.u-y.u| ≤ T :=
    abs_le.mpr ⟨by linarith only [hs.count,y.data.1],by linarith only [ht.count,z.data.1]⟩
  have hv : |Color.tilt z.v-Color.tilt y.v| * x.a ≤ Θ := by
    rw [← abs_of_pos x.a_pos, ← abs_mul, sub_mul]
    have hz := mul_nonneg (Color.tilt_nonneg z) x.a_pos.le
    have hy := mul_nonneg (Color.tilt_nonneg y) x.a_pos.le
    exact abs_le.mpr ⟨by linarith only [ht.head,hz], by linarith only [hs.head,hy]⟩
  have hjb : (j:ℝ) ≤ C*x.a := (Nat.cast_le.mpr hj).trans hb
  have hhead : |(Color.tilt z.v-Color.tilt y.v)*(j:ℝ)| ≤ C*Θ := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) j)]
    calc
      _ ≤ |Color.tilt z.v-Color.tilt y.v| * (C*x.a) :=
        mul_le_mul_of_nonneg_left hjb (abs_nonneg _)
      _ = C * (|Color.tilt z.v-Color.tilt y.v| * x.a) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hv (zero_le_one.trans hC)
  have htail : |∑ i : Fin (r+1), (f i:ℝ)*(z.v i.succ.succ-y.v i.succ.succ)| ≤
      log (Saddle.radiusConstant A C)*(Color.size f:ℝ) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [Color.size, Nat.cast_sum, mul_sum]
    apply sum_le_sum
    intro i _
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), mul_comm]
    exact mul_le_mul_of_nonneg_right (hrad _) (Nat.cast_nonneg _)
  change |logAtom z.u z.v f j-logAtom y.u y.v f j| ≤ _
  unfold logAtom Color.parameter
  rw [sub_sub_sub_comm, add_sub_add_comm, ← sum_sub_distrib, ← sub_mul]
  simp only [← mul_sub]
  have hh := abs_add_le (z.u-y.u) (∑ i : Fin (r+1), (f i:ℝ)*(z.v i.succ.succ-y.v i.succ.succ))
  exact (abs_sub _ _).trans (by linarith only [hh,hu,hhead,htail])

def discrepancy (p q : ℝ) : ℝ :=
  (binaryDensity p - binaryDensity q) * (p-q)

theorem discrepancy_symm (p q : ℝ) : discrepancy p q = discrepancy q p := by
  unfold discrepancy
  ring

theorem exp_min_mul_sq_le {p q : ℝ} (hp : p < 0) (hq : q < 0) :
    exp (min p q) * (p-q)^2 ≤ discrepancy p q := by
  wlog hqp : q ≤ p generalizing p q
  · rw [min_comm,discrepancy_symm,show (p-q)^2 = (q-p)^2 by ring]
    exact this hq hp (le_of_not_ge hqp)
  rw [min_eq_right hqp, discrepancy]
  have hδ := sub_nonneg.mpr hqp
  have hq' := sub_pos.mpr (exp_lt_one_iff.mpr hq)
  have hp' := sub_pos.mpr (exp_lt_one_iff.mpr hp)
  have he := mul_le_mul_of_nonneg_left (add_one_le_exp (p-q)) (exp_pos q).le
  rw [mul_add, mul_one, ← exp_add, add_sub_cancel] at he
  have h₁ : exp p-exp q ≤ binaryDensity p-binaryDensity q := by
    have hfrac : binaryDensity p-binaryDensity q = (exp p-exp q)/((1-exp p)*(1-exp q)) := by
      unfold binaryDensity
      field_simp
      ring
    rw [hfrac]
    exact le_div_self (sub_nonneg.mpr (exp_le_exp.mpr hqp)) (mul_pos hp' hq')
      ((mul_le_of_le_one_right hp'.le (sub_le_self _ (exp_pos _).le)).trans
        (sub_le_self _ (exp_pos _).le))
  rw [pow_two,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hδ
  linarith only [h₁,he]

theorem discrepancy_nonneg {p q : ℝ} (hp : p < 0) (hq : q < 0) : 0 ≤ discrepancy p q :=
  (mul_nonneg (exp_pos _).le (sq_nonneg _)).trans (exp_min_mul_sq_le hp hq)

def energy (x : Configuration r) : ℝ :=
  tableSum (r+1) x.b x.a (fun f j => discrepancy (logAt (src x) f j) (logAt (tgt x) f j))

theorem energy_nonneg (x : Configuration r) : 0 ≤ energy x :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => discrepancy_nonneg (logAt_neg _ _ _) (logAt_neg _ _ _)

theorem energy_eq (x : Configuration r) :
    energy x = -(changeLog x 0 0 * ((x.b:ℝ)-x.a)) -
      stripSum (r+1) x.b x.a x.b (fun f j => changeLog x f j * binaryDensity (logAt (src x) f j)) := by
  have hcenter {n d : ℕ} (z : Saddle x n d) (hd : d ≤ x.b) :
      tableSum (r+1) x.b d (fun f j => changeLog x f j * binaryDensity (logAt z f j)) =
        ((src x).u-(tgt x).u)*n +
          ((∑ i, (src x).v i * weight x i) - ∑ i, (tgt x).v i * weight x i) := by
    change tableSum (r+1) x.b d (fun f j =>
      (logAtom (src x).u (src x).v f j - logAtom (tgt x).u (tgt x).v f j) *
        binaryDensity (logAt z f j)) = _
    simp only [sub_mul, table_sub]
    rw [table_center z hd _ _ (src x).eqs.1, table_center z hd _ _ (tgt x).eqs.1]
    ring
  have hsrc := hcenter (src x) le_rfl
  have htgt := hcenter (tgt x) x.a_le_b
  rw [table_split x.a_le_b] at hsrc
  unfold energy discrepancy
  simp_rw [mul_comm (binaryDensity _ - binaryDensity _) _, mul_sub, table_sub]
  change tableSum (r+1) x.b x.a (fun f j => changeLog x f j * binaryDensity (logAt (src x) f j)) -
    tableSum (r+1) x.b x.a (fun f j => changeLog x f j * binaryDensity (logAt (tgt x) f j)) = _
  rw [htgt]
  have h0 : changeLog x 0 0 = (src x).u-(tgt x).u := by
    simp [changeLog,logAt,logAtom]
  rw [h0]
  linarith only [hsrc]

end
end Foulkes.FixedScale.Diagonal
