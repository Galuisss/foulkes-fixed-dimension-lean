import Foulkes.FixedScale.Diagonal.Radius

namespace Foulkes.FixedScale.Diagonal
open Finset Real Filter Topology Foulkes.Finite LargeBox
noncomputable section

variable {r : ℕ} {x : Configuration r} {A C T Θ δ : ℝ}

def displacement (x : Configuration r) (C : ℝ) :=
  |(src x).u-(tgt x).u| + C*|(x.a:ℝ)*(Color.tilt (src x).v-Color.tilt (tgt x).v)| +
    ∑ i : Fin (r+1), |(src x).v i.succ.succ-(tgt x).v i.succ.succ|

theorem displacement_nonneg (hC : 0 ≤ C) : 0 ≤ displacement x C := by
  unfold displacement
  positivity

theorem abs_changeLog_le (hC : 0 ≤ C) (hb : (x.b:ℝ) ≤ C*x.a)
    (f : Fin (r+1) → ℕ) {j : ℕ} (hj : j ≤ x.b) :
    |changeLog x f j| ≤ displacement x C * (1+Color.size f) := by
  let u := (src x).u-(tgt x).u
  let θ := Color.tilt (src x).v-Color.tilt (tgt x).v
  let v (i : Fin (r+1)) := (src x).v i.succ.succ-(tgt x).v i.succ.succ
  have hsplit : changeLog x f j = (u + ∑ i, (f i:ℝ)*v i)-θ*j := by
    unfold changeLog logAt logAtom Color.parameter u θ v
    rw [sub_sub_sub_comm, add_sub_add_comm, ← sum_sub_distrib, ← sub_mul]
    simp only [mul_sub]
  have hj' : (j:ℝ) ≤ C*x.a := (Nat.cast_le.mpr hj).trans hb
  have hhead : |θ*j| ≤ C*|(x.a:ℝ)*θ| := by
    rw [abs_mul θ (j:ℝ),abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) j),abs_mul (x.a:ℝ) θ,abs_of_pos x.a_pos]
    exact (mul_le_mul_of_nonneg_left hj' (abs_nonneg θ)).trans_eq (by ring)
  have htail : |∑ i, (f i:ℝ)*v i| ≤ (Color.size f:ℝ)*∑ i, |v i| := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    have hfi : (f i:ℝ) ≤ Color.size f := Nat.cast_le.mpr
      (single_le_sum (f:=f) (fun _ _ => Nat.zero_le _) (mem_univ i))
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_right hfi (abs_nonneg _)
  rw [hsplit]
  have he := (abs_sub (u + ∑ i, (f i:ℝ)*v i) (θ*j)).trans
    (add_le_add (abs_add_le u (∑ i, (f i:ℝ)*v i)) hhead)
  have hnon := sum_nonneg (s:=univ) (fun i _ => abs_nonneg (v i))
  have hsize := Nat.cast_nonneg (α:=ℝ) (Color.size f)
  have hd := mul_nonneg (add_nonneg (abs_nonneg u) (mul_nonneg hC (abs_nonneg ((x.a:ℝ)*θ)))) hsize
  change _ ≤ (|u| + C*|(x.a:ℝ)*θ| + ∑ i, |v i|)*(1+Color.size f)
  linarith only [he,htail,hnon,hd]

theorem exp_abs_sub_le (p q : ℝ) :
    |exp p-exp q| ≤ exp (max p q)*|p-q| := by
  wlog hpq : q ≤ p generalizing p q
  · rw [max_comm,abs_sub_comm (exp p),abs_sub_comm p]
    exact this q p (le_of_not_ge hpq)
  rw [max_eq_left hpq, abs_of_nonneg (sub_nonneg.mpr (exp_le_exp.mpr hpq)),
    abs_of_nonneg (sub_nonneg.mpr hpq)]
  have h := mul_le_mul_of_nonneg_left (add_one_le_exp (q-p)) (exp_pos p).le
  rw [mul_add,mul_one,← exp_add,add_sub_cancel] at h
  linarith only [h]

theorem expAt_sub_bound (hC : 0 ≤ C) (hb : (x.b:ℝ) ≤ C*x.a)
    (hs : Controls (src x) A T Θ δ) (ht : Controls (tgt x) A T Θ δ)
    (f : Fin (r+1) → ℕ) {j : ℕ} (hj : j ≤ x.b) :
    |expAt (src x) f j-expAt (tgt x) f j| ≤
      displacement x C * (1+Color.size f) * exp (-(δ*Color.size f)) := by
  have hp := expAt_geom (src x) hs f j
  have hq := expAt_geom (tgt x) ht f j
  have hm : exp (max (logAt (src x) f j) (logAt (tgt x) f j)) ≤ exp (-(δ*Color.size f)) :=
    exp_le_exp.mpr (max_le (exp_le_exp.mp hp) (exp_le_exp.mp hq))
  exact (exp_abs_sub_le _ _).trans ((mul_le_mul hm (abs_changeLog_le hC hb f hj)
    (abs_nonneg _) (exp_pos _).le).trans_eq (by ring))

variable {s : CaseSequence r}

theorem displacement_vanish (h : ∀ᶠ t in atTop,
    Controls (src (s t)) A T Θ δ ∧ Controls (tgt (s t)) A T Θ δ)
    (hδ : 0 < δ) (he : Tendsto (fun t => energy (s t)/(s t).a) atTop (𝓝 0))
    (hratio : Tendsto (fun t => ((s t).b:ℝ)/(s t).a) atTop (𝓝 1)) :
    Tendsto (fun t => displacement (s t) C) atTop (𝓝 0) := by
  obtain ⟨hu,hv⟩ := dense_vanish h he
  have hc := tendsto_finsetSum (s:=univ) (fun i (_ : i ∈ (univ : Finset (Fin (r+1)))) =>
    (tailLog_vanish h hδ he hratio i).abs)
  simp only [abs_zero,sum_const_zero] at hc
  simpa only [displacement,abs_zero,mul_zero,zero_add] using (hu.abs.add (hv.abs.const_mul C)).add hc

theorem table_poly_le {R b d p : ℕ} {K : ℝ}
    (hδ : 0 < δ) (hK : 0 ≤ K) (F : (Fin R → ℕ) → ℕ → ℝ)
    (h : ∀ f j, j ≤ d → F f j ≤ K * (1+Color.size f)^p * exp (-(δ*Color.size f))) :
    tableSum R b d F ≤ ((d:ℝ)+1)*K*momentConstant R δ p := by
  let M := (2/δ)^p * (p.factorial:ℝ) * exp (δ/2)
  have hM : 0 ≤ K*M := by unfold M; positivity
  refine (table_geom_le (half_pos hδ) hM F ?_).trans_eq ?_
  · intro f j hj
    have hh := polynomial_geom hδ p (Nat.cast_nonneg (α:=ℝ) (Color.size f))
    exact (h f j hj).trans ((mul_le_mul_of_nonneg_left hh hK).trans_eq'
      (by ring : K * ((1+Color.size f)^p*exp (-(δ*Color.size f))) =
        K*(1+Color.size f)^p*exp (-(δ*Color.size f)))) |>.trans_eq (by unfold M; ring)
  · unfold momentConstant M
    ring

theorem strip_poly_le {R b d a p : ℕ} {K : ℝ}
    (hδ : 0 < δ) (hK : 0 ≤ K) (ha : a ≤ d) (F : (Fin R → ℕ) → ℕ → ℝ)
    (h : ∀ f j, j ≤ d → |F f j| ≤ K * (1+Color.size f)^p * exp (-(δ*Color.size f))) :
    |stripSum R b a d F| ≤ (d-a:ℕ)*K*momentConstant R δ p := by
  let M := (2/δ)^p * (p.factorial:ℝ) * exp (δ/2)
  have hM : 0 ≤ K*M := by unfold M; positivity
  refine (strip_abs_le (half_pos hδ) hM ha F ?_).trans_eq ?_
  · intro f j hj
    have hh := polynomial_geom hδ p (Nat.cast_nonneg (α:=ℝ) (Color.size f))
    calc
      _ ≤ K * (1+Color.size f)^p * exp (-(δ*Color.size f)) := h f j hj
      _ = K * ((1+Color.size f)^p * exp (-(δ*Color.size f))) := by ring
      _ ≤ K * (M * exp (-(δ/2*Color.size f))) := mul_le_mul_of_nonneg_left hh hK
      _ = _ := by ring
  · unfold momentConstant M
    ring

theorem table_match_bound {R p a b e₁ e₂ : ℕ} {K L : ℝ}
    (ha : 0 < a) (h₁ : e₂ ≤ e₁) (h₂ : e₂ ≤ a) (hgap : e₁-e₂ ≤ b-a)
    (hab : a ≤ b) (hδ : 0 < δ) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (F G : (Fin R → ℕ) → ℕ → ℝ)
    (hF : ∀ f j, j ≤ e₁ → |F f j| ≤ K*(1+Color.size f)^p*exp (-(δ*Color.size f)))
    (hFG : ∀ f j, j ≤ e₂ → |F f j-G f j| ≤ L*(1+Color.size f)^p*exp (-(δ*Color.size f))) :
    |(tableSum R b e₁ F-tableSum R b e₂ G)/(a:ℝ)| ≤
      (momentConstant R δ p)*(K*(((b:ℝ)-a)/a)+2*L) := by
  let M := momentConstant R δ p
  have hM : 0 ≤ M := by
    have hp : 0 < 1-exp (-(δ/2)) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith only [hδ]))
    unfold M momentConstant
    positivity
  have hap : (0:ℝ) < a := by exact_mod_cast ha
  have htab : |tableSum R b e₂ F-tableSum R b e₂ G| ≤ (((e₂:ℝ)+1)*L)*M := by
    rw [← table_sub]
    exact (table_abs_le _).trans (table_poly_le hδ hL _ hFG)
  have hstrip := strip_poly_le (b:=b) hδ hK h₁ F hF
  have h₁' : ((e₁-e₂:ℕ):ℝ) ≤ (b:ℝ)-a := by
    rw [← Nat.cast_sub hab]
    exact_mod_cast hgap
  have h₂' : (e₂:ℝ)+1 ≤ 2*a := by
    have h : (1:ℝ) ≤ a := by exact_mod_cast Nat.succ_le_of_lt ha
    have h' : (e₂:ℝ) ≤ a := Nat.cast_le.mpr h₂
    linarith only [h,h']
  rw [table_split h₁,add_sub_right_comm,abs_div,abs_of_pos hap,div_le_iff₀ hap]
  refine (abs_add_le _ _).trans (add_le_add htab hstrip) |>.trans ?_
  calc
    _ ≤ (2*(a:ℝ)*L)*M + (((b:ℝ)-a)*K)*M :=
      add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₂' hL) hM)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₁' hK) hM)
    _ = _ := by
      change _ = M * (K * (((b:ℝ)-a)/a) + 2*L) * a
      field_simp
      ring

end
end Foulkes.FixedScale.Diagonal
