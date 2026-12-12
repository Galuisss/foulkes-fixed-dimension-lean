import Foulkes.FixedScale.Color.Translation
import Mathlib.Analysis.SumIntegralComparisons

namespace Foulkes.FixedScale.Color
open MeasureTheory Real Finset
noncomputable section
variable {a b : ℕ} {θ q u : ℝ}

theorem density_nonneg (hq : q < 0) : 0 ≤ binaryDensity q :=
  div_nonneg (exp_pos _).le (sub_nonneg.mpr (exp_lt_one_iff.mpr hq).le)

theorem density_le {v w : ℝ} (h : v ≤ w) (hw : w < 0) :
    binaryDensity v ≤ binaryDensity w :=
  div_le_div₀ (exp_pos _).le (exp_le_exp.mpr h)
    (sub_pos.mpr (exp_lt_one_iff.mpr hw)) (sub_le_sub_left (exp_le_exp.mpr h) _)

theorem potential_le {v w : ℝ} (h : v ≤ w) (hw : w < 0) :
    binaryPotential v ≤ binaryPotential w :=
  (le_add_of_nonneg_right (mul_nonneg (density_nonneg (h.trans_lt hw)) (sub_nonneg.mpr h))).trans
    (binaryPotential_support (h.trans_lt hw) hw)

theorem potential_increment {v w : ℝ} (h : v ≤ w) (hw : w < 0) (hu : 0 ≤ u) :
    binaryPotential v - binaryPotential (v-u) ≤ binaryPotential w - binaryPotential (w-u) := by
  have hv := h.trans_lt hw
  have hx {s : ℝ} (hs : s < 0) :
      1-exp (s-u) = (1-exp s) * (1+binaryDensity s*(1-exp (-u))) := by
    have he := sub_pos.mpr (exp_lt_one_iff.mpr hs)
    rw [sub_eq_add_neg s,exp_add,binaryDensity]
    field_simp; ring
  have he := sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr hu))
  have hx' {s : ℝ} (hs : s < 0) :
      binaryPotential s - binaryPotential (s-u) = log (1+binaryDensity s*(1-exp (-u))) := by
    rw [binaryPotential,binaryPotential,hx hs,log_mul (sub_pos.mpr (exp_lt_one_iff.mpr hs)).ne'
      (by have := density_nonneg hs; positivity)]
    ring
  rw [hx' hv,hx' hw]
  exact log_le_log (by have := density_nonneg hv; positivity)
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right (density_le h hw) he))

def mesh (D h : ℕ) (q θ : ℝ) :=
  ∑ j ∈ range (D+1-h), binaryPotential (q-θ*j)

/-- The loss on the common interval is a left sum and the gain on the
added interval is a right sum. Both errors have the favorable sign. -/
theorem mesh_bound (hab : a ≤ b) (hθ : 0 ≤ θ) (hq : q < 0) (hu : 0 ≤ u) :
    mesh b 0 (q-u) θ - mesh a 0 q θ ≤ binaryPressure b (q-u) θ - binaryPressure a q θ := by
  let f (x : ℝ) := binaryPotential (q-θ*x)
  let g (x : ℝ) := binaryPotential (q-u-θ*x)
  have hs : q-u < 0 := sub_neg.mpr (hq.trans_le hu)
  have hx {x : ℝ} (hx : 0 ≤ x) : q-θ*x < 0 := sub_neg.mpr (hq.trans_le (mul_nonneg hθ hx))
  have h₁ : AntitoneOn (fun x => f x - g x) (Set.Icc (↑(0:ℕ)) (a:ℝ)) := by
    intro x hxx y _ hxy
    dsimp [f,g]
    rw [sub_right_comm q u,sub_right_comm q u]
    exact potential_increment (sub_le_sub_left (mul_le_mul_of_nonneg_left hxy hθ) _)
      (hx (by simpa using hxx.1)) hu
  have h₂ : AntitoneOn g (Set.Icc (a:ℝ) b) := fun x hxx y _ hxy =>
    potential_le (sub_le_sub_left (mul_le_mul_of_nonneg_left hxy hθ) _)
      (sub_neg.mpr (hs.trans_le (mul_nonneg hθ ((Nat.cast_nonneg _).trans hxx.1))))
  have hf : IntervalIntegrable f volume 0 a := binaryPotential_intervalIntegrable
    (Nat.cast_nonneg _) (lt_min hq (hq.trans_le (by positivity)))
  have hg (d : ℕ) : IntervalIntegrable g volume 0 d := binaryPotential_intervalIntegrable
    (Nat.cast_nonneg _) (lt_min hs (hs.trans_le (by positivity)))
  have hleft := h₁.integral_le_sum_Ico (Nat.zero_le a)
  have hright := h₂.sum_le_integral_Ico hab
  rw [Nat.cast_zero,Nat.Ico_zero_eq_range,intervalIntegral.integral_sub hf (hg _),sum_sub_distrib] at hleft
  have hadj := intervalIntegral.integral_add_adjacent_intervals (hg a) ((hg a).symm.trans (hg b))
  have he : mesh b 0 (q-u) θ = ∑ j ∈ range (a+1), g j +
      ∑ j ∈ Ico a b, g ((j+1:ℕ):ℝ) := by
    simp_rw [Nat.add_comm _ 1]
    rw [sum_Ico_add (f:=fun j : ℕ => g j) (a:=a) (b:=b) (c:=1)]
    rw [Nat.add_comm 1 a,sum_range_add_sum_Ico _ (Nat.succ_le_succ hab)]
    rfl
  have ha : g a ≤ f a := potential_le (sub_le_sub_right (sub_le_self _ hu) _)
    (hx (Nat.cast_nonneg _))
  rw [he,sum_range_succ]
  change _ - (∑ j ∈ range (a+1), f j) ≤ (∫ y in (0:ℝ)..b, g y) - ∫ y in (0:ℝ)..a, f y
  rw [sum_range_succ]
  linarith only [ha,hleft,hright,hadj]

theorem mesh_step (a h : ℕ) (q θ : ℝ) :
    mesh a h q θ - mesh a (h+1) q θ =
      if h ≤ a then binaryPotential (q-θ*((a-h:ℕ):ℝ)) else 0 := by
  unfold mesh
  split
  · rw [show a+1-h=a-h+1 by omega,show a+1-(h+1)=a-h by omega,sum_range_succ,add_sub_cancel_left]
  · simp [show a+1-h=0 by omega,show a+1-(h+1)=0 by omega]

theorem truncated (hab : a ≤ b) (hθ : 0 ≤ θ) (hq : q < 0) (hu : 0 ≤ u) (h : ℕ) :
    mesh b h (q-u) θ - mesh a h q θ ≤
      binaryPressure b (q-u) θ - binaryPressure a q θ +
        (h:ℝ) * (u+θ*((b:ℝ)-a)) * binaryDensity q := by
  induction h with
  | zero => simpa using mesh_bound hab hθ hq hu
  | succ h ih =>
    have hg : 0 ≤ u+θ*((b:ℝ)-a) :=
      add_nonneg hu (mul_nonneg hθ (sub_nonneg.mpr (by exact_mod_cast hab)))
    have ht : mesh a h q θ - mesh a (h+1) q θ -
        (mesh b h (q-u) θ - mesh b (h+1) (q-u) θ) ≤ (u+θ*((b:ℝ)-a))*binaryDensity q := by
      rw [mesh_step,mesh_step]
      by_cases hh : h ≤ a
      · rw [ite_eq_left hh,ite_eq_left (hh.trans hab),Nat.cast_sub hh,Nat.cast_sub (hh.trans hab)]
        have hl := sub_le_self q (mul_nonneg hθ (sub_nonneg.mpr (Nat.cast_le.mpr hh)))
        have hv := hl.trans_lt hq
        have hw : q-u-θ*((b:ℝ)-h) < 0 := (sub_le_self _
          (mul_nonneg hθ (sub_nonneg.mpr (Nat.cast_le.mpr (hh.trans hab))))).trans_lt
          (sub_neg.mpr (hq.trans_le hu))
        linarith only [binaryPotential_support hv hw,
          mul_le_mul_of_nonneg_left (density_le hl hq) hg]
      · rw [ite_eq_right hh]
        refine le_trans ?_ (mul_nonneg hg (density_nonneg hq))
        apply sub_nonpos.mpr
        split
        · exact binaryPotential_nonneg ((sub_le_self _ (by positivity)).trans_lt
            (sub_neg.mpr (hq.trans_le hu)))
        · exact le_rfl
    push_cast
    linarith only [ih,ht]

end
end Foulkes.FixedScale.Color
