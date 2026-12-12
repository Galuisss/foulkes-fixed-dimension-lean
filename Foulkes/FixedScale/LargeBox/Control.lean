import Foulkes.FixedScale.LargeBox.Pack

namespace Foulkes.FixedScale.LargeBox.Saddle
open Finset Foulkes.Finite Real
noncomputable section

variable {r n d : ℕ} {x : Configuration r} (z : Saddle x n d)

def radius (z : Saddle x n d) := point z.u z.v

theorem pos (i) : 0 < z.radius.y i := exp_pos _
theorem le_one (i) : z.radius.y i ≤ 1 := exp_le_one_iff.mpr (z.v_nonpos i)
theorem head : z.radius.y 0 = 1 := by simp [radius, point, z.eqs.1]

theorem atom_bounds {m : ℕ} (s : Sym (Fin (r+3)) m) :
    0 ≤ multisetWeight z.radius.y s ∧ multisetWeight z.radius.y s ≤ 1 := by
  refine ⟨multisetWeight_nonneg (fun i => (z.pos i).le) _,?_⟩
  rw [multisetWeight,prod_multiset_map_count]
  exact prod_le_one₀ (fun i _ => pow_nonneg (z.pos i).le _)
    (fun i _ => pow_le_one₀ (z.pos i).le (z.le_one i))

theorem atom_small {m : ℕ} (s : Sym (Fin (r+3)) m) :
    |z.radius.t * multisetWeight z.radius.y s| < 1 := by
  have ht : 0 < z.radius.t := exp_pos _
  obtain ⟨hl,hu⟩ := z.atom_bounds s
  rw [abs_of_nonneg (mul_nonneg ht.le hl)]
  exact lt_of_le_of_lt (mul_le_of_le_one_right ht.le hu) (exp_lt_one_iff.mpr z.data.1)

theorem complete_count : z.radius.t * completeValue z.radius.y d ≤ n := by
  have h := z.exp_count
  simp_rw [exp_weight, ← mul_sum] at h
  rw [completeValue,sum_weight_eq (f:=fun a => a)]
  exact h

theorem powers_le (j : ℕ) :
    completeValue (fun i => z.radius.y i ^ (j+1)) x.a ≤ completeValue z.radius.y d := by
  refine le_trans ?_ (completeValue_mono_of_one_le (fun i => (z.pos i).le) 0 z.head.ge z.hd)
  apply sum_le_sum
  intro s _
  rw [multisetWeight,multisetWeight,prod_multiset_map_count,prod_multiset_map_count]
  refine prod_le_prod₀ (fun i _ => pow_nonneg (pow_nonneg (z.pos i).le _) _) ?_
  exact fun i _ => pow_le_pow_left₀ (pow_nonneg (z.pos i).le _)
    (pow_le_of_le_one (z.pos i).le (z.le_one i) (by omega)) _

def K (r : ℕ) (C : ℝ) := C * exp (gaugeBound r C)
def M (r : ℕ) (C : ℝ) := exp (gaugeBound r C) * K r C * exp ((r+3:ℝ)*C)

theorem K_ge {C : ℝ} (hC : 1 ≤ C) : 1 ≤ K r C := by
  have hc := zero_lt_one.trans_le hC
  exact one_le_mul_of_one_le_of_one_le hC (one_le_exp_iff.mpr (by unfold gaugeBound bound; positivity))

theorem h_size {C : ℝ} (hC : 1 ≤ C) (ha : r+3 ≤ x.a)
    (hn : (n:ℝ) ≤ C*x.a) (hW : 2 ≤ x.volumeRatio) (j : ℕ) :
    completeValue (fun i => z.radius.y i ^ (j+1)) x.a ≤ x.box * K r C ^ (j+1) := by
  have hb : 0 < x.box := Config_box_pos x
  have hw : 0 < x.volumeRatio := lt_of_lt_of_le (by norm_num) hW
  have hu := (abs_le.mp (z.gauge hC ha hn hW)).1
  have hl : 1 ≤ z.radius.t * (x.volumeRatio * exp (gaugeBound r C)) := by
    rw [show z.radius.t = exp z.u from rfl,← exp_log hw,← exp_add,← exp_add,one_le_exp_iff]
    linarith only [hu]
  have he : x.volumeRatio*x.a = x.box := div_mul_cancel₀ _ x.a_pos.ne'
  have hc := zero_lt_one.trans_le hC
  refine (z.powers_le j).trans (le_trans ?_ (mul_le_mul_of_nonneg_left
    (le_self_pow₀ (K_ge hC) (Nat.succ_ne_zero j)) hb.le))
  apply le_of_mul_le_mul_left _ (show 0 < z.radius.t from exp_pos _)
  refine z.complete_count.trans (hn.trans ?_)
  calc
    _ ≤ (C*x.a)*(z.radius.t*(x.volumeRatio * exp (gaugeBound r C))) :=
        le_mul_of_one_le_right (by positivity) hl
    _ = _ := by unfold K; rw [← he]; ring

theorem control {C : ℝ} (hC : 1 ≤ C) (ha : r+3 ≤ x.a) (hn : (n:ℝ) ≤ C*x.a)
    (hb : (x.b:ℝ) ≤ C*x.a) (hW : 2 ≤ x.volumeRatio) :
    z.radius.Control x 0 (K r C) (M r C) (gaugeBound r C) := by
  have hc := zero_lt_one.trans_le hC
  have hw : 0 < x.volumeRatio := lt_of_lt_of_le (by norm_num) hW
  have h := z.gauge hC ha hn hW
  refine ⟨exp_pos _,fun i => (z.pos i).le,⟨0,z.head.ge⟩,fun i => by simpa using z.le_one i,
    z.atom_small,z.atom_small,z.h_size hC ha hn hW,?_,?_⟩
  · rw [show z.radius.t = exp z.u from rfl,log_exp]; exact h
  have he : x.volumeRatio*x.a = x.box := div_mul_cancel₀ _ x.a_pos.ne'
  have ht : z.radius.t * x.volumeRatio ≤ exp (gaugeBound r C) := by
    rw [show z.radius.t = exp z.u from rfl,← exp_log hw,← exp_add]
    exact exp_le_exp.mpr (abs_le.mp h).2
  have hu : (0 + (Fintype.card (Fin (r+3)):ℝ)) * ((x.b:ℝ)-x.a) / x.a ≤ (r+3:ℝ)*C := by
    rw [Fintype.card_fin,Nat.cast_add,Nat.cast_ofNat,zero_add,div_le_iff₀ x.a_pos,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((sub_le_self _ (Nat.cast_nonneg _)).trans hb) (by positivity)
  have hk : 0 ≤ K r C := zero_le_one.trans (K_ge hC)
  unfold M
  rw [← he]
  convert mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right ht hk)
    (exp_le_exp.mpr hu) (exp_pos _).le (mul_nonneg (exp_pos _).le hk)) x.a_pos.le using 1
  ring

end
end Foulkes.FixedScale.LargeBox.Saddle
