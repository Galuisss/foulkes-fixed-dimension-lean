import Foulkes.FixedScale.Spatial.Orbit
import Foulkes.FixedScale.Walls.Pairs

namespace Foulkes.FixedScale.Spatial
open Finset Real Filter Topology Saddle Transition
open LargeBox (Phases jump)
open LargeBox.Saddle (chord chord_zero norm_chord chord_bound)
open scoped Classical
noncomputable section
variable {r : ℕ} {s : ℕ → Sample r} {B : Finset (Fin (r+2))} {L : Fin (r+2) → ℕ}
    {i j : Fin (r+2)} {M : ℝ} {joint : Bool}

open Walls
def edges (r : ℕ) (joint : Bool) :=
  (pairs (r+2)).filter fun e => joint = true ∨ e.1 ≠ 0

@[simp] theorem edge_mem {e : Fin (r+2) × Fin (r+2)} :
    e ∈ edges r joint ↔ e.1 < e.2 ∧ (joint = true ∨ e.1 ≠ 0) := by
  simp [edges]

theorem edges_prod {R : Type*} [CommRing R] (joint : Bool) (y : Fin (r+2) → R) :
    ∏ e ∈ edges r joint, (y e.1-y e.2) = inversionWeyl joint y := by
  rw [edges,prod_filter]
  exact prod_pairs fun i j => if joint = true ∨ i ≠ 0 then y i-y j else 1

def leg {k : ℕ} (φ : Fin k → ℝ) (p : Fin k → ℂ) (i) := Complex.exp (p i)*chord (φ i)

def legCost := 1+12*exp 1

theorem legCost_ge : 1 ≤ legCost := le_add_of_nonneg_right (by positivity)

namespace Sample
variable (x : Sample r) {φ χ : Fin (r+2) → ℝ} {p : Fin (r+2) → ℂ} {H ε : ℝ}

def gap (i j : Fin (r+2)) := exp (x.z.v i)-exp (x.z.v j)
def span (i j : Fin (r+2)) := exp (x.z.v i)*slack x.z.v j

theorem span_pos (i j) : 0 < x.span i j := mul_pos (exp_pos _) (slack_pos x.z.neg _)
theorem gap_pos (hij : i < j) : 0 < x.gap i j := sub_pos.mpr (exp_lt_exp.mpr (x.z.strict hij))
theorem gap_le (_hij : i < j) : x.gap i j ≤ x.span i j := by
  have ht := x.odds_gap i j
  exact (div_le_one (x.span_pos _ _)).mp (ht.symm.trans_le
    (sub_le_self _ (div_nonneg (x.odds_pos _).le (x.odds_pos _).le)))

theorem span_left (hij : i < j) : x.span i i ≤ x.span i j :=
  mul_le_mul_of_nonneg_left (x.slack_mono hij.le) (exp_pos _).le

theorem span_right (hij : i < j) : x.span j j ≤ x.span i j :=
  mul_le_mul_of_nonneg_right (exp_le_exp.mpr (x.z.strict hij).le) (slack_pos x.z.neg _).le

theorem disk_exp (hp : p ∈ disk x.z.v (slack x.z.v) 1) (i) :
    ‖Complex.exp (p i)‖ ≤ exp 1*exp (x.z.v i) := by
  have hh := (Complex.re_le_norm _).trans (hp i)
  rw [Complex.sub_re,Complex.ofReal_re,one_mul,slack] at hh
  rw [Complex.norm_exp,← exp_add,exp_le_exp]
  linarith only [hh,exp_pos (x.z.v i)]

theorem leg_move (hp : p ∈ disk x.z.v (slack x.z.v) 1)
    (hφ : |φ i-χ i| ≤ ε*slack x.z.v i) :
    ‖leg φ p i - leg χ p i‖ ≤ 2*exp 1*ε*x.span i i := by
  have ht := LargeBox.exp_error (norm_chord (φ i)).le (norm_chord (χ i)).le
  rw [← mul_sub,← Complex.ofReal_sub,norm_mul,Complex.norm_I,one_mul,
    Complex.norm_real,norm_eq_abs,mul_one] at ht
  rw [leg,leg,← mul_sub,norm_mul]
  refine (mul_le_mul (x.disk_exp hp i)
    (ht.trans (mul_le_mul_of_nonneg_left hφ (by norm_num))) (norm_nonneg _) (by positivity)).trans_eq ?_
  unfold span;ring

def Inside (H : ℝ) (φ : Fin (r+2) → ℝ) := ∀ i, |φ i| ≤ 2*H*slack x.z.v i

theorem leg_bound (hp : p ∈ disk x.z.v (slack x.z.v) 1)
    (hH : 1 ≤ H) (hφ : x.Inside H φ) (i) :
    ‖leg φ p i - (exp (x.z.v i):ℂ)‖ ≤ 6*exp 1*H*x.span i i := by
  have hu := x.leg_move hp (i:=i) (φ:=φ) (χ:=0) (ε:=2*H) (by simpa using hφ i)
  simp only [leg,Pi.zero_apply,chord_zero,mul_one] at hu
  have ht : ‖Complex.exp (p i)-(exp (x.z.v i):ℂ)‖ ≤ 2*exp 1*x.span i i := by
    rw [Complex.ofReal_exp]
    have he : ‖Complex.exp (x.z.v i:ℂ)‖ ≤ exp 1*exp (x.z.v i) := by
      rw [Complex.norm_exp,Complex.ofReal_re]
      exact le_mul_of_one_le_left (exp_pos _).le (one_le_exp_iff.mpr zero_le_one)
    refine (LargeBox.exp_error (x.disk_exp hp i) he).trans ?_
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hp i) (by norm_num))
      (by positivity)).trans_eq ?_
    unfold span;ring
  refine (norm_sub_le_norm_sub_add_norm_sub _ (Complex.exp (p i)) _).trans ?_
  unfold leg
  linarith only [hu,ht,mul_le_mul_of_nonneg_right hH
    (mul_pos (exp_pos 1) (x.span_pos i i)).le]

def unitEdge (φ : Fin (r+2) → ℝ) (p : Fin (r+2) → ℂ) (e : Fin (r+2) × Fin (r+2)) :=
  (leg φ p e.1-leg φ p e.2)/(x.span e.1 e.2:ℂ)

theorem unitEdge_bound (hp : p ∈ disk x.z.v (slack x.z.v) 1) (hH : 1 ≤ H)
    (hφ : x.Inside H φ) (e) (he : e ∈ edges r joint) : ‖x.unitEdge φ p e‖ ≤ legCost*H := by
  obtain ⟨i,j⟩ := e
  have hij : i < j := (edge_mem.mp he).1
  change ‖(leg φ p i-leg φ p j)/(x.span i j:ℂ)‖ ≤ _
  rw [norm_div,Complex.norm_real,norm_eq_abs,abs_of_pos (x.span_pos i j),
    div_le_iff₀ (x.span_pos i j),legCost]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (exp (x.z.v i):ℂ) _).trans ?_
  have hh := norm_sub_le_norm_sub_add_norm_sub (exp (x.z.v i):ℂ) (exp (x.z.v j):ℂ) (leg φ p j)
  rw [← Complex.ofReal_sub,Complex.norm_real,norm_eq_abs,abs_of_pos (sub_pos.mpr (exp_lt_exp.mpr (x.z.strict hij))),
    norm_sub_rev (exp (x.z.v j):ℂ) (leg φ p j)] at hh
  have hK := mul_nonneg (exp_pos 1).le (zero_le_one.trans hH)
  have hg := x.gap_le hij
  unfold gap at hg
  linarith only [hh,hg,x.leg_bound hp hH hφ i,x.leg_bound hp hH hφ j,
    mul_le_mul_of_nonneg_left (x.span_left hij) hK,mul_le_mul_of_nonneg_left (x.span_right hij) hK,
    mul_le_mul_of_nonneg_right hH (x.span_pos i j).le]

theorem unitEdge_move (hp : p ∈ disk x.z.v (slack x.z.v) 1) (hH : 1 ≤ H)
    (hε : 0 ≤ ε) (hm : ∀ i, |φ i-χ i| ≤ ε*H*slack x.z.v i) (e) (he : e ∈ edges r joint) :
    ‖x.unitEdge φ p e - x.unitEdge χ p e‖ ≤ ε*(legCost*H) := by
  have hij := (edge_mem.mp he).1
  rw [unitEdge,unitEdge,← sub_div,sub_sub_sub_comm,norm_div,Complex.norm_real,norm_eq_abs,
    abs_of_pos (x.span_pos _ _),div_le_iff₀ (x.span_pos _ _),legCost]
  refine (norm_sub_le _ _).trans ?_
  have ht := mul_nonneg (exp_pos 1).le (mul_nonneg hε (zero_le_one.trans hH))
  have hs := (x.span_pos e.1 e.2).le
  linarith only [x.leg_move hp (hm e.1),x.leg_move hp (hm e.2),
    mul_le_mul_of_nonneg_left (x.span_left hij) ht,mul_le_mul_of_nonneg_left (x.span_right hij) ht,
    mul_nonneg ht hs,mul_nonneg (mul_nonneg hε (zero_le_one.trans hH)) hs]

end Sample

end
end Foulkes.FixedScale.Spatial
