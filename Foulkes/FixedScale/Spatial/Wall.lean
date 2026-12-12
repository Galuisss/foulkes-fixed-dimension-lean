import Foulkes.FixedScale.Spatial.Products

namespace Foulkes.FixedScale.Spatial
open Finset Real Filter Topology Saddle Transition
open LargeBox (Phases jump)
open LargeBox.Saddle (chord chord_zero norm_chord chord_bound)
open scoped Classical
noncomputable section
variable {r : ℕ} {s : ℕ → Sample r} {B : Finset (Fin (r+2))} {L : Fin (r+2) → ℕ}
    {i j : Fin (r+2)} {M : ℝ} {joint : Bool}
open Walls
namespace Sample
variable (x : Sample r) {φ χ : Fin (r+2) → ℝ} {p : Fin (r+2) → ℂ} {H ε : ℝ}

variable {R δ A : ℝ}

def small (R : ℝ) (e : Fin (r+2) × Fin (r+2)) := min R (dividedGap x.z.v (slack x.z.v) e)

theorem small_pos (hR : 0 < R) (hij : i < j) : 0 < x.small R (i,j) :=
  lt_min hR (div_pos (sub_pos.mpr (x.z.strict hij)) (slack_pos x.z.neg j))

theorem wall_edge (hR : 0 < R) (hR' : R ≤ 1) (hij : i < j) :
    x.span i j*x.small R (i,j) ≤ 2*x.gap i j := by
  have hg := x.gap_pos hij
  have hh := x.small_pos hR hij
  have ha : x.small R (i,j)*slack x.z.v j ≤ x.z.v i-x.z.v j :=
    (le_div_iff₀ (slack_pos x.z.neg j)).mp (min_le_right _ _)
  have hb : x.small R (i,j)*slack x.z.v j ≤ 1 :=
    (mul_le_of_le_one_right hh.le (sub_le_self _ (exp_pos _).le)).trans
      ((min_le_left _ _).trans hR')
  have ht := mul_le_mul_of_nonneg_left (add_one_le_exp (x.z.v i-x.z.v j)) (exp_pos (x.z.v j)).le
  rw [← exp_add,add_sub_cancel] at ht
  have hc := mul_le_mul_of_nonneg_left hb hg.le
  unfold gap at hc
  unfold span gap
  linarith only [hc,ht,mul_le_mul_of_nonneg_left ha (exp_pos (x.z.v j)).le]

def close (joint : Bool) (R : ℝ) := (edges r joint).filter
  (fun e => dividedGap x.z.v (slack x.z.v) e ≤ R)

theorem compensate (joint : Bool) (hR : 0 < R) (hR' : R ≤ 1) :
    x.reference joint * (∏ e ∈ x.close joint R,dividedGap x.z.v (slack x.z.v) e/R) ≤
      (2/R)^(edges r joint).card * inversionWeyl joint x.inversionRadius := by
  have he : (∏ e ∈ x.close joint R, dividedGap x.z.v (slack x.z.v) e/R) =
      ∏ e ∈ edges r joint, x.small R e/R := by
    rw [close,prod_filter]
    apply prod_congr rfl
    intro e _
    by_cases hh : dividedGap x.z.v (slack x.z.v) e ≤ R
    · rw [ite_eq_left hh,small,min_eq_right hh]
    · rw [ite_eq_right hh,small,min_eq_left (le_of_not_ge hh),div_self hR.ne']
  rw [he,reference,← prod_mul_distrib,← edges_prod,← prod_const,← prod_mul_distrib]
  apply prod_le_prod₀
  · intro e he
    exact mul_nonneg (x.span_pos _ _).le (div_nonneg
      (x.small_pos hR (edge_mem.mp he).1).le hR.le)
  intro e he
  rw [← mul_div_assoc,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (x.wall_edge hR hR' (edge_mem.mp he).1) hR.le

def radius (r : ℕ) (δ : ℝ) := δ/3^(r+2)/2

theorem radius_pos (r : ℕ) (hδ : 0 < δ) : 0 < radius r δ := by unfold radius;positivity

theorem radius_le (r : ℕ) (hδ : 0 < δ) : radius r δ ≤ δ :=
  (div_le_self (by positivity) (by norm_num)).trans
    (div_le_self hδ.le (one_le_pow₀ (by norm_num)))

open Equiv in
theorem wall_division (G : Subgroup (Perm (Fin (r+2)))) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hs : ∀ i j, i < j → (joint = true ∨ i ≠ 0) →
      dividedGap x.z.v (slack x.z.v) (i,j) ≤ δ → swap i j ∈ G)
    (f : (Fin (r+2) → ℂ) → ℂ) (hA : 0 ≤ A)
    (hf : ∀ σ : G, ∀ p ∈ disk (x.z.v ∘ σ.val) (slack x.z.v ∘ σ.val) δ,
      DifferentiableAt ℂ f p)
    (hb : ∀ σ : G, ∀ p ∈ disk (x.z.v ∘ σ.val) (slack x.z.v ∘ σ.val) δ,
      ‖f p‖ ≤ A * x.reference joint) :
    ‖alternating G f (base x.z.v) / ((Fintype.card G:ℂ)*Complex.ofReal (inversionWeyl joint x.inversionRadius))‖ ≤
      A * (2/radius r δ)^(edges r joint).card := by
  have hc : 0 < (Fintype.card G:ℝ) := by positivity
  have he := adaptive_divide (slack_pos x.z.neg) x.slack_mono (x.close joint (radius r δ))
    G hδ (mul_nonneg hA (x.reference_pos _).le) (fun e he => by
      obtain ⟨hi,hh⟩ := mem_filter.mp he
      have hv := edge_mem.mp hi
      exact ⟨hv.1,x.z.strict hv.1,hh,hs _ _ hv.1 hv.2 (hh.trans (radius_le r hδ))⟩) f hf hb
  rw [norm_div,norm_mul,Complex.norm_natCast,Complex.norm_real,norm_eq_abs,
    abs_of_pos (x.inversionWeyl_pos _),div_le_iff₀ (mul_pos hc (x.inversionWeyl_pos _))]
  refine he.trans ?_
  have ht := x.compensate joint (radius_pos r hδ) ((radius_le r hδ).trans hδ')
  unfold radius at *
  linarith only [mul_le_mul_of_nonneg_left ht (mul_nonneg hc.le hA)]

end Sample

end
end Foulkes.FixedScale.Spatial
