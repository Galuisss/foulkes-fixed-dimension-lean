import Foulkes.FixedScale.Color.Boxes
import Foulkes.Transition.ColorShell

namespace Foulkes.FixedScale.Transition

open Finset Real
open scoped Classical BigOperators
noncomputable section

/-- Ratios of the positive-color spatial radii to the second-row radius. -/
def colorRatios {r : ℕ} (v : Fin (r+2) → ℝ) (i : Fin r) : ℝ :=
  exp (v i.succ.succ - v (Fin.succ 0))

private theorem mesh_degree_step (d h : ℕ) (q θ : ℝ) :
    Color.mesh (d+1) h q θ - Color.mesh d h q θ =
      if h ≤ d+1 then binaryPotential (q-θ*((d+1-h:ℕ):ℝ)) else 0 := by
  unfold Color.mesh
  split
  · rename_i hh
    rw [show d+1+1-h=d+1-h+1 by omega,sum_range_succ,add_sub_cancel_left]
  · rename_i hh
    simp [show d+1+1-h=0 by omega,show d+1-h=0 by omega]

private theorem exp_color_shell {r : ℕ} (v : Fin (r+2) → ℝ) (q : ℝ)
    (f : Fin r → ℕ) {h : ℕ} (hf : Color.size f ≤ h) :
    exp (Color.parameter q v f - Color.tilt v * ((h-Color.size f:ℕ):ℝ)) =
      exp q * exp (v (Fin.succ 0))^h * colorWeight (colorRatios v) f := by
  rw [Color.parameter, Color.tilt, Nat.cast_sub hf]
  simp only [Color.size, Nat.cast_sum,colorWeight,colorRatios,← exp_nat_mul,← exp_sum,← exp_add]
  congr 1
  simp_rw [mul_sub]
  rw [sum_sub_distrib,← sum_mul]
  ring

/-- The zero-color term of a shell is the atom in the second row,
with all positive colors absent. -/
def axisShell (x z : ℝ) (h : ℕ) : ℝ := -log (1-z*x^h)

/-- Incrementing the exact finite Euler product adds one axis atom and
one finite shell of positive colors. -/
theorem pressure_degree_step {r : ℕ} (d : ℕ) (q : ℝ) (v : Fin (r+2) → ℝ)
    (hv : v 0 = 0) :
    discretePressure (exp ∘ v) (d+1) (exp q) - discretePressure (exp ∘ v) d (exp q) =
      axisShell (exp (v (Fin.succ 0))) (exp q) (d+1) +
      positiveColorShell (exp (v (Fin.succ 0))) (exp q) (colorRatios v) (d+1) := by
  change discretePressure (fun i => exp (v i)) (d+1) (exp q) -
    discretePressure (fun i => exp (v i)) d (exp q) = _
  rw [Color.pressure_sum (le_refl (d+1)) v hv, Color.pressure_sum (Nat.le_succ d) v hv,
    ← sum_sub_distrib]
  simp_rw [mesh_degree_step]
  rw [← sum_filter]
  let B := (Color.box r (d+1)).filter (fun f => Color.size f ≤ d+1)
  have h0 : (0 : Fin r → ℕ) ∈ B := mem_filter.mpr ⟨Color.zero_mem,by simp⟩
  have he : B.erase 0 = colorShell (Fin r) (d+1) := by
    ext f
    rw [mem_erase,mem_colorShell]
    constructor
    · intro hf
      exact ⟨hf.1,(mem_filter.mp hf.2).2⟩
    · intro hf
      refine ⟨hf.1,mem_filter.mpr ⟨?_,hf.2⟩⟩
      exact Fintype.mem_piFinset.mpr fun i => mem_range.mpr
        (Nat.lt_succ_of_le ((single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)).trans hf.2))
  change (∑ f ∈ B, binaryPotential
    (Color.parameter q v f - Color.tilt v * ((d+1-Color.size f:ℕ):ℝ))) = _
  rw [← sum_erase_add B _ h0, he,add_comm]
  congr 1
  · rw [binaryPotential,axisShell,exp_color_shell v q 0 (by simp)]
    simp [colorWeight]
  · apply sum_congr rfl
    intro f hf
    rw [binaryPotential,exp_color_shell v q f (mem_colorShell f _ |>.mp hf).2]

/-- Exact reindexing of the pressure change over a consecutive range of degrees. -/
theorem pressure_degree_increment {r a b : ℕ} (hab : a ≤ b) (q : ℝ)
    (v : Fin (r+2) → ℝ) (hv : v 0 = 0) :
    discretePressure (exp ∘ v) b (exp q) - discretePressure (exp ∘ v) a (exp q) =
    ∑ h ∈ Ico (a+1) (b+1),
      (axisShell (exp (v (Fin.succ 0))) (exp q) h +
        positiveColorShell (exp (v (Fin.succ 0))) (exp q) (colorRatios v) h) := by
  induction b,hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
      rw [sum_Ico_succ_top (Nat.succ_le_succ hab), ← ih, ← pressure_degree_step b q v hv]
      ring

end
end Foulkes.FixedScale.Transition
