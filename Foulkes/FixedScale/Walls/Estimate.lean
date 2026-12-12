import Foulkes.FixedScale.Walls.Gap

namespace Foulkes.FixedScale.LargeBox.Saddle
open Finset Real Walls Equiv
open scoped Classical
noncomputable section
variable {r n d : ℕ} {x : Configuration r} (z : Saddle x n d) {A δ ε : ℝ}
    {χ : Phases r} {G : Subgroup (Perm (Fin (r+3)))}

def wallRadius (r : ℕ) (δ : ℝ) := δ/(4*3^(r+3))/2

structure Cluster (G : Subgroup (Perm (Fin (r+3)))) (δ : ℝ) : Prop where
  disk : ∀ σ : G, ∀ i, |z.v (σ.val i)-z.v i| ≤ δ/2*z.inverseLength i ∧
    z.inverseLength (σ.val i) ≤ 2*z.inverseLength i
  swaps : ∀ e ∈ z.closePairs (wallRadius r δ), swap e.1 e.2 ∈ G

def averagedError (G : Subgroup (Perm (Fin (r+3)))) (v χ : Phases r) :=
  alternating G (z.difference v χ) z.basePoint / ((Fintype.card G:ℂ)*z.leading)

theorem averagedError_bound (h : z.Regular A) (hδ : Admissible r A δ) (hg : z.Cluster G δ)
    (v : Phases r) (hv : z.scale v ∈ z.domain) (hε : 0 ≤ ε) (hχ : z.inside χ)
    (hc : ∀ i, |spatialPhase (z.scale v) i-χ i| ≤ ε*z.inverseLength i) :
    ‖z.averagedError G (z.scale v) χ‖ ≤
      errorEnvelope A v * ε * wallCost r (wallRadius r δ) := by
  have hr : 0 < wallRadius r δ := by have := hδ.pos; unfold wallRadius; positivity
  have he := errorEnvelope_nonneg (A:=A) v
  have hu := z.reference_pos h
  have ht := alternating_divide z.inverseLength_pos z.inverseLength_mono
    (z.closePairs (wallRadius r δ)) G hδ.pos
    (show 0 ≤ errorEnvelope A v * ε * z.reference by positivity) hg.disk
    (fun e hmem => by
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hmem
      exact ⟨mem_pairs.mp h₁,z.v_strict h (mem_pairs.mp h₁),h₂,hg.swaps e hmem⟩)
    (z.difference (z.scale v) χ)
    (fun _ hp => z.difference_holo h hδ.toSmall _ _ hp)
    (fun _ hp => z.difference_bound h hδ hp v hv hε hχ hc)
  have hl := z.leading_pos h
  rw [averagedError,norm_div,norm_mul,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hl,div_le_iff₀ (by positivity)]
  refine ht.trans ?_
  have hf := mul_le_mul_of_nonneg_left (z.compensate h hr)
    (by positivity : 0 ≤ (Fintype.card G:ℝ)*(errorEnvelope A v*ε))
  unfold wallRadius at *
  linarith only [hf]

end
end Foulkes.FixedScale.LargeBox.Saddle
