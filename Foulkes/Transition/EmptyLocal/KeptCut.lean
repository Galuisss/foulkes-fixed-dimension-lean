import Foulkes.Transition.EmptyLocal.KeptWall
import Foulkes.Transition.EmptyLocal.CentralDomain

namespace Foulkes.FixedScale.Transition.EmptyLocal

open Finset Real Equiv Spatial Spatial.Sample Walls
open LargeBox (Phases)
open scoped Classical
noncomputable section

variable {r : ℕ}

def centralAmplitudeCut (x : Sample r) (G : Subgroup (Perm (Fin (r+2))))
    (R : ℝ) (F : ChamberAmplitude r) (v : Phases r) : (Fin (r+2) → ℂ) → ℂ :=
  if v ∈ centralDomain x G R then F v else 0

/-- The kept-angle approximation can be cut to the invariant central region
without enlarging the fixed-disk error. -/
def kept_wallControl_central (x : Sample r) (ν : Fin (r+2) → ℝ) (B : Finset (Fin (r+2)))
    (G : Subgroup (Perm (Fin (r+2)))) (R : ℝ) (F : ChamberAmplitude r)
    (δ C : ℝ) (hC : 0 ≤ C) (hν : StrictAnti ν) (hn : ∀ i, ν i < 0)
    (hSlack : ∀ i, slack ν i ≤ 2*slack x.z.v i)
    (hFix : ∀ σ : G, ∀ i ∈ B, σ.val i = i)
    (hNear : ∀ i j, i < j → dividedGap ν (slack x.z.v) (i,j) ≤ δ → swap i j ∈ G)
    (hF : ∀ v ∈ x.inversionDomain false ∩ centralDomain x G R, ∀ σ : G,
      F v (base ν ∘ σ.val) = F (x.orbit false σ.val v) (base ν))
    (hi : ∀ v, x.Inside (1+‖v‖^2) (x.phi false v))
    (hSubset : ∀ v : Phases r, ∀ σ : G,
      Walls.disk (ν ∘ σ.val) (slack x.z.v ∘ σ.val) (δ/(1+‖v‖^2)) ⊆
        Walls.disk ν (slack x.z.v) 1)
    (hDisk : ∀ v ∈ x.inversionDomain false ∩ centralDomain x G R, ∀ σ : G,
      ∀ p ∈ Walls.disk (ν ∘ σ.val) (slack x.z.v ∘ σ.val) (δ/(1+‖v‖^2)),
        DifferentiableAt ℂ (F v) p ∧ ‖F v p‖ ≤ C/(1+‖v‖^2)^((r+3)+2*wallDegree r)) :
    WallControlAt x ν (keptError x ν B (centralAmplitudeCut x G R F)) δ (keptErrorSize x B C) := by
  refine kept_wallControl x ν B G _ δ C hC hν hn hSlack hFix hNear ?_ hi hSubset ?_
  · intro v hv σ
    by_cases hV : v ∈ centralDomain x G R
    · have ho := (centralDomain_orbit x G R σ v).mpr hV
      simp only [centralAmplitudeCut,ite_eq_left hV,ite_eq_left ho,hF v ⟨hv,hV⟩ σ]
    · have ho : x.orbit false σ.val v ∉ centralDomain x G R := fun hh =>
          hV ((centralDomain_orbit x G R σ v).mp hh)
      simp only [centralAmplitudeCut,ite_eq_right hV,ite_eq_right ho,Pi.zero_apply]
  · intro v hv σ p hp
    by_cases hV : v ∈ centralDomain x G R
    · simpa only [centralAmplitudeCut,ite_eq_left hV] using hDisk v ⟨hv,hV⟩ σ p hp
    · rw [centralAmplitudeCut,ite_eq_right hV]
      refine ⟨differentiableAt_const _,?_⟩
      rw [Pi.zero_apply,norm_zero]
      positivity

end
end Foulkes.FixedScale.Transition.EmptyLocal
