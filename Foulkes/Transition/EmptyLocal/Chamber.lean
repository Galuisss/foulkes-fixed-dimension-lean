import Foulkes.Transition.EmptyLocal.MixedWeyl

namespace Foulkes.FixedScale.Transition.EmptyLocal

open Finset Equiv Spatial Spatial.Sample Walls
open LargeBox (Phases)
open LargeBox.Saddle (chord)
open scoped Classical
noncomputable section

variable {r : ℕ}

abbrev ChamberAmplitude (r : ℕ) := Phases r → (Fin (r+2) → ℂ) → ℂ

/-- The two complete chamber numerators before division by the real Weyl product.
The amplitude factors include the singleton factors and the spatial padding. -/
def chamberError (x : Sample r) (B : Finset (Fin (r+2))) (F G : ChamberAmplitude r)
    (v : Phases r) (p : Fin (r+2) → ℂ) : ℂ :=
  F v p * inversionWeyl true (leg (x.phi false v) p) -
    G v p * inversionWeyl true (leg (kept B (x.phi false v)) p)

private theorem leg_permute (φ ν : Fin (r+2) → ℝ) (σ : Perm (Fin (r+2))) :
    leg φ (base ν ∘ σ) = leg (φ ∘ σ.symm) (base ν) ∘ σ := by
  funext i
  simp [leg,base]

private theorem leg_ne_zero (φ : Fin (r+2) → ℝ) (p : Fin (r+2) → ℂ) (i : Fin (r+2)) :
    leg φ p i ≠ 0 := mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)

/-- Equivariance of the two centered amplitudes yields the required signed
orbit identity. The same argument applies to both ordinary and frozen angles. -/
theorem chamberError_orbit (x : Sample r) (ν : Fin (r+2) → ℝ) (B : Finset (Fin (r+2)))
    (G : Subgroup (Perm (Fin (r+2)))) (F P : ChamberAmplitude r) (K : Phases r → ℂ)
    (hFix : ∀ σ : G, ∀ i ∈ B, σ.val i = i)
    (hF : ∀ v ∈ x.inversionDomain false, ∀ σ : G,
      F v (base ν ∘ σ.val) = F (x.orbit false σ.val v) (base ν))
    (hP : ∀ v ∈ x.inversionDomain false, ∀ σ : G,
      P v (base ν ∘ σ.val) = P (x.orbit false σ.val v) (base ν))
    (hK : ∀ v ∈ x.inversionDomain false, K v = chamberError x B F P v (base ν) / (weylAt ν:ℂ)) :
    WallOrbitWith x ν (weylAt ν) G (chamberError x B F P) K := by
  intro v hv σ
  have hw := (x.orbit_mem false σ.val v).mpr hv
  rw [hK _ hw]
  unfold chamberError
  rw [hF v hv σ,hP v hv σ,leg_permute,leg_permute,kept_orbit σ.val (hFix σ)]
  simp only [orbit_phi]
  rw [weyl_relabel σ.val _ (leg_ne_zero _ _) (Or.inl rfl),
    weyl_relabel σ.val _ (leg_ne_zero _ _) (Or.inl rfl)]
  rcases Int.units_eq_one_or σ.val.sign with ht|ht
  · simp [ht]
  · simp [ht,sub_eq_add_neg,add_comm]

end
end Foulkes.FixedScale.Transition.EmptyLocal
