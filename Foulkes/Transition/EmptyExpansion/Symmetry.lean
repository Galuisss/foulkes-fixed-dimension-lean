import Foulkes.Transition.EmptyExpansion.Series
import Foulkes.Transition.EmptyCenter.Comparison
import Foulkes.Transition.EmptyComplex.Orbit

namespace Foulkes.FixedScale.Transition

noncomputable section

variable {r : ℕ}

namespace EmptySign

/-- The insertion is invariant under any spatial permutation fixing the
long axis. -/
theorem complexInsertion_perm (a b : ℕ) (σ : Equiv.Perm (Fin (r+2))) (hσ : σ 0 = 0)
    (p : Fin (r+2) → ℂ) (s ξ : ℂ) :
    complexInsertion a b (p ∘ σ) s ξ = complexInsertion a b p s ξ := by
  obtain ⟨τ,rfl⟩ := EmptyComplex.exists_extend_eq σ hσ
  exact complexInsertion_relabel a b τ p s ξ

end EmptySign

namespace EmptyExpansion

open EmptyCenter EmptyMoments EmptySign EmptyComplex

private theorem colorPressure_perm (d : ℕ) (σ : Equiv.Perm (Fin (r+2))) (hσ : σ 0 = 0)
    (p : Fin (r+2) → ℂ) (ξ : ℂ) :
    complexPositiveCountPressure d (radii (p ∘ σ)) (Complex.exp ξ) =
      complexPositiveCountPressure d (radii p) (Complex.exp ξ) := by
  obtain ⟨τ,rfl⟩ := exists_extend_eq σ hσ
  exact complexPositiveCountPressure_relabel τ (radii p) (Complex.exp ξ)

private theorem pressure_perm (q : Configuration r) (t : ℝ)
    (σ : Equiv.Perm (Fin (r+2))) (hσ : σ 0 = 0) (p : Fin (r+2) → ℂ) (ξ : ℂ) :
    pressure q t ξ (p ∘ σ) = pressure q t ξ p := by
  simp only [pressure,complexMixedColorPressure,colorPressure_perm _ σ hσ p ξ]

private theorem shell_perm (q : Configuration r) (σ : Equiv.Perm (Fin (r+2))) (hσ : σ 0 = 0)
    (p : Fin (r+2) → ℂ) (ξ : ℂ) : shell q ξ (p ∘ σ) = shell q ξ p := by
  simp only [shell,colorPressure_perm _ σ hσ p ξ]

private theorem center_perm (q : Configuration r) (t : ℝ) (s ξ : ℂ)
    (σ : Equiv.Perm (Fin (r+2))) (hσ : σ 0 = 0) (p : Fin (r+2) → ℂ) (u : ℂ) :
    EmptyMoments.center q t s ξ (p ∘ σ) u = EmptyMoments.center q t s ξ p u := by
  simp only [EmptyMoments.center,pressure_perm q t σ hσ p]

theorem color_perm (q : Configuration r) (t : ℝ) (s ξ : ℂ)
    (σ : Equiv.Perm (Fin (r+2))) (hσ : σ 0 = 0) (p : Fin (r+2) → ℂ) :
    color q t s ξ (p ∘ σ) = color q t s ξ p := by
  funext n
  unfold color
  apply congrArg (fun f : ℂ → ℂ => iteratedDeriv n f 0)
  funext u
  rw [center_perm q t s ξ σ hσ p u]

theorem extra_perm (q : Configuration r) (t : ℝ) (s ξ : ℂ)
    (σ : Equiv.Perm (Fin (r+2))) (hσ : σ 0 = 0) (p : Fin (r+2) → ℂ) :
    extra q t s ξ (p ∘ σ) = extra q t s ξ p := by
  funext n
  unfold extra
  apply congrArg (fun f : ℂ → ℂ => iteratedDeriv n f 0)
  funext u
  rw [center_perm q t s ξ σ hσ p u,shell_perm q σ hσ p (ξ+u)]

theorem correction_perm (q : Configuration r) (t : ℝ) (s ξ : ℂ)
    (σ : Equiv.Perm (Fin (r+2))) (hσ : σ 0 = 0) (p : Fin (r+2) → ℂ) (k : ℕ) :
    correction q t s ξ (p ∘ σ) k = correction q t s ξ p k := by
  simp only [correction,Function.comp_apply,hσ,color_perm q t s ξ σ hσ p,extra_perm q t s ξ σ hσ p]

theorem inserted_perm (q : Configuration r) (t : ℝ) (s ξ : ℂ)
    (σ : Equiv.Perm (Fin (r+2))) (hσ : σ 0 = 0) (p : Fin (r+2) → ℂ) (k : ℕ) :
    inserted q t s ξ (p ∘ σ) k = inserted q t s ξ p k := by
  simp only [inserted,complexInsertion_perm q.a q.b σ hσ p s ξ,correction_perm q t s ξ σ hσ p k]

section Orbit

variable {q : Configuration r} {t : ℝ} {w ν : Fin (r+2) → ℝ} {ρ s₀ D T : ℝ}
variable (C : Center q.a q.b t w ν ρ s₀ D T) {p : Fin (r+2) → ℂ} (hp : p ∈ orbitDisk w ν ρ)
variable (σ : Equiv.Perm (Fin (r+2))) (hσ : σ 0 = 0) (φ : Fin (r+2) → ℝ)
include hp hσ

theorem correction_glob_relabel (k : ℕ) :
    correction q t (C.Sglob (p ∘ σ)) (C.Xiglob (p ∘ σ)) (move (p ∘ σ) (φ ∘ σ)) k =
      correction q t (C.Sglob p) (C.Xiglob p) (move p φ) k := by
  obtain ⟨hs,hξ⟩ := C.glob_relabel σ hσ hp
  rw [hs,hξ]
  exact correction_perm q t _ _ σ hσ (move p φ) k

theorem mixedCenter_glob_relabel :
    mixedCenter q t (C.Sglob (p ∘ σ)) (C.Xiglob (p ∘ σ)) (p ∘ σ) (φ ∘ σ) =
      mixedCenter q t (C.Sglob p) (C.Xiglob p) p φ := by
  obtain ⟨hs,hξ⟩ := C.glob_relabel σ hσ hp
  rw [hs,hξ,mixedCenter_relabel q t _ _ σ hσ]

theorem complexInsertion_glob_relabel :
    complexInsertion q.a q.b (move (p ∘ σ) (φ ∘ σ)) (C.Sglob (p ∘ σ)) (C.Xiglob (p ∘ σ)) =
      complexInsertion q.a q.b (move p φ) (C.Sglob p) (C.Xiglob p) := by
  obtain ⟨hs,hξ⟩ := C.glob_relabel σ hσ hp
  rw [hs,hξ]
  exact complexInsertion_perm q.a q.b σ hσ (move p φ) _ _

theorem inserted_glob_relabel (k : ℕ) :
    inserted q t (C.Sglob (p ∘ σ)) (C.Xiglob (p ∘ σ)) (move (p ∘ σ) (φ ∘ σ)) k =
      inserted q t (C.Sglob p) (C.Xiglob p) (move p φ) k := by
  rw [inserted,inserted,complexInsertion_glob_relabel C hp σ hσ φ,correction_glob_relabel C hp σ hσ φ k]

end Orbit
end EmptyExpansion
end
end Foulkes.FixedScale.Transition
