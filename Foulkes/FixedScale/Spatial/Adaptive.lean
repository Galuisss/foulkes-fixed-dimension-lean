import Foulkes.FixedScale.Walls.Alternation

namespace Foulkes.FixedScale.Walls
open Finset Equiv
open scoped Classical
noncomputable section
variable {k : ℕ}

/-- Each permutation is estimated on the polydisk about its own real
center. The disk can shrink with the Fourier variable. -/
theorem adaptive_divide {x b : Fin k → ℝ} (hb : ∀ i, 0 < b i) (hmono : Monotone b)
    (s : Finset (Fin k × Fin k)) (G : Subgroup (Perm (Fin k))) {δ M : ℝ} (hδ : 0 < δ)
    (hM : 0 ≤ M) (hs : ∀ e ∈ s, e.1 < e.2 ∧ x e.2 < x e.1 ∧
      dividedGap x b e ≤ δ/3^k/2 ∧ swap e.1 e.2 ∈ G)
    (f : (Fin k → ℂ) → ℂ)
    (hf : ∀ σ : G, ∀ p ∈ disk (x ∘ σ.val) (b ∘ σ.val) δ, DifferentiableAt ℂ f p)
    (hbound : ∀ σ : G, ∀ p ∈ disk (x ∘ σ.val) (b ∘ σ.val) δ, ‖f p‖ ≤ M) :
    ‖alternating G f (fun i => (x i:ℂ))‖ ≤
      (Fintype.card G:ℝ) * M * ∏ e ∈ s, (dividedGap x b e/(δ/3^k/2)) := by
  have he : δ / 3^k * 3^k = δ := div_mul_cancel₀ _ (by positivity)
  have hp (σ : G) (p) (h : p ∈ disk x b δ) :
      p ∘ σ.val ∈ disk (x ∘ σ.val) (b ∘ σ.val) δ := fun i => h _
  apply divide_walls hb hmono s (by positivity) (by positivity)
    (fun e h => ⟨(hs e h).1,(hs e h).2.1,(hs e h).2.2.1⟩)
  · rw [he]
    intro p h
    unfold alternating
    apply DifferentiableAt.fun_sum
    intro σ _
    apply DifferentiableAt.const_mul
    exact (hf σ _ (hp σ p h)).comp p
      (show DifferentiableAt ℂ (fun y : Fin k → ℂ => y ∘ σ.val) p by
        apply differentiableAt_pi.mpr
        intro i;simp only [Function.comp_apply];fun_prop)
  · rw [he]
    intro p h
    unfold alternating
    apply (norm_sum_le _ _).trans
    suffices ∀ σ : G, ‖((σ.val.sign:ℤ):ℂ) * f (p ∘ σ.val)‖ ≤ M by
      simpa using (sum_le_sum (s:=univ) (fun σ _ => this σ))
    intro σ
    have ht := hbound σ _ (hp σ p h)
    rcases Int.units_eq_one_or σ.val.sign with ha|ha <;> simpa [ha] using ht
  · intro e h p hh
    exact alternating_zero _ _ (hs e h).1 (hs e h).2.2.2 hh

end
end Foulkes.FixedScale.Walls
