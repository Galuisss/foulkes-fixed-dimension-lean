import Foulkes.Parts.TranslationExactness

namespace Foulkes.FixedScale.Parts

section

variable {U V W : ℕ → Type*}
variable [∀ q, AddCommGroup (U q)] [∀ q, AddCommGroup (V q)] [∀ q, AddCommGroup (W q)]
variable [∀ q, Module ℂ (U q)] [∀ q, Module ℂ (V q)] [∀ q, Module ℂ (W q)]

/-- Vanishing in the next degree of the subcomplex allows closed representatives to lift. -/
theorem short_exact_translation_lift (dU : ∀ q, U q →ₗ[ℂ] U (q + 1))
    (dV : ∀ q, V q →ₗ[ℂ] V (q + 1)) (dW : ∀ q, W q →ₗ[ℂ] W (q + 1))
    (f : ∀ q, U q →ₗ[ℂ] V q) (g : ∀ q, V q →ₗ[ℂ] W q) (q : ℕ)
    (hF : ∀ q x, dV q (f q x) = f (q + 1) (dU q x))
    (hG : ∀ q x, dW q (g q x) = g (q + 1) (dV q x))
    (hChain : ∀ x, dV (q + 1) (dV q x) = 0)
    (hExact : ∀ q, (f q).range = (g q).ker)
    (hInj : Function.Injective (f (q + 2))) (hSurj : Function.Surjective (g q))
    (hVan : ∀ x, dU (q + 1) x = 0 → ∃ y, dU q y = x)
    (z : W q) (hz : dW q z = 0) :
    ∃ y, dV q y = 0 ∧ g q y = z := by
  obtain ⟨y,rfl⟩ := hSurj z
  rw [hG] at hz
  have hy : dV q y ∈ (f (q + 1)).range := hExact (q + 1) ▸ LinearMap.mem_ker.2 hz
  obtain ⟨x,hx⟩ := hy
  have hx' : dU (q + 1) x = 0 := by
    apply hInj
    rw [← hF,hx,hChain,map_zero]
  obtain ⟨x',hx'⟩ := hVan x hx'
  have he : f q x' ∈ (g q).ker := by rw [← hExact q]; exact ⟨x',rfl⟩
  exact ⟨y - f q x',by rw [map_sub,hF,hx',hx,sub_self],
    by rw [map_sub,LinearMap.mem_ker.1 he,sub_zero]⟩

/-- A quotient in a degreewise short exact sequence inherits positive-degree
vanishing from the first two complexes. -/
theorem short_exact_translation_vanishing (dU : ∀ q, U q →ₗ[ℂ] U (q + 1))
    (dV : ∀ q, V q →ₗ[ℂ] V (q + 1)) (dW : ∀ q, W q →ₗ[ℂ] W (q + 1))
    (f : ∀ q, U q →ₗ[ℂ] V q) (g : ∀ q, V q →ₗ[ℂ] W q) (q : ℕ)
    (hF : ∀ q x, dV q (f q x) = f (q + 1) (dU q x))
    (hG : ∀ q x, dW q (g q x) = g (q + 1) (dV q x))
    (hChain : ∀ x, dV (q + 2) (dV (q + 1) x) = 0)
    (hExact : ∀ q, (f q).range = (g q).ker)
    (hInj : Function.Injective (f (q + 3))) (hSurj : Function.Surjective (g (q + 1)))
    (hVanU : ∀ x, dU (q + 2) x = 0 → ∃ y, dU (q + 1) y = x)
    (hVanV : ∀ x, dV (q + 1) x = 0 → ∃ y, dV q y = x)
    (z : W (q + 1)) (hz : dW (q + 1) z = 0) :
    ∃ y, dW q y = z := by
  obtain ⟨v,hv,rfl⟩ := short_exact_translation_lift dU dV dW f g (q + 1)
    hF hG hChain hExact hInj hSurj hVanU z hz
  obtain ⟨v',hv'⟩ := hVanV v hv
  exact ⟨g q v',by rw [hG,hv']⟩

end
end Foulkes.FixedScale.Parts
