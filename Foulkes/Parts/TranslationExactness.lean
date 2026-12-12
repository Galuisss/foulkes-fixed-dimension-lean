import Foulkes.Parts.TranslationVanishing
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

namespace Foulkes.FixedScale.Parts

open scoped InnerProductSpace

section Harmonic

variable {U V W : Type*}
variable [NormedAddCommGroup U] [NormedAddCommGroup V] [NormedAddCommGroup W]
variable [InnerProductSpace ℂ U] [InnerProductSpace ℂ V] [InnerProductSpace ℂ W]
variable [FiniteDimensional ℂ U] [FiniteDimensional ℂ V]

/-- Positive-degree exactness follows by orthogonal decomposition into the incoming image and
its orthogonal complement. -/
theorem linear_exact_of_harmonic_eq_zero (D₁ : U →ₗ[ℂ] V) (D₂ : V →ₗ[ℂ] W)
    (hChain : D₂.comp D₁ = 0)
    (hVan : ∀ v, D₂ v = 0 → D₁.adjoint v = 0 → v = 0) :
    D₁.range = D₂.ker := by
  classical
  have hSub : D₁.range ≤ D₂.ker := LinearMap.range_le_ker_iff.mpr hChain
  apply le_antisymm hSub
  intro v hv
  obtain ⟨u,z,he,_⟩ := Submodule.existsUnique_add_of_isCompl D₁.range.isCompl_orthogonal v
  have hz : D₂ z.val = 0 := by
    have h := congrArg D₂ he
    simpa only [map_add, LinearMap.mem_ker.mp (hSub u.property), zero_add, LinearMap.mem_ker.mp hv] using h
  have ha : D₁.adjoint z.val = 0 := by
    simpa only [LinearMap.orthogonal_range, LinearMap.mem_ker] using z.property
  rw [hVan z.val hz ha, add_zero] at he
  rw [← he]
  exact u.property

/-- A restricted complex can use the ambient adjoint when it maps back into
the preceding subspace. -/
theorem linear_exact_restrict_of_harmonic_eq_zero (D : Module.End ℂ V) (P Q R : Submodule ℂ V)
    (hP : ∀ u ∈ P, D u ∈ Q) (hQ : ∀ u ∈ Q, D u ∈ R)
    (hChain : D * D = 0) (hAdj : ∀ u ∈ Q, D.adjoint u ∈ P)
    (hVan : ∀ u ∈ Q, D u = 0 → D.adjoint u = 0 → u = 0) :
    (D.restrict hP).range = (D.restrict hQ).ker := by
  classical
  apply le_antisymm
  · rintro v ⟨u,rfl⟩
    apply LinearMap.mem_ker.mpr
    apply Subtype.ext
    exact congrArg (fun L : Module.End ℂ V => L u.val) hChain
  · intro v hv
    let image := P.map D
    have hImage : image ≤ Q := by rintro _ ⟨u,hu,rfl⟩; exact hP u hu
    obtain ⟨u,w,he,_⟩ := Submodule.existsUnique_add_of_isCompl image.isCompl_orthogonal v.val
    have hwQ : w.val ∈ Q := by
      have hh : w.val = v.val - u.val := by rw [← he, add_sub_cancel_left]
      rw [hh]
      exact Q.sub_mem v.property (hImage u.property)
    have huD : D u.val = 0 := by
      obtain ⟨s,_,hs⟩ := u.property
      exact (congrArg D hs).symm.trans (congrArg (fun L : Module.End ℂ V => L s) hChain)
    have hwD : D w.val = 0 := by
      have hh := congrArg D he
      have hV : D v.val = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hv)
      simpa only [map_add, huD, zero_add, hV] using hh
    have htest : D (D.adjoint w.val) ∈ image := ⟨D.adjoint w.val,hAdj w.val hwQ,rfl⟩
    have hInner := (Submodule.mem_orthogonal _ _).mp w.property _ htest
    rw [← LinearMap.adjoint_inner_right] at hInner
    have hwA : D.adjoint w.val = 0 := inner_self_eq_zero.mp hInner
    rw [hVan w.val hwQ hwD hwA, add_zero] at he
    obtain ⟨s,hs,hsu⟩ := u.property
    exact ⟨⟨s,hs⟩, Subtype.ext (hsu.trans he)⟩

end Harmonic

section Resolution

variable {X : ℕ → ℕ → Type*} [∀ p q, AddCommGroup (X p q)] [∀ p q, Module ℂ (X p q)]

/-- Vanishing descends through a finite degreewise exact equivariant resolution.
Column zero is the resolved object, and the remaining columns are the resolving terms. -/
theorem linear_vanishing_of_resolution
    (N : ℕ) (d : ∀ p q, X p q →ₗ[ℂ] X p (q + 1)) (f : ∀ p q, X (p + 1) q →ₗ[ℂ] X p q)
    (hComm : ∀ p q x, d p q (f p q x) = f p (q + 1) (d (p + 1) q x))
    (hChain : ∀ p q x, d p (q + 1) (d p q x) = 0)
    (hSurj : ∀ q, Function.Surjective (f 0 q))
    (hInj : ∀ q, Function.Injective (f N q))
    (hExact : ∀ p < N, ∀ q, (f (p + 1) q).range = (f p q).ker)
    (hVan : ∀ p ≤ N, ∀ q z, d (p + 1) (q + 1) z = 0 → ∃ y, d (p + 1) q y = z) :
    ∀ q z, d 0 (q + 1) z = 0 → ∃ y, d 0 q y = z := by
  let A (p : ℕ) := ∀ q (z : X p (q + 1)), z ∈ (f p (q + 1)).range → d p (q + 1) z = 0 →
    ∃ y ∈ (f p q).range, d p q y = z
  have hTop : A N := by
    rintro q _ ⟨z,rfl⟩ hz
    rw [hComm] at hz
    have he : d (N + 1) (q + 1) z = 0 := (hInj _ <| hz.trans (map_zero (f N (q + 2))).symm)
    obtain ⟨y,hy⟩ := hVan N le_rfl q z he
    exact ⟨f N q y, ⟨y,rfl⟩, (hComm _ _ _).trans (congrArg (f N (q + 1)) hy)⟩
  have hStep (p : ℕ) (hp : p < N) (hNext : A (p + 1)) : A p := by
    rintro q _ ⟨z,rfl⟩ hz
    rw [hComm] at hz
    have he : d (p + 1) (q + 1) z ∈ (f (p + 1) (q + 2)).range := by
      rw [hExact p hp]
      exact hz
    obtain ⟨b,⟨c,rfl⟩,hb⟩ := hNext (q + 1) _ he (hChain _ _ _)
    have hc : d (p + 1) (q + 1) (z - f (p + 1) (q + 1) c) = 0 := by
      rw [map_sub, hb, sub_self]
    obtain ⟨y,hy⟩ := hVan p hp.le q _ hc
    refine ⟨f p q y,⟨y,rfl⟩,?_⟩
    rw [hComm, hy, map_sub, sub_eq_self]
    have hk : f (p + 1) (q + 1) c ∈ (f p (q + 1)).ker := by
      rw [← hExact p hp]
      exact ⟨c,rfl⟩
    exact hk
  have hAll (n : ℕ) : ∀ p, p + n = N → A p := by
    induction n with
    | zero => intro p hp; rw [Nat.add_zero] at hp; subst p; exact hTop
    | succ n ih =>
      intro p hp
      have hlt : p < N := by omega
      exact hStep p hlt (ih (p + 1) (by omega))
  intro q z hz
  obtain ⟨x,hx⟩ := hSurj (q + 1) z
  obtain ⟨y,_,hy⟩ := hAll N 0 (Nat.zero_add N) q z ⟨x,hx⟩ hz
  exact ⟨y,hy⟩

end Resolution
end Foulkes.FixedScale.Parts
