import Foulkes.MarkedBinary.Shear

namespace Foulkes.MarkedBinary

open MvPolynomial Finset
open scoped Classical
noncomputable section

/-- The higher-marker step for actual equations in the form coefficients.
The fixed-factor, shear, and lower-degree vanishings are the three places
where the recursion uses equations with fewer marked letters. -/
theorem higher_marker_equation_zero {a b q : ℕ} (ha : 2 ≤ a) (hq : 3 ≤ q)
    (hdepth : a+q ≤ b) (F : Equation q)
    (haF : F.IsHomogeneous a) (formDegree : ∀ d ∈ F.vars, d.degree = b)
    (marked : ∀ h, F.IsWeightedHomogeneous (coefficientMarkerWeight h) 1)
    (factor : FactorDerivativeVanishes b q F)
    (shear : ∀ h k, equationShear h k F = 0)
    (lower : ∀ d ∈ F.vars, 0 < d (.inr (⟨0,by omega⟩ : Fin q)) →
      aeval (formalCoefficients b q) (pderiv d F) = 0 → pderiv d F = 0) :
    F = 0 := by
  apply equation_zero_of_gradient_reduction ⟨0,by omega⟩ F formDegree marked _ lower
  apply gradient_zero hdepth hq
  exact {
    marker_homogeneous := fun J h hh S _ => coefficientGradient_marker_homogeneous F J h hh (marked h) S
    low_degree := fun J h _ i k _ => coefficientGradient_low_degree ha F haF J (binaryMonomial (b-J.card) k) i h
    polar := fun J h hh larger i S hS =>
      polar_of_factor_restriction F (by omega) marked factor J h hh i S hS
        (fun k hk hne => larger k hk hne S hS)
    shear := fun h k T _ => shear_of_equation_invariance F h k (shear h k) T }

/-- Detection for squarefree equations using a proper subset of the ambient
markers. The form degree and equation degree remain explicit. -/
def FewerMarkerDetection (q a b : ℕ) : Prop :=
  ∀ (J : Finset (Fin q)), J ≠ univ → ∀ F : Equation q,
    F.IsHomogeneous a → (∀ d ∈ F.vars, d.degree = b) →
    (∀ h, F.IsWeightedHomogeneous (coefficientMarkerWeight h) (if h ∈ J then 1 else 0)) →
    aeval (formalCoefficients b q) F = 0 → F = 0

/-- The infinitesimal shear and the lower-degree derivative steps follow
directly from detection for fewer markers. -/
theorem higher_marker_equation_zero_of_fewer_markers {a b q : ℕ}
    (ha : 2 ≤ a) (hq : 3 ≤ q) (hdepth : a+q ≤ b) (F : Equation q)
    (haF : F.IsHomogeneous a) (formDegree : ∀ d ∈ F.vars, d.degree = b)
    (marked : ∀ h, F.IsWeightedHomogeneous (coefficientMarkerWeight h) 1)
    (split_zero : aeval (formalCoefficients b q) F = 0)
    (factor : FactorDerivativeVanishes b q F)
    (same_degree : FewerMarkerDetection q a b)
    (lower_degree : FewerMarkerDetection q (a-1) b) : F = 0 := by
  apply higher_marker_equation_zero ha hq hdepth F haF formDegree marked factor
  · intro h k
    apply same_degree (univ.erase h) (by simp) (equationShear h k F)
      (equationShear_total_homogeneous F (by omega) haF h k)
      (equationShear_form_degree F formDegree h k)
      _ (equationShear_split_zero F h k split_zero)
    intro j
    have he := equationShear_marker_homogeneous F marked h k j
    by_cases hh : j=h <;> simpa [hh] using he
  · intro d hd hpos hzero
    let J : Finset (Fin q) := univ.filter (fun j => d (.inr j) = 0)
    have hJ : J ≠ univ := by
      intro he
      let h : Fin q := ⟨0,by omega⟩
      have hm : h ∈ J := he ▸ mem_univ h
      exact (Nat.ne_of_gt hpos) (mem_filter.mp hm).2
    apply lower_degree J hJ _ (haF.pderiv (i:=d))
      (fun j hj => formDegree j (vars_pderiv_subset F d hj)) _ hzero
    intro j
    apply (marked j).pderiv
    have hh := exponent_squarefree_at F (marked j) d hd
    dsimp [J,coefficientMarkerWeight]
    by_cases hz : d (Sum.inr j) = 0
    · simp [hz]
    · have hone : d (Sum.inr j) = 1 := by omega
      simp [hone]

end
end Foulkes.MarkedBinary
