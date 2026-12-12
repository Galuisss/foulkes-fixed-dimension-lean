import Foulkes.MarkedBinary.CoefficientGradient

namespace Foulkes.MarkedBinary

open MvPolynomial Finset
open scoped BigOperators Classical
noncomputable section

private theorem markedDirection_monomial_formula {q : ℕ} (J : Finset (Fin q)) (dx : Fin 2 →₀ ℕ) :
    markedDirection J (monomial dx 1) =
      monomial ((∑ h ∈ J, Finsupp.single (Sum.inr h) 1) + dx.mapDomain Sum.inl) 1 := by
  have hy : (∏ h ∈ J, X (.inr h) : MvPolynomial (FormLetter q) ℂ) =
      monomial (∑ h ∈ J, Finsupp.single (.inr h) 1) 1 := by
    rw [monomial_sum_one]
    rfl
  simp only [markedDirection, LinearMap.coe_mk, AddHom.coe_mk, hy, rename_monomial,
    monomial_mul_monomial, mul_one]

private theorem markedDirection_monomial {b q : ℕ} {d : FormIndex q}
    (hdeg : d.degree = b) (hsq : ∀ h : Fin q, d (.inr h) ≤ 1) :
    ∃ (J : Finset (Fin q)) (S : Binary), S.IsHomogeneous (b-J.card) ∧
      markedDirection J S = monomial d 1 := by
  let J := (univ : Finset (Fin q)).filter (fun h => d (.inr h) = 1)
  let dx : Fin 2 →₀ ℕ := (Finsupp.sumFinsuppEquivProdFinsupp d).1
  let dy : FormIndex q := ∑ h ∈ J, Finsupp.single (.inr h) 1
  have hdxInl (k : Fin 2) : dx.mapDomain (Sum.inl : Fin 2 → FormLetter q) (.inl k) = d (.inl k) := by
    rw [Finsupp.mapDomain_apply_of_injective Sum.inl_injective]
    rfl
  have hdxInr (h : Fin q) : dx.mapDomain (Sum.inl : Fin 2 → FormLetter q) (.inr h) = 0 :=
    Finsupp.mapDomain_of_notMem_range dx _ (by simp)
  have hdyInl (k : Fin 2) : dy (.inl k) = 0 := by
    simp [dy]
  have hdyInr (h : Fin q) : dy (.inr h) = d (.inr h) := by
    have he : (if h ∈ J then 1 else 0) = d (Sum.inr h) := by
      by_cases hh : d (Sum.inr h) = 1
      · simp [J,hh]
      · have hz : d (Sum.inr h) = 0 := by have hl := hsq h; omega
        simp [J,hz]
    simpa only [dy, Finsupp.finsetSum_apply, Finsupp.single_apply, Sum.inr.injEq,
      Finset.sum_ite_eq'] using he
  have hd : dy + dx.mapDomain Sum.inl = d := by
    apply Finsupp.ext
    rintro (k | h)
    · rw [Finsupp.add_apply,hdyInl,hdxInl,zero_add]
    · rw [Finsupp.add_apply,hdyInr,hdxInr,add_zero]
  have hdegree : (dy + dx.mapDomain (Sum.inl : Fin 2 → FormLetter q)).degree = b :=
    (congrArg Finsupp.degree hd).trans hdeg
  have hdy : dy.degree = J.card := by
    simp [dy, Finsupp.degree_eq_weight_one, Finsupp.weight_single]
  have hadd : (dy + dx.mapDomain Sum.inl).degree = dy.degree + dx.degree := by
    rw [Finsupp.degree_eq_weight_one, map_add, ← Finsupp.degree_eq_weight_one,
      Finsupp.degree_mapDomain]
  rw [hadd,hdy] at hdegree
  exact ⟨J,monomial dx 1,isHomogeneous_monomial _ (by omega),
    (markedDirection_monomial_formula J dx).trans (congrArg (fun s => monomial s 1) hd)⟩

theorem exponent_squarefree_at {q : ℕ} (F : Equation q) {h : Fin q}
    (hom : F.IsWeightedHomogeneous (coefficientMarkerWeight h) 1)
    (d : FormIndex q) (hd : d ∈ F.vars) :
    d (.inr h) ≤ 1 := by
  obtain ⟨s,hs,hds⟩ := (mem_vars_iff_mem_support d).mp hd
  have hw := hom (mem_support_iff.mp hs)
  rw [Finsupp.weight_apply, Finsupp.sum] at hw
  have hd1 : 1 ≤ s d := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hds)
  have hle := Finset.single_le_sum (f:=fun u => s u • coefficientMarkerWeight h u)
    (fun u (_ : u ∈ s.support) => Nat.zero_le _) hds
  rw [hw, nsmul_eq_mul] at hle
  exact (Nat.le_mul_of_pos_left _ hd1).trans hle

/-- A marked equation is determined by the derivatives in all coefficients
which contain that marker. -/
theorem equation_zero_of_marked_partials {q : ℕ} (h : Fin q) (F : Equation q)
    (hom : F.IsWeightedHomogeneous (coefficientMarkerWeight h) 1)
    (hz : ∀ d ∈ F.vars, 0 < d (.inr h) → pderiv d F = 0) : F = 0 := by
  apply MvPolynomial.ext
  intro m
  by_contra! hm
  have hmem : m ∈ F.support := mem_support_iff.mpr (by simpa using hm)
  have hw := hom (mem_support_iff.mp hmem)
  rw [Finsupp.weight_apply,Finsupp.sum] at hw
  have hd : ∃ d ∈ m.support, 0 < coefficientMarkerWeight h d := by
    by_contra! hh
    simp only [Nat.le_zero] at hh
    have hzero : (∑ d ∈ m.support, m d • coefficientMarkerWeight h d) = 0 :=
      Finset.sum_eq_zero fun d hd => by rw [hh d hd,smul_zero]
    omega
  obtain ⟨d,hd,hdpos⟩ := hd
  have hdvars : d ∈ F.vars := support_subset_vars_of_mem_support hmem hd
  have hder := congrArg (fun P : Equation q => P.coeff (m-Finsupp.single d 1)) (hz d hdvars hdpos)
  rw [coeff_pderiv, Finsupp.sub_add_single_one_cancel (Finsupp.mem_support_iff.mp hd)] at hder
  simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hder
  have hval : (m - Finsupp.single d (1 : ℕ)) d + 1 = m d := by
    simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]
    have h := Finsupp.mem_support_iff.mp hd
    omega
  have hcast : ((m - Finsupp.single d (1 : ℕ)) d : ℂ) + 1 = (m d : ℂ) := by exact_mod_cast hval
  rw [hcast] at hder
  exact (mem_support_iff.mp hmem) ((mul_eq_zero.mp hder).resolve_right (Nat.cast_ne_zero.mpr
    (Finsupp.mem_support_iff.mp hd)))

/-- A vanishing split gradient along every marked direction supplies the induction
hypothesis for every marked coordinate derivative. -/
theorem equation_zero_of_gradient_reduction {b q : ℕ} (h : Fin q) (F : Equation q)
    (formDegree : ∀ d ∈ F.vars, d.degree = b)
    (hom : ∀ h, F.IsWeightedHomogeneous (coefficientMarkerWeight h) 1)
    (grad : ∀ J S, S.IsHomogeneous (b-J.card) → coefficientGradient (b:=b) F J S = 0)
    (induct : ∀ d ∈ F.vars, 0 < d (.inr h) →
      aeval (formalCoefficients b q) (pderiv d F) = 0 → pderiv d F = 0) :
    F = 0 := by
  have hz (d : FormIndex q) (hd : d ∈ F.vars) (hp : 0 < d (.inr h)) : pderiv d F = 0 := by
    apply induct d hd hp
    obtain ⟨J,S,hS,hdir⟩ := markedDirection_monomial (formDegree d hd)
      (fun h => exponent_squarefree_at F (hom h) d hd)
    have hh := grad J S hS
    rw [coefficientGradient_apply, hdir, Finset.sum_eq_single_of_mem d hd] at hh
    · simpa using hh
    · intro r _ hr
      simp [coeff_monomial, Ne.symm hr]
  exact equation_zero_of_marked_partials h F (hom h) hz

end
end Foulkes.MarkedBinary
