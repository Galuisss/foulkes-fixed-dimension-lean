import Foulkes.Parts.SchurPositive

namespace Foulkes.FixedScale.Parts

open scoped BigOperators Classical
open Finset MvPolynomial Foulkes.Finite OAI.Problem346.FiniteCharacter Representation

noncomputable section

variable {I G V : Type} [Fintype I] [Group G] [Fintype G]
variable [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable (γ : G →* Equiv.Perm I) (ρ : Representation ℂ G V) {t : ℕ}

/-- The fixed-colouring trace of a position permutation, with coordinate weights. -/
def colouringTrace (g : Equiv.Perm I) (t : ℕ) : MvPolynomial (Fin t) ℂ :=
  ∑ c : {c : PositionColourings I (Fin t) // g • c = c},
    monomial (stripExponent (colouringContent c.val)) 1

/-- Weighted character pairing with the position action on the tensor power. -/
def complexRepresentationWeight (t : ℕ) : MvPolynomial (Fin t) ℂ :=
  C ((Nat.card G : ℂ)⁻¹) * ∑ g : G, C (ρ.character g⁻¹) * colouringTrace (γ g) t

/-- The tensor-content multiplicity of a finite representation of a position group. -/
def representationWeight (t : ℕ) : P t :=
  ∑ l ∈ piAntidiag (univ : Finset (Fin t)) (Fintype.card I),
    monomial (stripExponent l)
      (Module.finrank ℂ (IntertwiningMap ρ ((youngPermutationRep I (Fin t) l).comp γ)) : ℤ)

theorem colouringContent_sum (c : PositionColourings I (Fin t)) :
    ∑ j, colouringContent c j = Fintype.card I := by
  simp only [colouringContent, Nat.card_eq_fintype_card, ← Fintype.card_sigma]
  exact Fintype.card_congr (Equiv.sigmaFiberEquiv c)

private def fixedContentEquiv (g : Equiv.Perm I) (l : Fin t → ℕ) :
    {c : {c : PositionColourings I (Fin t) // g • c = c} // colouringContent c.val = l} ≃
      {c : ContentColourings I (Fin t) l // g • c = c} where
  toFun c :=
    ⟨⟨c.val.val, congrFun c.property⟩, Subtype.ext c.val.property⟩
  invFun c :=
    ⟨⟨c.val.val, congrArg Subtype.val c.property⟩, funext c.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem coeff_colouringTrace (g : Equiv.Perm I) (l : Fin t → ℕ) :
    (colouringTrace g t).coeff (stripExponent l) =
      (youngPermutationRep I (Fin t) l).character g := by
  rw [colouringTrace, permutationRep_character, ← Nat.card_congr (fixedContentEquiv g l)]
  simp [coeff_monomial, stripExponent_inj, Nat.card_eq_fintype_card, Fintype.card_subtype, eq_comm]

omit [FiniteDimensional ℂ V] in
theorem coeff_complexRepresentationWeight (l : Fin t → ℕ) :
    (complexRepresentationWeight γ ρ t).coeff (stripExponent l) =
      characterPairing ρ.character (fun g => (youngPermutationRep I (Fin t) l).character (γ g)) := by
  simp only [complexRepresentationWeight, coeff_C_mul, coeff_sum, coeff_colouringTrace, characterPairing,
    mul_comm (ρ.character _)]

theorem characterPairing_eq_finrank' {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (σ : Representation ℂ G W) :
    characterPairing ρ.character σ.character = (Module.finrank ℂ (IntertwiningMap ρ σ) : ℂ) := by
  have : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (by exact_mod_cast Nat.ne_of_gt (Nat.card_pos (α := G)))
  rw [characterPairing, Representation.card_inv_mul_sum_char_mul_char_eq_finrank]

omit [Fintype G] [FiniteDimensional ℂ V] in
theorem coeff_representationWeight (l : Fin t → ℕ) :
    (representationWeight γ ρ t).coeff (stripExponent l) =
      (Module.finrank ℂ (IntertwiningMap ρ ((youngPermutationRep I (Fin t) l).comp γ)) : ℤ) := by
  unfold representationWeight
  rw [coeff_sum, sum_eq_single l]
  · rw [coeff_monomial, ite_eq_left rfl]
  · intro u _ h
    rw [coeff_monomial, ite_eq_right (fun h' => h (stripExponent_inj.1 h'))]
  · intro hl
    have he : IsEmpty (ContentColourings I (Fin t) l) := ⟨fun c =>
      hl (mem_piAntidiag.2 ⟨by simpa only [c.property] using colouringContent_sum c.val, by simp⟩)⟩
    have : Subsingleton (IntertwiningMap ρ ((youngPermutationRep I (Fin t) l).comp γ)) := by
      refine ⟨fun f g => ?_⟩
      ext v u
      exact isEmptyElim u
    rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero, coeff_monomial, ite_eq_left rfl]

/-- The finite character and integral tensor-content definitions agree. -/
theorem map_representationWeight :
    map (Int.castRingHom ℂ) (representationWeight γ ρ t) = complexRepresentationWeight γ ρ t := by
  ext e
  let l : Fin t → ℕ := fun i => e i
  have he : stripExponent l = e := by ext i; simp [l]
  rw [← he, coeff_map, coeff_representationWeight, coeff_complexRepresentationWeight]
  change _ = characterPairing ρ.character (Representation.character ((youngPermutationRep I (Fin t) l).comp γ))
  rw [characterPairing_eq_finrank', map_natCast]

omit [Fintype G] [FiniteDimensional ℂ V] in
theorem representationWeight_homogeneous :
    (representationWeight γ ρ t).IsHomogeneous (Fintype.card I) := by
  unfold representationWeight
  refine IsHomogeneous.sum _ _ _ (fun l hl => isHomogeneous_monomial _ ?_)
  simp only [Finsupp.degree_eq_sum, stripExponent_apply]
  exact (mem_piAntidiag.1 hl).1

/-- Alternating the weight polynomial pairs with the restricted Young determinant character. -/
theorem representationWeight_pairing (l : Fin t → ℕ) :
    (((representationWeight γ ρ t * stripAlternant (weightStaircase t)).coeff
      (stripExponent (youngShifted l)) : ℤ) : ℂ) =
    characterPairing ρ.character (fun g => jacobiTrudiYoungCharacter I l (γ g)) := by
  unfold stripAlternant jacobiTrudiYoungCharacter
  rw [characterPairing_sum]
  simp only [mul_sum, coeff_sum, coeff_mul_monomial', Int.cast_sum]
  apply sum_congr rfl
  intro σ _
  have hcond : stripExponent (fun i => weightStaircase t (σ i)) ≤ stripExponent (youngShifted l) ↔
      ∀ i, 0 ≤ jacobiTrudiContent l σ i := by
    change (∀ i, stripExponent (fun j => weightStaircase t (σ j)) i ≤
      stripExponent (youngShifted l) i) ↔ _
    simp only [stripExponent_apply]
    constructor
    · intro h i
      have hi := i.isLt
      have hs := (σ i).isLt
      have hh := h i
      dsimp [weightStaircase, youngShifted, jacobiTrudiContent] at *
      omega
    · intro h i
      have hi := i.isLt
      have hs := (σ i).isLt
      have hh := h i
      dsimp [weightStaircase, youngShifted, jacobiTrudiContent] at *
      omega
  have hdiff : stripExponent (youngShifted l) - stripExponent (fun i => weightStaircase t (σ i)) =
      stripExponent (fun i => (jacobiTrudiContent l σ i).toNat) := by
    ext i
    simp only [Finsupp.coe_tsub, Pi.sub_apply, stripExponent_apply]
    have hi := i.isLt
    have hs := (σ i).isLt
    dsimp [weightStaircase, youngShifted, jacobiTrudiContent]
    omega
  simp only [hcond, hdiff]
  split_ifs with h
  · have he := congrArg (fun p : MvPolynomial (Fin t) ℂ =>
      p.coeff (stripExponent (fun i => (jacobiTrudiContent l σ i).toNat)))
      (map_representationWeight γ ρ (t := t))
    rw [coeff_map, coeff_complexRepresentationWeight] at he
    push_cast
    rw [← he]
    exact mul_comm _ _
  · simp

theorem representationWeight_schurPositive :
    SchurPositive (representationWeight γ ρ t) := by
  intro l hl
  by_cases h : (∑ i, l i) = Fintype.card I
  · obtain ⟨T, hT⟩ := jacobiTrudiYoungCharacter_is_irreducible I t l hl h
    have he := congrArg Complex.re (representationWeight_pairing γ ρ l)
    rw [hT, Complex.intCast_re] at he
    change _ = (characterPairing ρ.character (Representation.character (T.rep.comp γ))).re at he
    rw [characterPairing_re_eq_finrank] at he
    exact_mod_cast he.ge.trans' (Nat.cast_nonneg _)
  · have he : (representationWeight γ ρ t * stripAlternant (weightStaircase t)).coeff
        (stripExponent (youngShifted l)) = 0 := by
      apply ((representationWeight_homogeneous γ ρ (t := t)).mul (stripAlternant_isHomogeneous _)).coeff_eq_zero
      simp only [Finsupp.degree_eq_sum, stripExponent_apply, youngShifted, sum_add_distrib]
      exact fun e => h (Nat.add_right_cancel e)
    rw [he]

end
end Foulkes.FixedScale.Parts
