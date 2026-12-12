import Foulkes.Finite.CharacterVirtual

namespace OAI.Problem346.FiniteCharacter

noncomputable section
open scoped BigOperators Classical
open Representation

/-- Joint fibre cardinalities of two ordinary position colourings. -/
def jointContent {I : Type} {k l : ℕ}
    (f : PositionColourings I (Fin k)) (g : PositionColourings I (Fin l)) :
    Matrix (Fin k) (Fin l) ℕ :=
  fun i j => Nat.card {p : I // f p = i ∧ g p = j}

theorem jointContent_row {I : Type} [Fintype I] {k l : ℕ}
    (f : PositionColourings I (Fin k)) (g : PositionColourings I (Fin l)) (i : Fin k) :
    (∑ j, jointContent f g i j) = colouringContent f i := by
  simp only [jointContent, colouringContent, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Finset.card_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  by_cases h : f p = i <;> simp [h]

theorem jointContent_col {I : Type} [Fintype I] {k l : ℕ}
    (f : PositionColourings I (Fin k)) (g : PositionColourings I (Fin l)) (j : Fin l) :
    (∑ i, jointContent f g i j) = colouringContent g j := by
  simp only [jointContent, colouringContent, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Finset.card_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  by_cases h : g p = j <;> simp [h]

theorem jointContent_smul {I : Type} {k l : ℕ} (σ : Equiv.Perm I)
    (f : PositionColourings I (Fin k)) (g : PositionColourings I (Fin l)) :
    jointContent (σ • f) (σ • g) = jointContent f g := by
  funext i j
  apply Nat.card_congr
  exact Equiv.subtypeEquiv σ.symm (fun _ => Iff.rfl)

/-- Equal joint content gives an actual simultaneous permutation of positions. -/
theorem exists_permutation_of_jointContent_eq {I : Type} [Fintype I] {k l : ℕ}
    (f f' : PositionColourings I (Fin k)) (g g' : PositionColourings I (Fin l))
    (h : jointContent f g = jointContent f' g') :
    ∃ σ : Equiv.Perm I, (∀ p, f' (σ p) = f p) ∧ ∀ p, g' (σ p) = g p := by
  let u : I → Fin k × Fin l := fun p => (f p, g p)
  let v : I → Fin k × Fin l := fun p => (f' p, g' p)
  have hc (c : Fin k × Fin l) : Fintype.card {p // u p = c} = Fintype.card {p // v p = c} := by
    have hh := congrFun (congrFun h c.1) c.2
    change Nat.card {p // f p = c.1 ∧ g p = c.2} =
      Nat.card {p // f' p = c.1 ∧ g' p = c.2} at hh
    rcases c with ⟨i, j⟩
    simpa only [Nat.card_eq_fintype_card, u, v, Prod.mk.injEq] using hh
  let e (c : Fin k × Fin l) : {p // u p = c} ≃ {p // v p = c} := Fintype.equivOfCardEq (hc c)
  refine ⟨Equiv.ofFiberEquiv e, ?_, ?_⟩
  · intro p
    exact congrArg Prod.fst (Equiv.ofFiberEquiv_map e p)
  · intro p
    exact congrArg Prod.snd (Equiv.ofFiberEquiv_map e p)

/-- Ordinary natural-margin contingency matrices. -/
abbrev Contingency {k l : ℕ} (rows : Fin k → ℕ) (cols : Fin l → ℕ) :=
  {M : Matrix (Fin k) (Fin l) ℕ // (∀ i, ∑ j, M i j = rows i) ∧ ∀ j, ∑ i, M i j = cols j}

private def cellIndexEquiv {k l : ℕ} (M : Matrix (Fin k) (Fin l) ℕ)
    (i : Fin k) (j : Fin l) :
    {p : (Σ i, Σ j, Fin (M i j)) // p.1 = i ∧ p.2.1 = j} ≃ Fin (M i j) where
  toFun p := by
    obtain ⟨⟨i', j', r⟩, hi, hj⟩ := p
    dsimp at hi hj
    subst i'
    subst j'
    exact r
  invFun r := ⟨⟨i, j, r⟩, rfl, rfl⟩
  left_inv := by
    rintro ⟨⟨i', j', r⟩, hi, hj⟩
    dsimp at hi hj
    subst i'
    subst j'
    rfl
  right_inv _ := rfl

set_option backward.isDefEq.respectTransparency false in
/-- Every natural contingency table of the correct degree is realized by two
colourings of the actual position set. -/
theorem exists_pair_of_contingency {I : Type} [Fintype I] {k l : ℕ}
    (rows : Fin k → ℕ) (cols : Fin l → ℕ) (hdegree : ∑ i, rows i = Fintype.card I)
    (M : Contingency rows cols) :
    ∃ f : ContentColourings I (Fin k) rows, ∃ g : ContentColourings I (Fin l) cols,
      jointContent f.val g.val = M.val := by
  let J : Type := Σ i : Fin k, Σ j : Fin l, Fin (M.val i j)
  let : Fintype J := inferInstanceAs (Fintype (Σ i : Fin k, Σ j : Fin l, Fin (M.val i j)))
  have hc : Fintype.card I = Fintype.card J := by
    simp only [J, Fintype.card_sigma, Fintype.card_fin]
    simp_rw [M.property.1]
    exact hdegree.symm
  let e : I ≃ J := Fintype.equivOfCardEq hc
  let f : PositionColourings I (Fin k) := fun p => (e p).1
  let g : PositionColourings I (Fin l) := fun p => (e p).2.1
  have hM : jointContent f g = M.val := by
    funext i j
    change Nat.card {p : I // (e p).1 = i ∧ (e p).2.1 = j} = M.val i j
    rw [Nat.card_congr ((e.subtypeEquiv (fun _ => Iff.rfl)).trans (cellIndexEquiv M.val i j))]
    simp
  have hf : ∀ i, colouringContent f i = rows i := by
    intro i
    rw [← jointContent_row f g, hM]
    exact M.property.1 i
  have hg : ∀ j, colouringContent g j = cols j := by
    intro j
    rw [← jointContent_col f g, hM]
    exact M.property.2 j
  exact ⟨⟨f, hf⟩, ⟨g, hg⟩, hM⟩


abbrev YoungPair (I : Type) {k l : ℕ} (rows : Fin k → ℕ) (cols : Fin l → ℕ) :=
  ContentColourings I (Fin k) rows × ContentColourings I (Fin l) cols

def youngPairTable {I : Type} [Fintype I] {k l : ℕ}
    {rows : Fin k → ℕ} {cols : Fin l → ℕ} (x : YoungPair I rows cols) : Contingency rows cols :=
  ⟨jointContent x.1.val x.2.val,
    fun i => (jointContent_row x.1.val x.2.val i).trans (x.1.property i),
    fun j => (jointContent_col x.1.val x.2.val j).trans (x.2.property j)⟩

theorem youngPairTable_smul {I : Type} [Fintype I] {k l : ℕ}
    {rows : Fin k → ℕ} {cols : Fin l → ℕ} (σ : Equiv.Perm I) (x : YoungPair I rows cols) :
    youngPairTable (σ • x) = youngPairTable x := by
  apply Subtype.ext
  exact jointContent_smul σ x.1.val x.2.val

/-- The diagonal orbit of a pair of words is classified by its contingency matrix. -/
def youngPairOrbitTable {I : Type} [Fintype I] {k l : ℕ}
    {rows : Fin k → ℕ} {cols : Fin l → ℕ} :
    OrbitSpace (Equiv.Perm I) (YoungPair I rows cols) → Contingency rows cols :=
  Quotient.lift youngPairTable (by
    intro x y h
    obtain ⟨σ, hσ⟩ := h
    rw [← hσ]
    exact youngPairTable_smul σ y)

theorem youngPairOrbitTable_injective {I : Type} [Fintype I] {k l : ℕ}
    {rows : Fin k → ℕ} {cols : Fin l → ℕ} :
    Function.Injective (youngPairOrbitTable (I := I) (rows := rows) (cols := cols)) := by
  intro q r
  induction q using Quotient.inductionOn with | h x =>
    induction r using Quotient.inductionOn with | h y =>
      intro h
      have hxy : jointContent x.1.val x.2.val = jointContent y.1.val y.2.val :=
        congrArg Subtype.val h
      obtain ⟨σ, hf, hg⟩ := exists_permutation_of_jointContent_eq
        x.1.val y.1.val x.2.val y.2.val hxy
      apply Quotient.sound
      refine ⟨σ⁻¹, Prod.ext ?_ ?_⟩
      · apply Subtype.ext
        funext p
        exact hf p
      · apply Subtype.ext
        funext p
        exact hg p

theorem youngPairOrbitTable_surjective {I : Type} [Fintype I] {k l : ℕ}
    {rows : Fin k → ℕ} {cols : Fin l → ℕ} (hdegree : ∑ i, rows i = Fintype.card I) :
    Function.Surjective (youngPairOrbitTable (I := I) (rows := rows) (cols := cols)) := by
  intro M
  obtain ⟨f, g, hM⟩ := exists_pair_of_contingency rows cols hdegree M
  refine ⟨Quotient.mk _ (f, g), ?_⟩
  apply Subtype.ext
  exact hM

/-- Actual Young-pair orbits are in bijection with all natural contingency matrices
of the prescribed margins and degree. -/
def youngPairOrbitEquivContingency {I : Type} [Fintype I] {k l : ℕ}
    (rows : Fin k → ℕ) (cols : Fin l → ℕ) (hdegree : ∑ i, rows i = Fintype.card I) :
    OrbitSpace (Equiv.Perm I) (YoungPair I rows cols) ≃ Contingency rows cols :=
  Equiv.ofBijective youngPairOrbitTable
    ⟨youngPairOrbitTable_injective, youngPairOrbitTable_surjective hdegree⟩

/-- The actual scalar product of ordered Young permutation characters counts
ordinary natural-margin contingency matrices. -/
theorem young_characterPairing_eq_contingency {I : Type} [Fintype I] {k l : ℕ}
    (rows : Fin k → ℕ) (cols : Fin l → ℕ) (hdegree : ∑ i, rows i = Fintype.card I) :
    characterPairing (youngPermutationRep I (Fin k) rows).character
      (youngPermutationRep I (Fin l) cols).character = (Nat.card (Contingency rows cols) : ℂ) := by
  rw [characterPairing_permutation,
    Nat.card_congr (youngPairOrbitEquivContingency rows cols hdegree)]

end
end OAI.Problem346.FiniteCharacter
