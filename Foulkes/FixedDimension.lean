import Foulkes.Finite.DominantOrder

/-! Schur comparison in a fixed alphabet. Only constituents visible on
the tensor power of the given coordinate space enter the comparison. -/

namespace OAI.Problem346.FiniteCharacter
noncomputable section
open scoped Classical TensorProduct
open Representation

variable {G A B X : Type} [Group G] [AddCommGroup A] [Module ℂ A]
  [AddCommGroup B] [Module ℂ B]

/-- Span of all vectors fixed by the stabilizer of some basis element. -/
def visiblePart (ρ : Representation ℂ G A) (X : Type) [MulAction G X] :
    Subrepresentation ρ where
  toSubmodule := Submodule.span ℂ {v | ∃ x : X, ∀ g : G, g • x = x → ρ g v = v}
  apply_mem_toSubmodule g := by
    change Submodule.span ℂ _ ≤ Submodule.comap (ρ g) (Submodule.span ℂ _)
    apply Submodule.span_le.mpr
    rintro v ⟨x,h⟩
    refine Submodule.subset_span ⟨g • x, fun k hk => ?_⟩
    have hv := h (g⁻¹ * (k * g)) (by rw [mul_smul, mul_smul, hk, inv_smul_smul])
    simpa only [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left] using
      congrArg (ρ g) hv

def visibleInclusion (ρ : Representation ℂ G A) (X : Type) [MulAction G X] :
    IntertwiningMap (visiblePart ρ X).toRepresentation ρ where
  toLinearMap := (visiblePart ρ X).toSubmodule.subtype
  isIntertwining' _ := rfl

variable [Fintype G] [MulAction G X]

/-- On tensor coinvariants, averaging the first factor over the stabilizer
of the second leaves a pure tensor unchanged. -/
theorem visible_projection {ρ : Representation ℂ G A} {π : Representation ℂ G B}
    (b : Module.Basis X ℂ B) (hb : ∀ g x, π g (b x) = b (g • x))
    (p : IntertwiningMap ρ (visiblePart ρ X).toRepresentation)
    (hp : p.comp (visibleInclusion ρ X) = IntertwiningMap.id _) :
    Function.Injective (Coinvariants.map _ _ (p.rTensor π)) := by
  let i := visibleInclusion ρ X
  have he : (Coinvariants.map _ _ (i.rTensor π)).comp (Coinvariants.map _ _ (p.rTensor π)) =
      LinearMap.id := by
    apply Coinvariants.hom_ext
    apply TensorProduct.ext
    apply LinearMap.ext
    intro v
    apply b.ext
    intro x
    let H := MulAction.stabilizer G x
    let w := ∑ h : H, ρ h.val v
    have hw : w ∈ (visiblePart ρ X).toSubmodule := by
      refine Submodule.subset_span ⟨x, fun k hk => ?_⟩
      dsimp only [w]
      rw [map_sum]
      apply Fintype.sum_equiv (Equiv.mulLeft (⟨k, hk⟩ : H))
      intro h
      change ρ k (ρ h.val v) = ρ (k * h.val) v
      rw [map_mul, Module.End.mul_apply]
    have hi : i (p w) = w := congrArg (fun L : IntertwiningMap _ _ =>
      (L ⟨w,hw⟩).val) hp
    let q := Coinvariants.mk (ρ.tprod π)
    have avg (u : A) : q ((∑ h : H, ρ h.val u) ⊗ₜ[ℂ] b x) =
        (Fintype.card H : ℂ) • q (u ⊗ₜ[ℂ] b x) := by
      rw [TensorProduct.sum_tmul, map_sum, Nat.cast_smul_eq_nsmul,
        ← Finset.card_univ, ← Finset.sum_const]
      apply Finset.sum_congr rfl
      intro h _
      have hx : π h.val (b x) = b x := (hb _ _).trans (congrArg b h.property)
      have ht := Coinvariants.mk_self_apply (ρ.tprod π) h.val (u ⊗ₜ[ℂ] b x)
      change q (ρ h.val u ⊗ₜ[ℂ] π h.val (b x)) = _ at ht
      rwa [hx] at ht
    change q (i (p v) ⊗ₜ[ℂ] b x) = q (v ⊗ₜ[ℂ] b x)
    apply smul_right_injective _ (show (Fintype.card H : ℂ) ≠ 0 by exact_mod_cast Fintype.card_ne_zero)
    dsimp only
    rw [← avg, ← avg]
    dsimp only [w] at hi
    simp only [map_sum, IntertwiningMap.isIntertwining] at hi
    rw [hi]
  exact (show Function.LeftInverse (Coinvariants.map _ _ (i.rTensor π))
    (Coinvariants.map _ _ (p.rTensor π)) from fun z => LinearMap.congr_fun he z).injective

/-- A simple constituent of the visible space has a nonzero vector
fixed by a basis stabilizer. -/
theorem visible_fixed_vector [FiniteDimensional ℂ A] (ρ : Representation ℂ G A)
    (X : Type) [MulAction G X] (T : ComplexIrrep G)
    (ht : 0 < Module.finrank ℂ (IntertwiningMap T.rep (visiblePart ρ X).toRepresentation)) :
    ∃ (x : X) (v : T.Carrier), v ≠ 0 ∧ ∀ g : G, g • x = x → T.rep g v = v := by
  let S := (visiblePart ρ X).toRepresentation
  have hpos : 0 < (characterPairing T.rep.character S.character).re := by
    rw [characterPairing_re_eq_finrank]
    exact_mod_cast ht
  rw [characterPairing_comm, characterPairing_re_eq_finrank] at hpos
  have hd : 0 < Module.finrank ℂ (IntertwiningMap S T.rep) := by exact_mod_cast hpos
  obtain ⟨f,hf⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hd
  obtain ⟨p,hp⟩ := intertwining_exists_retraction (visibleInclusion ρ X) Subtype.val_injective
  let L := f.comp p
  by_contra hn
  have hzero : (visiblePart ρ X).toSubmodule ≤ LinearMap.ker L.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro v ⟨x,hx⟩
    change L v = 0
    by_contra h
    exact hn ⟨x,L v,h,fun g hg => by rw [← IntertwiningMap.isIntertwining, hx g hg]⟩
  apply hf
  apply IntertwiningMap.ext
  apply LinearMap.ext
  intro v
  have hz : f (p (visibleInclusion ρ X v)) = 0 := hzero v.property
  rw [show p (visibleInclusion ρ X v) = v from congrArg
    (fun M : IntertwiningMap S S => M v) hp] at hz
  exact hz

variable {I : Type} [Fintype I]

theorem visible_detected {r : ℕ} [FiniteDimensional ℂ A]
    (ρ : Representation ℂ (Equiv.Perm I) A) (T : ComplexIrrep (Equiv.Perm I))
    (ht : 0 < Module.finrank ℂ (IntertwiningMap T.rep
      (visiblePart ρ (PositionColourings I (Fin r))).toRepresentation)) :
    ∃ l : DominantContent r (Fintype.card I),
      jacobiTrudiYoungCharacter I l.val = T.rep.character := by
  obtain ⟨x,v,hv,hfix⟩ := visible_fixed_vector ρ _ T ht
  let l := colouringContent x
  let c : ContentColourings I (Fin r) l := ⟨x,fun _ => rfl⟩
  obtain ⟨f,hf⟩ := perm_hom_ne_zero T.rep c v hv (fun g hg =>
    hfix g (congrArg (fun y : ContentColourings I (Fin r) l => y.val) hg))
  let Y := (youngPermutationRep I (Fin r) l).character
  have hY : characterPairing T.rep.character Y ≠ 0 := by
    intro hz
    have h := congrArg Complex.re hz
    dsimp only [Y] at h
    rw [characterPairing_comm, characterPairing_re_eq_finrank, Complex.zero_re] at h
    have hd : 0 < Module.finrank ℂ (IntertwiningMap (youngPermutationRep I (Fin r) l) T.rep) :=
      Module.finrank_pos_iff_exists_ne_zero.mpr ⟨f,hf⟩
    exact hd.ne' (by exact_mod_cast h)
  let J := DominantContent r (Fintype.card I)
  let χ (m : J) := jacobiTrudiYoungCharacter I m.val
  have hmem : Y ∈ Submodule.span ℂ (Set.range χ) := by
    rw [jt_span_eq_young r (Fintype.card I) (fun u w => by
      rw [jacobiTrudiYoungCharacter_orthogonality I r u.val w.val u.property.1 w.property.1
        u.property.2 w.property.2]
      simp only [Subtype.val_inj])]
    let σ := Tuple.sort (α := ℕᵒᵈ) l
    have hsum : ∑ i, l i = Fintype.card I := by
      rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv (x : I → Fin r)),
        Fintype.card_sigma]
      simp only [l,colouringContent,Nat.card_eq_fintype_card]
    let m : J := ⟨l ∘ σ,Tuple.monotone_sort (α := ℕᵒᵈ) l,(Equiv.sum_comp σ l).trans hsum⟩
    exact Submodule.subset_span ⟨m,young_character_recolour l σ⟩
  by_contra! hnone
  apply hY
  suffices hz : Submodule.span ℂ (Set.range χ) ≤ LinearMap.ker
      (pairingFunctional T.rep.character) from hz hmem
  apply Submodule.span_le.mpr
  rintro _ ⟨m,rfl⟩
  obtain ⟨U,hU⟩ := jacobiTrudiYoungCharacter_is_irreducible I r m.val
    m.property.1 m.property.2
  change characterPairing T.rep.character (jacobiTrudiYoungCharacter I m.val) = 0
  rw [hU]
  let : Invertible (Nat.card (Equiv.Perm I) : ℂ) :=
    invertibleOfNonzero (by exact_mod_cast Nat.card_pos.ne')
  have horth : characterPairing T.rep.character U.rep.character =
      if Nonempty (Representation.Equiv T.rep U.rep) then 1 else 0 :=
    Representation.char_orthonormal U.rep T.rep
  rw [horth, ite_eq_right]
  rintro ⟨e⟩
  exact hnone m (hU.trans (Representation.char_iso e).symm)

/-- Compare only those irreducibles detected on the chosen alphabet. -/
theorem embedding_after_evaluation {r : ℕ} [FiniteDimensional ℂ A] [FiniteDimensional ℂ B]
    (ρ : Representation ℂ (Equiv.Perm I) A) (σ : Representation ℂ (Equiv.Perm I) B)
    (hle : ∀ l : DominantContent r (Fintype.card I),
      (characterPairing ρ.character (jacobiTrudiYoungCharacter I l.val)).re ≤
      (characterPairing σ.character (jacobiTrudiYoungCharacter I l.val)).re) :
    ∃ f : IntertwiningMap ρ σ, Function.Injective (Coinvariants.map _ _
      (f.rTensor (tensorPermutationRep I (Fin r → ℂ)))) := by
  let C := PositionColourings I (Fin r)
  let S := (visiblePart ρ C).toRepresentation
  let i := visibleInclusion ρ C
  have hi : Function.Injective i := Subtype.val_injective
  obtain ⟨p,hp⟩ := intertwining_exists_retraction i hi
  have hiS : ∃ f : IntertwiningMap S σ, Function.Injective f := by
    apply (embedding_iff_irreducible_multiplicities S σ).mpr
    intro T
    by_cases ht : 0 < Module.finrank ℂ (IntertwiningMap T.rep S)
    · obtain ⟨l,hl⟩ := visible_detected (r := r) ρ T ht
      have hh := hle l
      rw [hl, characterPairing_comm, characterPairing_comm σ.character,
        characterPairing_re_eq_finrank, characterPairing_re_eq_finrank] at hh
      exact (finrank_intertwining_le_of_embedding T.rep i hi).trans (by exact_mod_cast hh)
    · omega
  obtain ⟨f,hf⟩ := hiS
  let π := tensorPermutationRep I (Fin r → ℂ)
  have hp' : Function.Injective (Coinvariants.map _ _ (p.rTensor π)) := by
    apply visible_projection (tensorColouringBasis I r) _ p hp
    intro g x
    rw [tensorColouringBasis_apply, tensorColouringBasis_apply]
    exact tensorPermutationRep_tprod _ _ _ _
  refine ⟨f.comp p, ?_⟩
  have hcomp : (f.comp p).rTensor π = (f.rTensor π).comp (p.rTensor π) := by
    apply IntertwiningMap.ext
    apply TensorProduct.ext
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    rfl
  rw [hcomp, ← Coinvariants.map_comp]
  exact (tensor_coinvariants_map_injective π f hf).comp hp'

/-- Weyl extraction of the Schur coefficient of h_n[h_d] in r letters. -/
def schurMultiplicity {r : ℕ} (n d : ℕ) (l : Fin r → ℕ) : ℤ :=
  Foulkes.Finite.alternantCoefficient r d n (fun i => l i + Foulkes.Finite.weightStaircase r i)

private theorem pairing_inst {G : Type} [Group G] (p q : Fintype G)
    (χ ψ : G → ℂ) : @characterPairing G _ p χ ψ = @characterPairing G _ q χ ψ := by
  cases Subsingleton.elim p q
  rfl

theorem fixed_character_order (a b r : ℕ)
    (hle : ∀ l : DominantContent r (a * b), schurMultiplicity a b l.val ≤
      schurMultiplicity b a l.val) (l : DominantContent r (Fintype.card (Fin a × Fin b))) :
    (characterPairing (inducedTrivial (gridBlockGroup a b)).ρ.character
      (jacobiTrudiYoungCharacter (Fin a × Fin b) l.val)).re ≤
    (characterPairing (transposedBlockModule a b).ρ.character
      (jacobiTrudiYoungCharacter (Fin a × Fin b) l.val)).re := by
  have ht := hle ⟨l.val,l.property.1,by simpa only [Fintype.card_prod,Fintype.card_fin]
    using l.property.2⟩
  rw [← alternantCoefficient_eq_actual_characterPairing a b r l.val,
    ← alternantCoefficient_eq_transposed_actual_characterPairing a b r l.val,
    Complex.intCast_re, Complex.intCast_re]
  exact Int.cast_le.mpr ht

theorem glEmbedding_of_evaluation_injection (a b : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V]
    (f : IntertwiningMap (inducedTrivial (gridBlockGroup a b)).ρ
      (transposedBlockModule a b).ρ)
    (hf : Function.Injective (Coinvariants.map _ _
      (f.rTensor (tensorPermutationRep (Fin a × Fin b) V)))) :
    IsGLEquivariantEmbedding a b V (blockModulePlethysmMap a b f V) :=
  isGLEquivariantEmbedding_of_commutes _
    ((transposedPlethysmEvaluationEquiv a b V).injective.comp
      (hf.comp (plethysmInducedEvaluationEquiv a b V).symm.injective))
    (blockModulePlethysmMap_commutes a b f V)

/-- Fixed-dimension comparison, including the case where the number of
rows tested is strictly smaller than the outer degree. -/
theorem glEmbedding_of_fixed_dimension_order (a b r : ℕ)
    (hle : ∀ l : DominantContent r (a * b), schurMultiplicity a b l.val ≤
      schurMultiplicity b a l.val) :
    ∃ L : SymPow a (SymPow b (Fin r → ℂ)) →ₗ[ℂ] SymPow b (SymPow a (Fin r → ℂ)),
      IsGLEquivariantEmbedding a b (Fin r → ℂ) L := by
  obtain ⟨f,hf⟩ := embedding_after_evaluation (r := r) (I := Fin a × Fin b)
    (inducedTrivial (gridBlockGroup a b)).ρ (transposedBlockModule a b).ρ
    (fun l => by
      have ht := fixed_character_order a b r hle l
      rw [pairing_inst _ (inferInstance : Fintype (Equiv.Perm (Fin a × Fin b)))
        (inducedTrivial (gridBlockGroup a b)).ρ.character,
        pairing_inst _ (inferInstance : Fintype (Equiv.Perm (Fin a × Fin b)))
        (transposedBlockModule a b).ρ.character]
      exact ht)
  exact ⟨_,glEmbedding_of_evaluation_injection a b (Fin r → ℂ) f hf⟩

end
end OAI.Problem346.FiniteCharacter
