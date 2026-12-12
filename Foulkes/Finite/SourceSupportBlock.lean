import Foulkes.Finite.SourceSupport
import Foulkes.Finite.CharacterTranspose
import Foulkes.Finite.YoungCharacters

namespace OAI.Problem346.FiniteCharacter

open Representation
open scoped Classical BigOperators
noncomputable section

private def baseWord (a b : ℕ) : ContentColourings (Fin a × Fin b) (Fin a) (fun _ => b) :=
  ⟨Prod.fst, fun i => by
    let e : {p : Fin a × Fin b // p.1 = i} ≃ Fin b :=
      ⟨fun p => p.val.2, fun j => ⟨(i,j),rfl⟩, fun p => by
          apply Subtype.ext; exact Prod.ext p.property.symm rfl, fun _ => rfl⟩
    exact (Nat.card_congr e).trans (by simp)⟩

private theorem base_stabilizer {a b : ℕ} {σ : Equiv.Perm (Fin a × Fin b)}
    (hσ : σ • baseWord a b = baseWord a b) : σ ∈ gridBlockGroup a b := by
  have hi (p : Fin a × Fin b) : (σ.symm p).1 = p.1 := congrArg (fun c => c.val p) hσ
  have h (p : Fin a × Fin b) : (σ p).1 = p.1 := by simpa using (hi (σ p)).symm
  let τ (i : Fin a) : Equiv.Perm (Fin b) := {
    toFun := fun j => (σ (i,j)).2
    invFun := fun j => (σ.symm (i,j)).2
    left_inv := fun j => by
      have hh : (i,(σ (i,j)).2) = σ (i,j) := Prod.ext (h (i,j)).symm rfl
      change (σ.symm (i,(σ (i,j)).2)).2 = j
      rw [hh, Equiv.symm_apply_apply]
    right_inv := fun j => by
      have hh : (i,(σ.symm (i,j)).2) = σ.symm (i,j) := Prod.ext (hi (i,j)).symm rfl
      change (σ (i,(σ.symm (i,j)).2)).2 = j
      rw [hh, Equiv.apply_symm_apply] }
  have he : σ = gridInnerPerm τ := by
    ext p : 1
    exact Prod.ext (h p) rfl
  rw [he]
  exact gridInnerPerm_mem τ

private def orbitVector {G X U : Type} [Group G] [MulAction G X]
    [AddCommGroup U] [Module ℂ U] (ρ : Representation ℂ G U) (x : X) (u : U) (y : X) : U :=
  if h : ∃ g : G, g • x = y then ρ h.choose u else 0

private theorem orbitVector_on {G X U : Type} [Group G] [MulAction G X]
    [AddCommGroup U] [Module ℂ U] (ρ : Representation ℂ G U) (x : X) (u : U)
    (hfix : ∀ h : G, h • x = x → ρ h u = u) (g : G) : orbitVector ρ x u (g • x) = ρ g u := by
  have hx : ∃ h : G, h • x = g • x := ⟨g,rfl⟩
  rw [orbitVector, dite_eq_left hx]
  have h := hfix (g⁻¹ * hx.choose) (by rw [mul_smul, hx.choose_spec, inv_smul_smul])
  have hh := congrArg (ρ g) h
  simpa [map_mul, Module.End.mul_apply] using hh

theorem perm_hom_ne_zero {G X U : Type} [Group G] [MulAction G X]
    [AddCommGroup U] [Module ℂ U] (ρ : Representation ℂ G U) (x : X) (v : U) (hv : v ≠ 0)
    (hfix : ∀ h : G, h • x = x → ρ h v = v) :
    ∃ L : IntertwiningMap (permutationRep G X) ρ, L ≠ 0 := by
  let F := orbitVector ρ x v
  have heq (g : G) (y : X) : F (g • y) = ρ g (F y) := by
    by_cases hy : ∃ h : G, h • x = y
    · obtain ⟨h,rfl⟩ := hy
      change orbitVector ρ x v (g • h • x) = ρ g (orbitVector ρ x v (h • x))
      rw [← mul_smul, orbitVector_on ρ x v hfix, orbitVector_on ρ x v hfix, map_mul, Module.End.mul_apply]
    · have hy' : ¬∃ k : G, k • x = g • y := by
        rintro ⟨k,hk⟩
        exact hy ⟨g⁻¹*k, by rw [mul_smul,hk,inv_smul_smul]⟩
      simp only [F, orbitVector, dite_eq_right hy, dite_eq_right hy', map_zero]
  let L : IntertwiningMap (permutationRep G X) ρ := {
    __ := Finsupp.linearCombination ℂ F
    isIntertwining' := fun g => by
      apply Finsupp.lhom_ext'
      intro y
      apply LinearMap.ext
      intro c
      simp [LinearMap.comp_apply, heq] }
  refine ⟨L,fun h => hv ?_⟩
  have hL := LinearMap.congr_fun (congrArg IntertwiningMap.toLinearMap h) (Finsupp.single x 1)
  have hF : F x = v := by simpa [F] using orbitVector_on ρ x v hfix 1
  simpa [L, hF] using hL

/-- Relabelling the rows gives an ordered Young permutation module which detects
every simple constituent of the row-block permutation representation. -/
theorem rectangular_young_detects (a b : ℕ) (Z : ComplexIrrep (Equiv.Perm (Fin a × Fin b)))
    (hsrc : 0 < (characterPairing Z.rep.character (inducedTrivial (gridBlockGroup a b)).ρ.character).re) :
    characterPairing Z.rep.character (youngPermutationRep (Fin a × Fin b) (Fin a) (fun _ => b)).character ≠ 0 := by
  rw [characterPairing_comm, characterPairing_re_eq_finrank] at hsrc
  have he := inducedTrivialHomInvariantsEquiv (gridBlockGroup a b) Z.rep
  have hdim : 0 < Module.finrank ℂ (IntertwiningMap (inducedTrivial (gridBlockGroup a b)).ρ Z.rep) := by
    exact_mod_cast hsrc
  have hpos := he.finrank_eq ▸ hdim
  obtain ⟨v,hv⟩ := (Module.finrank_pos_iff_exists_ne_zero.mp hpos)
  obtain ⟨L,hL⟩ := perm_hom_ne_zero Z.rep (baseWord a b) v.val (fun h => hv (Subtype.ext h))
    (fun σ h => v.property ⟨σ,base_stabilizer h⟩)
  intro hz
  have hr := congrArg Complex.re hz
  rw [characterPairing_comm, characterPairing_re_eq_finrank] at hr
  have hl : 0 < Module.finrank ℂ (IntertwiningMap
      (youngPermutationRep (Fin a × Fin b) (Fin a) (fun _ => b)) Z.rep) :=
    (Module.finrank_pos_iff_exists_ne_zero (R := ℂ)).mpr ⟨L,hL⟩
  exact (Nat.ne_of_gt hl) (by exact_mod_cast hr)


private theorem pairing_fintype_eq {G : Type} [Group G] (F F' : Fintype G)
    (χ ψ : G → ℂ) : @characterPairing G _ F χ ψ = @characterPairing G _ F' χ ψ := by
  cases Subsingleton.elim F F'
  rfl

/-- Orthogonality specialized to the finite dominant index family. -/
theorem dominant_jacobiTrudi_orthogonality (a b : ℕ)
    (l m : DominantContent a (a * b)) :
    characterPairing (jacobiTrudiYoungCharacter (Fin a × Fin b) l.val)
      (jacobiTrudiYoungCharacter (Fin a × Fin b) m.val) = if l = m then 1 else 0 := by
  have h := jacobiTrudiYoungCharacter_orthogonality (Fin a × Fin b) a l.val m.val
    l.property.1 m.property.1
    (by simpa only [Fintype.card_prod, Fintype.card_fin] using l.property.2)
    (by simpa only [Fintype.card_prod, Fintype.card_fin] using m.property.2)
  have hc := (pairing_fintype_eq (inferInstance : Fintype (Equiv.Perm (Fin a × Fin b))) _
    (jacobiTrudiYoungCharacter (Fin a × Fin b) l.val)
    (jacobiTrudiYoungCharacter (Fin a × Fin b) m.val)).trans h
  calc
    _ = if l.val = m.val then 1 else 0 := hc
    _ = if l = m then 1 else 0 := by
      by_cases he : l = m
      · have hv := congrArg Subtype.val he
        rw [ite_eq_left he, ite_eq_left hv]
      · have hv : l.val ≠ m.val := fun hval => he (Subtype.ext hval)
        rw [ite_eq_right he, ite_eq_right hv]

/-- Orthogonality and the Young-span equality make the bounded-row tests detect
every actual constituent of the row-block module. -/
theorem dominant_jacobiTrudi_detects_rowblock (a b : ℕ)
    (Z : ComplexIrrep (Equiv.Perm (Fin a × Fin b)))
    (hsrc : 0 < Module.finrank ℂ (IntertwiningMap Z.rep
      (inducedTrivial (gridBlockGroup a b)).ρ)) :
    ∃ lam : DominantContent a (a * b),
      characterPairing Z.rep.character (jacobiTrudiYoungCharacter (Fin a × Fin b) lam.val) ≠ 0 := by
  have hortho := dominant_jacobiTrudi_orthogonality a b
  let rect : DominantContent a (a * b) :=
    ⟨fun _ => b, fun _ _ _ => Nat.le_refl b, by simp⟩
  let Y := (youngPermutationRep (Fin a × Fin b) (Fin a) (fun _ => b)).character
  have hmem : Y ∈ Submodule.span ℂ (Set.range
      (fun l : DominantContent a (a * b) => jacobiTrudiYoungCharacter (Fin a × Fin b) l.val)) := by
    rw [jt_span_eq_young a (a * b) (fun l m =>
      (pairing_fintype_eq _ _
        (jacobiTrudiYoungCharacter (Fin a × Fin b) l.val)
        (jacobiTrudiYoungCharacter (Fin a × Fin b) m.val)).trans (hortho l m))]
    exact Submodule.subset_span (Set.mem_range_self (f := fun l : DominantContent a (a * b) =>
      (youngPermutationRep (Fin a × Fin b) (Fin a) l.val).character) rect)
  have hY : characterPairing Z.rep.character Y ≠ 0 :=
    rectangular_young_detects a b Z (by rw [characterPairing_re_eq_finrank]; exact_mod_cast hsrc)
  by_contra! hnone
  have hzero : Submodule.span ℂ (Set.range
      (fun l : DominantContent a (a * b) => jacobiTrudiYoungCharacter (Fin a × Fin b) l.val)) ≤
      LinearMap.ker (pairingFunctional Z.rep.character) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨l, rfl⟩
    exact hnone l
  exact hY (hzero hmem)

universe u

/-- Coefficientwise dominant alternating comparison yields the original
GL-equivariant embedding in every finite-dimensional complex vector space. -/
theorem glEmbedding_of_dominant_alternant_order (a b : ℕ)
    (hnonneg : ∀ lam : DominantContent a (a * b),
      0 ≤ Foulkes.Finite.alternantCoefficient a b a
        (fun i => lam.val i + Foulkes.Finite.weightStaircase a i))
    (hle : ∀ lam : DominantContent a (a * b),
      Foulkes.Finite.alternantCoefficient a b a
        (fun i => lam.val i + Foulkes.Finite.weightStaircase a i) ≤
      Foulkes.Finite.alternantCoefficient a a b
        (fun i => lam.val i + Foulkes.Finite.weightStaircase a i))
    (V : Type u) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] :
    ∃ L : SymPow a (SymPow b V) →ₗ[ℂ] SymPow b (SymPow a V),
      IsGLEquivariantEmbedding a b V L := by
  apply glEmbedding_of_alternant_comparison a b a (fun lam : DominantContent a (a * b) => lam.val)
    (fun lam => by
      have h := dominant_jacobiTrudi_orthogonality a b lam lam
      rw [ite_eq_left rfl] at h
      exact h)
    (dominant_jacobiTrudi_detects_rowblock a b) hnonneg hle V

end
end OAI.Problem346.FiniteCharacter
