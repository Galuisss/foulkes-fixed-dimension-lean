import Foulkes.Highest.Triangular

namespace OAI.Problem346.FiniteCharacter.Highest
open Representation
open scoped Classical
noncomputable section
variable {r : ℕ} {I : Type}

def space (I : Type) (l : Fin r → ℕ) : Subrepresentation (Y I l) where
  toSubmodule := {
    carrier := {v | ∀ m : Fin r → ℕ, ∑ i, m i = ∑ i, l i → level m < level l →
      ∀ f : IntertwiningMap (Y I l) (Y I m), f v = 0}
    add_mem' := fun hx hy m hm hl f => by rw [map_add,hx m hm hl f,hy m hm hl f,add_zero]
    zero_mem' := fun _ _ _ _ => map_zero _
    smul_mem' := fun c _ hx m hm hl f => by rw [map_smul,hx m hm hl f,smul_zero] }
  apply_mem_toSubmodule g := fun v hv m hm hlt f => by
    rw [IntertwiningMap.isIntertwining,hv m hm hlt f,map_zero]

abbrev S (I : Type) (l : Fin r → ℕ) : Representation ℂ (Equiv.Perm I) ↥(space I l).toSubmodule := (space I l).toRepresentation

def incl (I : Type) (l : Fin r → ℕ) : IntertwiningMap (S I l) (Y I l) where
  toLinearMap := (space I l).toSubmodule.subtype
  isIntertwining' _ := rfl

variable [Fintype I]

theorem embeds_in_space (l : Fin r → ℕ) (hl : Antitone l) (hs : ∑ i, l i = Fintype.card I)
    (T : ComplexIrrep (Equiv.Perm I)) (hχ : jacobiTrudiYoungCharacter I l = T.rep.character) :
    ∃ f : IntertwiningMap T.rep (S I l), Function.Injective f := by
  have h := triangular I l hl hs
  rw [hχ] at h
  have hdim := congrArg Complex.re h.1
  rw [characterPairing_re_eq_finrank,Complex.one_re] at hdim
  have hp : 0 < Module.finrank ℂ (IntertwiningMap T.rep (Y I l)) := by
    exact Nat.pos_of_ne_zero (by intro hz; rw [hz,Nat.cast_zero] at hdim; exact zero_ne_one hdim)
  obtain ⟨f,hf⟩ := (Module.finrank_pos_iff_exists_ne_zero (R:=ℂ) (M:=IntertwiningMap T.rep (Y I l))).mp hp
  have hi := (IsIrreducible.injective_or_eq_zero f).resolve_right hf
  have hmem (v : T.Carrier) : f v ∈ (space I l).toSubmodule := by
    intro m hm hlt g
    have hd := congrArg Complex.re (h.2 m (hm.trans hs) hlt)
    rw [characterPairing_re_eq_finrank,Complex.zero_re] at hd
    by_contra hne
    have hp : 0 < Module.finrank ℂ (IntertwiningMap T.rep (Y I m)) :=
      (Module.finrank_pos_iff_exists_ne_zero (R:=ℂ) (M:=IntertwiningMap T.rep (Y I m))).mpr ⟨g.comp f, fun he =>
        hne (congrArg (fun u : IntertwiningMap _ _ => u v) he)⟩
    exact hp.ne' (by exact_mod_cast hd)
  let f' : IntertwiningMap T.rep (S I l) := {
    toLinearMap := f.toLinearMap.codRestrict _ hmem
    isIntertwining' := fun g => by
      ext v : 1
      exact Subtype.ext (IntertwiningMap.isIntertwining _ _ f g v) }
  exact ⟨f',fun _ _ e => hi (congrArg Subtype.val e)⟩

private theorem irrep_map {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (U : ComplexIrrep G) (ρ : Representation ℂ G V)
    (h : Module.finrank ℂ (IntertwiningMap U.rep ρ) ≠ 0) :
    ∃ f : IntertwiningMap U.rep ρ, Function.Injective f := by
  obtain ⟨f,hf⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (Nat.pos_of_ne_zero h)
  exact ⟨f,(IsIrreducible.injective_or_eq_zero f).resolve_right hf⟩

theorem same_character {G V W : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρ : Representation ℂ G V) (σ : Representation ℂ G W)
    (f : IntertwiningMap ρ σ) (hf : Function.Injective f)
    (g : IntertwiningMap σ ρ) (hg : Function.Injective g) : ρ.character = σ.character := by
  have he := le_antisymm (LinearMap.finrank_le_finrank_of_injective (f:=f.toLinearMap) hf)
    (LinearMap.finrank_le_finrank_of_injective (f:=g.toLinearMap) hg)
  let e : Representation.Equiv ρ σ :=
    Representation.Equiv.mk (LinearEquiv.ofBijective f.toLinearMap
      ⟨hf,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=f.toLinearMap) he).mp hf⟩)
      f.isIntertwining'
  exact Representation.char_iso e

private theorem embeds_from_subspace {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (l : Fin r → ℕ) (ρ : Representation ℂ (Equiv.Perm I) V)
    (i : IntertwiningMap ρ (Y I l)) (hi' : Function.Injective i)
    (hmem : ∀ v, i v ∈ (space I l).toSubmodule)
    (T : ComplexIrrep (Equiv.Perm I)) (hχ : jacobiTrudiYoungCharacter I l = T.rep.character) :
    ∃ f : IntertwiningMap ρ T.rep, Function.Injective f := by
  apply (embedding_iff_characterPairing_le ρ T.rep).mpr
  intro U
  by_cases hdim : Module.finrank ℂ (IntertwiningMap U.rep ρ) = 0
  · rw [characterPairing_re_eq_finrank,hdim,Nat.cast_zero,characterPairing_re_eq_finrank]
    positivity
  obtain ⟨f,hi⟩ := irrep_map U ρ hdim
  obtain ⟨p,hp⟩ := intertwining_exists_retraction (i.comp f)
    (hi'.comp hi)
  have he : characterPairing U.rep.character T.rep.character =
      characterPairing U.rep.character (Y I l).character := by
    rw [← hχ]
    apply pairing_eq_of_lower_zero
    intro m hm hlt
    have hz (g : IntertwiningMap U.rep (Y I m)) : g = 0 := by
      apply IntertwiningMap.ext
      apply LinearMap.ext
      intro v
      have h := hmem (f v) m hm hlt (g.comp p)
      have ee : p (i (f v)) = v :=
        congrArg (fun u : IntertwiningMap U.rep U.rep => u v) hp
      change g (p (i (f v))) = 0 at h
      rw [ee] at h
      exact h
    let : Subsingleton (IntertwiningMap U.rep (Y I m)) :=
      ⟨fun x y => (hz x).trans (hz y).symm⟩
    let : Invertible (Nat.card (Equiv.Perm I) : ℂ) :=
      invertibleOfNonzero (by exact_mod_cast Nat.card_pos.ne')
    rw [characterPairing,Representation.card_inv_mul_sum_char_mul_char_eq_finrank]
    rw [Module.finrank_zero_of_subsingleton,Nat.cast_zero]
  rw [he]
  exact (embedding_iff_characterPairing_le ρ (Y I l)).mp ⟨i,hi'⟩ U

theorem embeds_from_space (l : Fin r → ℕ)
    (T : ComplexIrrep (Equiv.Perm I)) (hχ : jacobiTrudiYoungCharacter I l = T.rep.character) :
    ∃ f : IntertwiningMap (S I l) T.rep, Function.Injective f :=
  embeds_from_subspace (V:=↥(space I l).toSubmodule) l (S I l) (incl I l)
    Subtype.val_injective (fun v => v.property) T hχ

/-- Highest vectors in the rectangular block invariants count Schur multiplicities. -/
abbrev vectors (n d : ℕ) (l : Fin r → ℕ) :
    @Submodule ℂ ↥(space (Fin n × Fin d) l).toSubmodule _ AddCommGroup.toAddCommMonoid _ :=
  Representation.invariants (k:=ℂ) (G:=↥(gridBlockGroup n d)) (V:=↥(space (Fin n × Fin d) l).toSubmodule) ((S (Fin n × Fin d) l).comp (gridBlockGroup n d).subtype)

instance vectors_addCommGroup (n d : ℕ) (l : Fin r → ℕ) : AddCommGroup ↥(vectors n d l) :=
  @Submodule.addCommGroup ℂ ↥(space (Fin n × Fin d) l).toSubmodule _ _ _ (vectors n d l)

theorem schur_finrank (n d : ℕ) (l : Fin r → ℕ) (hl : Antitone l) (hs : ∑ i, l i = n*d) :
    schurMultiplicity n d l = Module.finrank ℂ (vectors n d l) := by
  let I := Fin n × Fin d
  have hsize : ∑ i, l i = Fintype.card I := by simpa [I] using hs
  obtain ⟨T,hT⟩ := jacobiTrudiYoungCharacter_is_irreducible I r l hl hsize
  obtain ⟨f,hf⟩ := embeds_in_space l hl hsize T hT
  obtain ⟨g,hg⟩ := embeds_from_space l T hT
  have he := same_character (W:=↥(space I l).toSubmodule) T.rep (S I l) f hf g hg
  have h := congrArg Complex.re (alternantCoefficient_eq_actual_characterPairing n d r l)
  rw [hT,he,characterPairing_re_eq_finrank,
    (inducedTrivialHomInvariantsEquiv (T:=↥(space I l).toSubmodule) (gridBlockGroup n d) (S I l)).finrank_eq,
    Complex.intCast_re] at h
  unfold schurMultiplicity vectors
  exact_mod_cast h

end
end OAI.Problem346.FiniteCharacter.Highest
