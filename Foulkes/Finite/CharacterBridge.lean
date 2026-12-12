import Foulkes.Upstream.Actions
import Mathlib.RepresentationTheory.FinGroupCharZero

namespace OAI.Problem346.FiniteCharacter

noncomputable section
open scoped BigOperators
open Representation

universe u v

variable {G : Type u} [Group G]

/-- The pointwise action on a finite family of representations. -/
def piRep {I : Type v} {W : I → Type*}
    [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    (ρ : ∀ i, Representation ℂ G (W i)) : Representation ℂ G (∀ i, W i) where
  toFun g := LinearMap.piMap (fun i => ρ i g)
  map_one' := by ext x i; simp
  map_mul' g h := by ext x i; simp [LinearMap.piMap]

@[simp] theorem piRep_apply {I : Type v} {W : I → Type*}
    [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    (ρ : ∀ i, Representation ℂ G (W i)) (g : G) (x : ∀ i, W i) (i : I) :
    piRep ρ g x i = ρ i g (x i) := rfl


/-- Character additivity for the actual pointwise product representation. -/
theorem piRep_character {I : Type v} [Fintype I] {W : I → Type*}
    [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    [∀ i, FiniteDimensional ℂ (W i)]
    (ρ : ∀ i, Representation ℂ G (W i)) (g : G) :
    (piRep ρ).character g = ∑ i, (ρ i).character g := by
  classical
  let b := fun i => Module.Free.chooseBasis ℂ (W i)
  rw [Representation.character, LinearMap.trace_eq_matrix_trace ℂ (Pi.basis b)]
  simp only [Matrix.trace, Matrix.diag, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  rw [Representation.character, LinearMap.trace_eq_matrix_trace ℂ (b i)]
  apply Finset.sum_congr rfl
  intro j _
  simp [LinearMap.toMatrix_apply, Pi.basis_repr, Pi.basis_apply, piRep_apply]


/-- A finite multiplicity space with its actual diagonal group action. -/
abbrev MultiplicitySpace {I : Type v} (W : I → Type*) (m : I → ℕ) :=
  ∀ i, Fin (m i) → W i

def multiplicityRep {I : Type v} {W : I → Type*}
    [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    (ρ : ∀ i, Representation ℂ G (W i)) (m : I → ℕ) :
    Representation ℂ G (MultiplicitySpace W m) :=
  piRep (fun i => piRep (fun _ : Fin (m i) => ρ i))

@[simp] theorem multiplicityRep_apply {I : Type v} {W : I → Type*}
    [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    (ρ : ∀ i, Representation ℂ G (W i)) (m : I → ℕ) (g : G)
    (x : MultiplicitySpace W m) (i : I) (j : Fin (m i)) :
    multiplicityRep ρ m g x i j = ρ i g (x i j) := rfl

/-- The multiplicity coefficients occur in the genuine trace character. -/
theorem multiplicityRep_character {I : Type v} [Fintype I] {W : I → Type*}
    [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    [∀ i, FiniteDimensional ℂ (W i)]
    (ρ : ∀ i, Representation ℂ G (W i)) (m : I → ℕ) (g : G) :
    (multiplicityRep ρ m).character g = ∑ i, (m i : ℂ) * (ρ i).character g := by
  simp [multiplicityRep, piRep_character, nsmul_eq_mul]

/-- Coordinate inclusion, with new multiplicity coordinates set to zero. -/
def multiplicityInclusion {I : Type v} {W : I → Type*}
    [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    (ρ : ∀ i, Representation ℂ G (W i)) {m n : I → ℕ} (_hle : ∀ i, m i ≤ n i) :
    IntertwiningMap (multiplicityRep ρ m) (multiplicityRep ρ n) where
  toFun x i j := if h : j.val < m i then x i ⟨j.val, h⟩ else 0
  map_add' x y := by ext i j; by_cases h : j.val < m i <;> simp [h]
  map_smul' c x := by ext i j; by_cases h : j.val < m i <;> simp [h]
  isIntertwining' g := by
    ext x i j
    change (if h : j.val < m i then ρ i g (x i ⟨j.val, h⟩) else 0) =
      ρ i g (if h : j.val < m i then x i ⟨j.val, h⟩ else 0)
    split <;> simp

theorem multiplicityInclusion_injective {I : Type v} {W : I → Type*}
    [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    (ρ : ∀ i, Representation ℂ G (W i)) {m n : I → ℕ} (hle : ∀ i, m i ≤ n i) :
    Function.Injective (multiplicityInclusion ρ hle) := by
  intro x y h
  funext i j
  have hij := congrFun (congrFun h i) (Fin.castLE (hle i) j)
  simpa [multiplicityInclusion, j.isLt] using hij

/-- Transporting the coordinate inclusion through actual decompositions yields an embedding. -/
theorem embedding_of_multiplicity_le {I : Type v} {W : I → Type*}
    [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    (ρ : ∀ i, Representation ℂ G (W i)) {m n : I → ℕ}
    {A B : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    {σ : Representation ℂ G A} {τ : Representation ℂ G B}
    (eσ : Representation.Equiv σ (multiplicityRep ρ m))
    (eτ : Representation.Equiv τ (multiplicityRep ρ n))
    (hle : ∀ i, m i ≤ n i) :
    ∃ f : IntertwiningMap σ τ, Function.Injective f := by
  refine ⟨eτ.symm.toIntertwiningMap.comp
    ((multiplicityInclusion ρ hle).comp eσ.toIntertwiningMap), ?_⟩
  exact eτ.symm.injective.comp ((multiplicityInclusion_injective ρ hle).comp eσ.injective)


/-- The finite group character pairing, with the source argument first. -/
def characterPairing [Fintype G] (χ ψ : G → ℂ) : ℂ :=
  (Nat.card G : ℂ)⁻¹ * ∑ g : G, ψ g * χ g⁻¹

theorem characterPairing_sum [Fintype G] {I : Type v} [Fintype I]
    (χ : G → ℂ) (ψ : I → G → ℂ) (c : I → ℂ) :
    characterPairing χ (fun g => ∑ i, c i * ψ i g) =
      ∑ i, c i * characterPairing χ (ψ i) := by
  unfold characterPairing
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum]
  ring

/-- Orthogonality recovers each multiplicity from the actual character. -/
theorem characterPairing_multiplicity [Fintype G] {I : Type v} [Fintype I]
    {W : I → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    [∀ i, FiniteDimensional ℂ (W i)]
    (ρ : ∀ i, Representation ℂ G (W i)) [∀ i, IsIrreducible (ρ i)]
    (hsep : ∀ i j, Nonempty (Representation.Equiv (ρ i) (ρ j)) → i = j)
    (m : I → ℕ) (i : I) :
    characterPairing (ρ i).character (multiplicityRep ρ m).character = (m i : ℂ) := by
  classical
  let : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (by exact_mod_cast Nat.ne_of_gt (Nat.card_pos (α := G)))
  have hchar : (multiplicityRep ρ m).character =
      fun g => ∑ j, (m j : ℂ) * (ρ j).character g := by
    funext g
    exact multiplicityRep_character ρ m g
  rw [hchar, characterPairing_sum]
  have horth (j : I) : characterPairing (ρ i).character (ρ j).character =
      if i = j then 1 else 0 := by
    rw [characterPairing, Representation.char_orthonormal]
    congr 1
    exact propext ⟨hsep i j, fun h => h ▸ ⟨Representation.Equiv.refl (ρ i)⟩⟩
  simp_rw [horth]
  simp

/-- The same coefficients equal the dimensions of spaces of intertwining maps. -/
theorem finrank_intertwining_multiplicity [Fintype G] {I : Type v} [Fintype I]
    {W : I → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    [∀ i, FiniteDimensional ℂ (W i)]
    (ρ : ∀ i, Representation ℂ G (W i)) [∀ i, IsIrreducible (ρ i)]
    (hsep : ∀ i j, Nonempty (Representation.Equiv (ρ i) (ρ j)) → i = j)
    (m : I → ℕ) (i : I) :
    Module.finrank ℂ (IntertwiningMap (ρ i) (multiplicityRep ρ m)) = m i := by
  let : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (by exact_mod_cast Nat.ne_of_gt (Nat.card_pos (α := G)))
  apply Nat.cast_injective (R := ℂ)
  rw [← Representation.card_inv_mul_sum_char_mul_char_eq_finrank]
  exact characterPairing_multiplicity ρ hsep m i


/-- Postcomposition on intertwining spaces is an actual linear map. -/
def intertwiningPostcomp {A B C : Type*}
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [AddCommGroup C] [Module ℂ C]
    {σ : Representation ℂ G A} {τ : Representation ℂ G B}
    (π : Representation ℂ G C) (f : IntertwiningMap σ τ) :
    IntertwiningMap π σ →ₗ[ℂ] IntertwiningMap π τ where
  toFun u := f.comp u
  map_add' u v := by ext x; simp
  map_smul' c u := by ext x; simp

theorem intertwiningPostcomp_injective {A B C : Type*}
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [AddCommGroup C] [Module ℂ C]
    {σ : Representation ℂ G A} {τ : Representation ℂ G B}
    (π : Representation ℂ G C) (f : IntertwiningMap σ τ) (hf : Function.Injective f) :
    Function.Injective (intertwiningPostcomp π f) := by
  intro u v huv
  apply IntertwiningMap.ext
  ext x
  exact hf (congrArg (fun h : IntertwiningMap π τ => h x) huv)

theorem finrank_intertwining_le_of_embedding {A B C : Type*}
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [AddCommGroup C] [Module ℂ C]
    [FiniteDimensional ℂ A] [FiniteDimensional ℂ B] [FiniteDimensional ℂ C]
    {σ : Representation ℂ G A} {τ : Representation ℂ G B}
    (π : Representation ℂ G C) (f : IntertwiningMap σ τ) (hf : Function.Injective f) :
    Module.finrank ℂ (IntertwiningMap π σ) ≤ Module.finrank ℂ (IntertwiningMap π τ) :=
  LinearMap.finrank_le_finrank_of_injective (intertwiningPostcomp_injective π f hf)

/-- A decomposition identifies intrinsic multiplicities with its coordinate counts. -/
theorem finrank_intertwining_of_decomposition [Fintype G] {I : Type v} [Fintype I]
    {W : I → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    [∀ i, FiniteDimensional ℂ (W i)]
    (ρ : ∀ i, Representation ℂ G (W i)) [∀ i, IsIrreducible (ρ i)]
    (hsep : ∀ i j, Nonempty (Representation.Equiv (ρ i) (ρ j)) → i = j)
    {A : Type*} [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    {σ : Representation ℂ G A} {m : I → ℕ}
    (eσ : Representation.Equiv σ (multiplicityRep ρ m)) (i : I) :
    Module.finrank ℂ (IntertwiningMap (ρ i) σ) = m i := by
  let : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (by exact_mod_cast Nat.ne_of_gt (Nat.card_pos (α := G)))
  apply Nat.cast_injective (R := ℂ)
  rw [← Representation.card_inv_mul_sum_char_mul_char_eq_finrank]
  change characterPairing (ρ i).character σ.character = _
  rw [Representation.char_iso eσ]
  exact characterPairing_multiplicity ρ hsep m i

/-- Finite-group embedding is equivalent to coefficientwise multiplicity comparison
once the representations have been decomposed into distinct irreducibles. -/
theorem embedding_iff_multiplicity_le [Fintype G] {I : Type v} [Fintype I]
    {W : I → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    [∀ i, FiniteDimensional ℂ (W i)]
    (ρ : ∀ i, Representation ℂ G (W i)) [∀ i, IsIrreducible (ρ i)]
    (hsep : ∀ i j, Nonempty (Representation.Equiv (ρ i) (ρ j)) → i = j)
    {A B : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [FiniteDimensional ℂ A] [FiniteDimensional ℂ B]
    {σ : Representation ℂ G A} {τ : Representation ℂ G B} {m n : I → ℕ}
    (eσ : Representation.Equiv σ (multiplicityRep ρ m))
    (eτ : Representation.Equiv τ (multiplicityRep ρ n)) :
    (∃ f : IntertwiningMap σ τ, Function.Injective f) ↔ ∀ i, m i ≤ n i := by
  constructor
  · rintro ⟨f, hf⟩ i
    rw [← finrank_intertwining_of_decomposition ρ hsep eσ i,
      ← finrank_intertwining_of_decomposition ρ hsep eτ i]
    exact finrank_intertwining_le_of_embedding (ρ i) f hf
  · exact embedding_of_multiplicity_le ρ eσ eτ

end
end OAI.Problem346.FiniteCharacter
