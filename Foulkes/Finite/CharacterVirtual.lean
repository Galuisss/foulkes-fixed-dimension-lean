import Foulkes.Finite.CharacterSemisimple

namespace OAI.Problem346.FiniteCharacter

noncomputable section
open scoped BigOperators Classical
open Representation

variable {G : Type} [Group G] [Fintype G]
variable {I : Type} [Fintype I] {W : I → Type}
  [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
  [∀ i, FiniteDimensional ℂ (W i)]
  (ρ : ∀ i, Representation ℂ G (W i)) [∀ i, IsIrreducible (ρ i)]
  (hsep : ∀ i j, Nonempty (Representation.Equiv (ρ i) (ρ j)) → i = j)

theorem characterPairing_comm (χ ψ : G → ℂ) :
    characterPairing χ ψ = characterPairing ψ χ := by
  unfold characterPairing
  congr 1
  exact Fintype.sum_bijective (fun g : G => g⁻¹) inv_involutive.bijective _ _
    (fun g => by simp [mul_comm])

/-- An integral virtual character written in a finite irreducible basis. -/
def virtualIrreducibleCharacter (z : I → ℤ) : G → ℂ :=
  fun g => ∑ i, (z i : ℂ) * (ρ i).character g

include hsep in
omit [Fintype I] in
theorem characterPairing_irreducible (i j : I) :
    characterPairing (ρ i).character (ρ j).character = if i = j then 1 else 0 := by
  let : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (by exact_mod_cast Nat.ne_of_gt (Nat.card_pos (α := G)))
  rw [characterPairing, Representation.char_orthonormal]
  congr 1
  exact propext ⟨hsep i j, fun h => h ▸ ⟨Representation.Equiv.refl (ρ i)⟩⟩

include hsep in
/-- The virtual character norm is the sum of squares of its integral coefficients. -/
theorem virtualIrreducibleCharacter_norm (z : I → ℤ) :
    characterPairing (virtualIrreducibleCharacter ρ z) (virtualIrreducibleCharacter ρ z) =
      ((∑ i, (z i) ^ 2 : ℤ) : ℂ) := by
  have hpair (i : I) :
      characterPairing (virtualIrreducibleCharacter ρ z) (ρ i).character = (z i : ℂ) := by
    rw [characterPairing_comm]
    unfold virtualIrreducibleCharacter
    rw [characterPairing_sum]
    simp_rw [characterPairing_irreducible ρ hsep]
    simp
  unfold virtualIrreducibleCharacter
  rw [characterPairing_sum]
  change (∑ i, (z i : ℂ) * characterPairing (virtualIrreducibleCharacter ρ z) (ρ i).character) = _
  simp_rw [hpair]
  simp [Int.cast_sum, pow_two]

private theorem integer_sum_sq_one {z : I → ℤ} (hz : ∑ i, (z i) ^ 2 = 1) :
    ∃ i, (z i = 1 ∨ z i = -1) ∧ ∀ j, j ≠ i → z j = 0 := by
  have hne : ∃ i, z i ≠ 0 := by
    by_contra! h
    simp [h] at hz
  obtain ⟨i, hi⟩ := hne
  have hle : (z i) ^ 2 ≤ 1 := by
    rw [← hz]
    exact Finset.single_le_sum (fun j _ => sq_nonneg (z j)) (Finset.mem_univ i)
  have hpm : z i = 1 ∨ z i = -1 := by
    have hb : -1 ≤ z i ∧ z i ≤ 1 := by constructor <;> nlinarith
    omega
  have hsq : (z i) ^ 2 = 1 := by rcases hpm with h | h <;> simp [h]
  refine ⟨i, hpm, fun j hj => ?_⟩
  have hrest : ∑ k ∈ Finset.univ.erase i, (z k) ^ 2 = 0 := by
    have hsum := Finset.sum_erase_add Finset.univ (fun k => (z k) ^ 2) (Finset.mem_univ i)
    rw [hz, hsq] at hsum
    omega
  have hjmem : j ∈ Finset.univ.erase i := by simp [hj]
  have hjzero : (z j) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg (z k))).mp hrest j hjmem
  nlinarith [sq_nonneg (z j)]

include hsep in
/-- Norm one leaves a single irreducible character, up to its sign. -/
theorem virtualIrreducibleCharacter_norm_one {z : I → ℤ}
    (hnorm : characterPairing (virtualIrreducibleCharacter ρ z)
      (virtualIrreducibleCharacter ρ z) = 1) :
    ∃ i, virtualIrreducibleCharacter ρ z = (ρ i).character ∨
      virtualIrreducibleCharacter ρ z = -(ρ i).character := by
  rw [virtualIrreducibleCharacter_norm ρ hsep] at hnorm
  have hz : ∑ i, (z i) ^ 2 = 1 := by exact_mod_cast hnorm
  obtain ⟨i, hi, hzero⟩ := integer_sum_sq_one hz
  have heq : virtualIrreducibleCharacter ρ z = fun g => (z i : ℂ) * (ρ i).character g := by
    funext g
    apply Finset.sum_eq_single i
    · intro j _ hji
      simp [hzero j hji]
    · simp
  refine ⟨i, ?_⟩
  rcases hi with hi | hi
  · left
    funext g
    simpa [hi] using congrFun heq g
  · right
    funext g
    simpa [hi] using congrFun heq g

include hsep in
/-- Positive degree chooses the positive irreducible character. -/
theorem virtualIrreducibleCharacter_norm_one_positive {z : I → ℤ}
    (hnorm : characterPairing (virtualIrreducibleCharacter ρ z)
      (virtualIrreducibleCharacter ρ z) = 1)
    (hdegree : 0 < (virtualIrreducibleCharacter ρ z 1).re) :
    ∃ i, virtualIrreducibleCharacter ρ z = (ρ i).character := by
  obtain ⟨i, hi | hi⟩ := virtualIrreducibleCharacter_norm_one ρ hsep hnorm
  · exact ⟨i, hi⟩
  · have h := congrArg (fun f : G → ℂ => (f 1).re) hi
    simp only [Pi.neg_apply, Complex.neg_re, Representation.char_one, Complex.natCast_re] at h
    have hn : 0 ≤ (Module.finrank ℂ (W i) : ℝ) := Nat.cast_nonneg _
    linarith


/-- Isomorphism classes within a finite family of actual irreducibles. -/
def irrepFamilySetoid {J : Type} (S : J → ComplexIrrep G) : Setoid J where
  r i j := Nonempty (Representation.Equiv (S i).rep (S j).rep)
  iseqv := ⟨fun i => ⟨Representation.Equiv.refl (S i).rep⟩,
    fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩⟩

abbrev IrrepFamilyClasses {J : Type} (S : J → ComplexIrrep G) := Quotient (irrepFamilySetoid S)

def irrepClassRepresentative {J : Type} (S : J → ComplexIrrep G) (q : IrrepFamilyClasses S) :
    ComplexIrrep G := S q.out

omit [Fintype G] in
theorem irrepClassRepresentative_separated {J : Type} (S : J → ComplexIrrep G)
    (q r : IrrepFamilyClasses S)
    (h : Nonempty (Representation.Equiv (irrepClassRepresentative S q).rep
      (irrepClassRepresentative S r).rep)) : q = r := by
  calc
    q = Quotient.mk _ q.out := q.out_eq.symm
    _ = Quotient.mk _ r.out := Quotient.sound h
    _ = r := r.out_eq

/-- Group integral coefficients over equal irreducible isomorphism classes. -/
def groupedIrrepCoefficients {J : Type} [Fintype J] (S : J → ComplexIrrep G) (z : J → ℤ)
    (q : IrrepFamilyClasses S) : ℤ :=
  ∑ i ∈ Finset.univ.filter (fun i => Quotient.mk (irrepFamilySetoid S) i = q), z i

omit [Fintype G] in
/-- Finite grouping produces a distinct irreducible expansion without any
classification or a priori list of irreducible representations. -/
theorem groupIrrepCharacterSum {J : Type} [Fintype J] (S : J → ComplexIrrep G) (z : J → ℤ)
    (g : G) :
    (∑ i, (z i : ℂ) * (S i).rep.character g) =
      ∑ q : IrrepFamilyClasses S,
        (groupedIrrepCoefficients S z q : ℂ) * (irrepClassRepresentative S q).rep.character g := by
  rw [← Finset.sum_fiberwise Finset.univ (fun i => Quotient.mk (irrepFamilySetoid S) i)]
  apply Finset.sum_congr rfl
  intro q _
  simp only [groupedIrrepCoefficients, Int.cast_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  have hq : Quotient.mk (irrepFamilySetoid S) i = q := (Finset.mem_filter.mp hi).2
  have he : Nonempty (Representation.Equiv (S i).rep (S q.out).rep) :=
    Quotient.exact (hq.trans q.out_eq.symm)
  obtain ⟨e⟩ := he
  rw [Representation.char_iso e]
  rfl

/-- Norm one for any finite integral combination of actual irreducible characters. -/
theorem irreducible_sum_norm_one {J : Type} [Fintype J] (S : J → ComplexIrrep G) (z : J → ℤ)
    (χ : G → ℂ) (hexp : ∀ g, χ g = ∑ i, (z i : ℂ) * (S i).rep.character g)
    (hnorm : characterPairing χ χ = 1) :
    ∃ T : ComplexIrrep G, χ = T.rep.character ∨ χ = -T.rep.character := by
  let R := fun q : IrrepFamilyClasses S => (irrepClassRepresentative S q).rep
  let c := groupedIrrepCoefficients S z
  have hc : χ = virtualIrreducibleCharacter R c := by
    funext g
    exact (hexp g).trans (groupIrrepCharacterSum S z g)
  rw [hc] at hnorm
  obtain ⟨q, hq⟩ := virtualIrreducibleCharacter_norm_one R
    (irrepClassRepresentative_separated S) hnorm
  exact ⟨irrepClassRepresentative S q, hc ▸ hq⟩

/-- Virtual trace characters as finite integer combinations of actual finite
representations. -/
def IsIntegralVirtualCharacter (χ : G → ℂ) : Prop :=
  ∃ (n : ℕ) (S : Fin n → FDRep ℂ G) (z : Fin n → ℤ),
    ∀ g, χ g = ∑ i, (z i : ℂ) * (S i).character g

/-- Every integral virtual character of norm one is an actual irreducible
character up to sign. Maschke supplies all required decompositions. -/
theorem integralVirtual_norm_one {χ : G → ℂ} (hvirtual : IsIntegralVirtualCharacter χ)
    (hnorm : characterPairing χ χ = 1) :
    ∃ T : ComplexIrrep G, χ = T.rep.character ∨ χ = -T.rep.character := by
  obtain ⟨n, S, z, hχ⟩ := hvirtual
  have hS (i : Fin n) := character_eq_sum_irreducibles (S i).ρ
  choose m T hT using hS
  let J := Σ i : Fin n, Fin (m i)
  let U : J → ComplexIrrep G := fun p => T p.1 p.2
  let c : J → ℤ := fun p => z p.1
  apply irreducible_sum_norm_one U c χ _ hnorm
  intro g
  rw [hχ g]
  change (∑ i, (z i : ℂ) * Representation.character (S i).ρ g) =
    ∑ p : J, (z p.1 : ℂ) * (T p.1 p.2).rep.character g
  simp_rw [hT, Finset.mul_sum]
  rw [Fintype.sum_sigma]

/-- Positive degree determines the sign, giving the actual irreducible character. -/
theorem integralVirtual_norm_one_positive {χ : G → ℂ}
    (hvirtual : IsIntegralVirtualCharacter χ) (hnorm : characterPairing χ χ = 1)
    (hdegree : 0 < (χ 1).re) : ∃ T : ComplexIrrep G, χ = T.rep.character := by
  obtain ⟨T, hT | hT⟩ := integralVirtual_norm_one hvirtual hnorm
  · exact ⟨T, hT⟩
  · have h := congrArg (fun f : G → ℂ => (f 1).re) hT
    simp only [Pi.neg_apply, Complex.neg_re, Representation.char_one, Complex.natCast_re] at h
    have hn : 0 ≤ (Module.finrank ℂ T.Carrier : ℝ) := Nat.cast_nonneg _
    linarith


omit [Fintype G] in
/-- Any finite integral combination of genuine finite representation characters
is an integral virtual character in the intrinsic sense above. -/
theorem isIntegralVirtualCharacter_sum {J : Type} [Fintype J]
    (S : J → FDRep ℂ G) (z : J → ℤ) :
    IsIntegralVirtualCharacter (fun g => ∑ j, (z j : ℂ) * (S j).character g) := by
  let e := Fintype.equivFin J
  refine ⟨Fintype.card J, fun i => S (e.symm i), fun i => z (e.symm i), fun g => ?_⟩
  exact (e.symm.sum_comp (fun j => (z j : ℂ) * (S j).character g)).symm

/-- The signed Young determinant is intrinsically an integral virtual character. -/
theorem jacobiTrudiYoungCharacter_isIntegralVirtual (A : Type) [Fintype A]
    {k : ℕ} (lam : Fin k → ℕ) :
    IsIntegralVirtualCharacter (jacobiTrudiYoungCharacter A lam) := by
  let S := fun σ : Equiv.Perm (Fin k) => FDRep.of
    (youngPermutationRep A (Fin k) (fun i => (jacobiTrudiContent lam σ i).toNat))
  let z := fun σ : Equiv.Perm (Fin k) =>
    if ∀ i, 0 ≤ jacobiTrudiContent lam σ i then (σ.sign : ℤ) else 0
  have h : jacobiTrudiYoungCharacter A lam =
      fun g => ∑ σ, (z σ : ℂ) * (S σ).character g := by
    funext g
    unfold jacobiTrudiYoungCharacter
    apply Finset.sum_congr rfl
    intro σ _
    dsimp [S, z]
    split <;> simp_all
    rfl
  rw [h]
  exact isIntegralVirtualCharacter_sum S z

/-- Norm one and positive degree turn the concrete Jacobi–Trudi virtual character
into an actual irreducible character, independently of Specht theory. -/
theorem jacobiTrudiYoungCharacter_irreducible (A : Type) [Fintype A]
    {k : ℕ} (lam : Fin k → ℕ)
    (hnorm : characterPairing (jacobiTrudiYoungCharacter A lam)
      (jacobiTrudiYoungCharacter A lam) = 1)
    (hdegree : 0 < (jacobiTrudiYoungCharacter A lam 1).re) :
    ∃ T : ComplexIrrep (Equiv.Perm A), jacobiTrudiYoungCharacter A lam = T.rep.character :=
  integralVirtual_norm_one_positive (jacobiTrudiYoungCharacter_isIntegralVirtual A lam) hnorm hdegree

end
end OAI.Problem346.FiniteCharacter
