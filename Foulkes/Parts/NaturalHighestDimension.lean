import Foulkes.Parts.RepresentationNaturalDimension
import Foulkes.Parts.OrbitHighest
import Foulkes.Finite.Weights

namespace Foulkes.FixedScale.Parts

open scoped BigOperators Classical
open Finset Representation OAI.Problem346.FiniteCharacter
open OAI.Problem346.FiniteCharacter.Highest

noncomputable section

variable {I D : Type} [Fintype I] [Fintype D] {t : ℕ}

abbrev ContentVector (I : Type) {t : ℕ} (l : Fin t → ℕ) := ContentColourings I (Fin t) l →₀ ℂ

def pointwiseLinear {V W : Type} [AddCommMonoid V] [AddCommMonoid W] [Module ℂ V] [Module ℂ W]
    (f : V →ₗ[ℂ] W) : (D → V) →ₗ[ℂ] D → W where
  toFun x d := f (x d)
  map_add' x y := funext fun d => map_add f (x d) (y d)
  map_smul' c x := funext fun d => map_smul f c (x d)

/-- The part of a content subspace whose individual components are highest words. -/
def naturalHighestSubspace (l : Fin t → ℕ) (U : Submodule ℂ (D → ContentVector I l)) :
    Submodule ℂ (D → ↥(space I l).toSubmodule) :=
  U.comap (pointwiseLinear (V := ↥(space I l).toSubmodule) (W := ContentVector I l) (incl I l).toLinearMap)

private theorem highest_has_retraction (l : Fin t → ℕ) :
    ∃ r : IntertwiningMap (Y I l) (S I l), ∀ x, r (incl I l x) = x := by
  let g := IntertwiningMap.equivLinearMapAsModule (S I l) (Y I l) (incl I l)
  have h : Function.Injective g := Subtype.val_injective
  let _ : AddCommGroup (S I l).asModule := inferInstanceAs (AddCommGroup ↥(space I l).toSubmodule)
  let _ : AddCommGroup (Y I l).asModule := inferInstanceAs (AddCommGroup (ContentVector I l))
  let _ : NeZero (Nat.card (Equiv.Perm I) : ℂ) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  let ident : (S I l).asModule →ₗ[MonoidAlgebra ℂ (Equiv.Perm I)] (S I l).asModule := LinearMap.id
  obtain ⟨r,hr⟩ := IsSemisimpleModule.extension_property
    (R := MonoidAlgebra ℂ (Equiv.Perm I)) (M := (Y I l).asModule) (N := (S I l).asModule)
    (P := (S I l).asModule) g h ident
  exact ⟨(IntertwiningMap.equivLinearMapAsModule (Y I l) (S I l)).symm r,fun x => LinearMap.congr_fun hr x⟩

private def jtShape (l : Fin t → ℕ) (σ : Equiv.Perm (Fin t)) : Fin t → ℕ :=
  fun i => (jacobiTrudiContent l σ i).toNat

private def jtValid (l : Fin t → ℕ) (σ : Equiv.Perm (Fin t)) : Prop :=
  ∀ i, 0 ≤ jacobiTrudiContent l σ i

private abbrev jtPlus (l : Fin t → ℕ) := {σ : Equiv.Perm (Fin t) // jtValid l σ ∧ σ.sign = 1}
private abbrev jtMinus (l : Fin t → ℕ) := {σ : Equiv.Perm (Fin t) // jtValid l σ ∧ σ.sign = -1}

private def jtMinusSpace (I : Type) (l : Fin t → ℕ) : jtMinus l ⊕ Unit → Type
  | .inl k => ContentVector I (jtShape l k.val)
  | .inr _ => ↥(space I l).toSubmodule

private instance (l : Fin t → ℕ) (k : jtMinus l ⊕ Unit) : AddCommGroup (jtMinusSpace I l k) :=
  match k with
  | .inl k => inferInstanceAs (AddCommGroup (ContentVector I (jtShape l k.val)))
  | .inr _ => inferInstanceAs (AddCommGroup ↥(space I l).toSubmodule)

private instance (l : Fin t → ℕ) (k : jtMinus l ⊕ Unit) : Module ℂ (jtMinusSpace I l k) :=
  match k with
  | .inl k => inferInstanceAs (Module ℂ (ContentVector I (jtShape l k.val)))
  | .inr _ => inferInstanceAs (Module ℂ ↥(space I l).toSubmodule)

private instance (l : Fin t → ℕ) (k : jtMinus l ⊕ Unit) : FiniteDimensional ℂ (jtMinusSpace I l k) :=
  match k with
  | .inl k => inferInstanceAs (FiniteDimensional ℂ (ContentVector I (jtShape l k.val)))
  | .inr _ => inferInstanceAs (FiniteDimensional ℂ ↥(space I l).toSubmodule)

private def jtMinusRep (l : Fin t → ℕ) (k : jtMinus l ⊕ Unit) :
    Representation ℂ (Equiv.Perm I) (jtMinusSpace I l k) :=
  match k with
  | .inl k => Y I (jtShape l k.val)
  | .inr _ => S I l

private def jtMinusSubspace (l : Fin t → ℕ)
    (U : ∀ m : Fin t → ℕ, Submodule ℂ (D → ContentVector I m)) (k : jtMinus l ⊕ Unit) :
    Submodule ℂ (D → jtMinusSpace I l k) :=
  match k with
  | .inl k => U (jtShape l k.val)
  | .inr _ => naturalHighestSubspace l (U l)

private theorem jt_signed_split {R : Type*} [Ring R] (l : Fin t → ℕ)
    (f : Equiv.Perm (Fin t) → R) :
    (∑ σ : Equiv.Perm (Fin t), (if jtValid l σ then ((σ.sign : ℤ) : R) else 0) * f σ) =
      (∑ σ : jtPlus l, f σ.val) - ∑ σ : jtMinus l, f σ.val := by
  have hP : (∑ σ : jtPlus l, f σ.val) = ∑ σ, if jtValid l σ ∧ σ.sign = 1 then f σ else 0 := by
    rw [← sum_filter]
    exact (sum_subtype _ (fun σ => by simp) _).symm
  have hN : (∑ σ : jtMinus l, f σ.val) = ∑ σ, if jtValid l σ ∧ σ.sign = -1 then f σ else 0 := by
    rw [← sum_filter]
    exact (sum_subtype _ (fun σ => by simp) _).symm
  rw [hP,hN,← sum_sub_distrib]
  apply sum_congr rfl
  intro σ _
  by_cases h : jtValid l σ
  · rcases Int.units_eq_one_or σ.sign with hσ | hσ
    · simp [h,hσ]
    · simp [h,hσ]
  · simp [h]

set_option maxHeartbeats 800000 in
/-- Jacobi–Trudi alternation computes the dimension of the highest part of a
family of content subspaces preserved by all position intertwiners. -/
theorem naturalHighest_finrank (l : Fin t → ℕ) (hl : Antitone l) (hs : ∑ i, l i = Fintype.card I)
    (U : ∀ m : Fin t → ℕ, Submodule ℂ (D → ContentVector I m))
    (hNat : ∀ m n (f : IntertwiningMap (Y I m) (Y I n)) (u : D → ContentVector I m),
      u ∈ U m → (fun d => f (u d)) ∈ U n) :
    (Module.finrank ℂ (naturalHighestSubspace l (U l)) : ℤ) =
      ∑ σ : Equiv.Perm (Fin t), (if jtValid l σ then (σ.sign : ℤ) else 0) *
        (Module.finrank ℂ (U (jtShape l σ)) : ℤ) := by
  obtain ⟨T,hT⟩ := jacobiTrudiYoungCharacter_is_irreducible I t l hl hs
  obtain ⟨f,hf⟩ := embeds_in_space l hl hs T hT
  obtain ⟨g,hg⟩ := embeds_from_space l T hT
  have hCharS := hT.trans (same_character (W := ↥(space I l).toSubmodule) T.rep (S I l) f hf g hg)
  obtain ⟨ret,hRet⟩ := highest_has_retraction (I := I) l
  let J := jtPlus l
  let K := jtMinus l
  let R := jtMinusSpace I l
  let ρ (σ : J) := Y I (jtShape l σ.val)
  let σ := jtMinusRep (I := I) l
  let V := jtMinusSubspace l U
  have hChar : (piRep ρ).character = (piRep σ).character := by
    funext A
    rw [piRep_character,piRep_character,Fintype.sum_sum_type]
    change (∑ p : J, (Y I (jtShape l p.val)).character A) =
      (∑ q : K, (Y I (jtShape l q.val)).character A) +
        ∑ _ : Unit, Representation.character (V := ↥(space I l).toSubmodule) (S I l) A
    rw [Fintype.sum_unique (fun _ : Unit => Representation.character (V := ↥(space I l).toSubmodule) (S I l) A)]
    have hJT : jacobiTrudiYoungCharacter I l A =
        (∑ p : J, (Y I (jtShape l p.val)).character A) -
          ∑ q : K, (Y I (jtShape l q.val)).character A := by
      calc
        _ = ∑ τ : Equiv.Perm (Fin t), (if jtValid l τ then ((τ.sign : ℤ) : ℂ) else 0) *
            (Y I (jtShape l τ)).character A := by
          unfold jacobiTrudiYoungCharacter
          apply sum_congr rfl
          intro τ _
          by_cases h : ∀ i, 0 ≤ jacobiTrudiContent l τ i
          · rw [ite_eq_left h,ite_eq_left (show jtValid l τ from h)]
            rfl
          · rw [ite_eq_right h,ite_eq_right (show ¬jtValid l τ from h)]
            rfl
        _ = _ := jt_signed_split l (fun s => (Y I (jtShape l s)).character A)
    have he := (congrFun hCharS A).symm.trans hJT
    rw [he]
    ring
  have hUV (j : J) (k : K ⊕ Unit) (F : IntertwiningMap (ρ j) (σ k))
      (u : D → ContentVector I (jtShape l j.val)) (hu : u ∈ U (jtShape l j.val)) :
      (fun d => F (u d)) ∈ V k := by
    cases k with
    | inl k => exact hNat _ _ F u hu
    | inr k => exact hNat _ _ ((incl I l).comp F) u hu
  have hVU (k : K ⊕ Unit) (j : J) (F : IntertwiningMap (σ k) (ρ j))
      (u : D → R k) (hu : u ∈ V k) : (fun d => F (u d)) ∈ U (jtShape l j.val) := by
    cases k with
    | inl k => exact hNat _ _ F u hu
    | inr k =>
      have he := hNat _ _ (F.comp ret) (fun d => incl I l (u d)) hu
      change (fun d => F (ret (incl I l (u d)))) ∈ _ at he
      have hr : (fun d => F (ret (incl I l (u d)))) = fun d => F (u d) :=
        funext fun d => congrArg F (hRet (u d))
      rwa [hr] at he
  have he := finrank_sum_eq_of_character_eq_of_natural ρ σ hChar (fun j => U (jtShape l j.val)) V hUV hVU
  rw [Fintype.sum_sum_type] at he
  change (∑ j : J, Module.finrank ℂ (U (jtShape l j.val))) =
    (∑ k : K, Module.finrank ℂ (U (jtShape l k.val))) + ∑ _ : Unit, Module.finrank ℂ (naturalHighestSubspace l (U l)) at he
  rw [Fintype.sum_unique (fun _ : Unit => Module.finrank ℂ (naturalHighestSubspace l (U l)))] at he
  have hsum : (∑ j : J, (Module.finrank ℂ (U (jtShape l j.val)) : ℤ)) =
      (∑ k : K, (Module.finrank ℂ (U (jtShape l k.val)) : ℤ)) +
        Module.finrank ℂ (naturalHighestSubspace l (U l)) := by exact_mod_cast he
  have hh : (∑ τ : Equiv.Perm (Fin t), (if jtValid l τ then (τ.sign : ℤ) else 0) *
      (Module.finrank ℂ (U (jtShape l τ)) : ℤ)) =
      (∑ j : J, (Module.finrank ℂ (U (jtShape l j.val)) : ℤ)) -
        ∑ k : K, (Module.finrank ℂ (U (jtShape l k.val)) : ℤ) := by
    simpa only [Int.cast_id] using jt_signed_split (R := ℤ) l
      (fun τ => (Module.finrank ℂ (U (jtShape l τ)) : ℤ))
  rw [hh]
  omega

/-- The usual Weyl coefficient of a natural weight family is its highest-space dimension. -/
theorem naturalHighest_finrank_eq_coeff (l : Fin t → ℕ) (hl : Antitone l)
    (hs : ∑ i, l i = Fintype.card I)
    (U : ∀ m : Fin t → ℕ, Submodule ℂ (D → ContentVector I m))
    (hNat : ∀ m n (f : IntertwiningMap (Y I m) (Y I n)) (u : D → ContentVector I m),
      u ∈ U m → (fun d => f (u d)) ∈ U n)
    (p : MvPolynomial (Fin t) ℤ)
    (hp : ∀ m : Fin t → ℕ, (∑ i, m i) = ∑ i, l i →
      (Module.finrank ℂ (U m) : ℤ) = p.coeff (Foulkes.Finite.stripExponent m)) :
    (Module.finrank ℂ (naturalHighestSubspace l (U l)) : ℤ) =
      (p * Foulkes.Finite.stripAlternant (Foulkes.Finite.weightStaircase t)).coeff
        (Foulkes.Finite.stripExponent (fun i => l i + Foulkes.Finite.weightStaircase t i)) := by
  rw [naturalHighest_finrank l hl hs U hNat]
  unfold Foulkes.Finite.stripAlternant
  simp only [Finset.mul_sum, MvPolynomial.coeff_sum, MvPolynomial.coeff_mul_monomial']
  apply Finset.sum_congr rfl
  intro σ _
  have hc : Foulkes.Finite.stripExponent (fun i => Foulkes.Finite.weightStaircase t (σ i)) ≤
      Foulkes.Finite.stripExponent (fun i => l i + Foulkes.Finite.weightStaircase t i) ↔ jtValid l σ := by
    change (∀ i, Foulkes.Finite.stripExponent
      (fun j => Foulkes.Finite.weightStaircase t (σ j)) i ≤
        Foulkes.Finite.stripExponent (fun j => l j + Foulkes.Finite.weightStaircase t j) i) ↔ _
    simp only [Foulkes.Finite.stripExponent_apply, jtValid]
    constructor
    · intro h i
      have hi := i.isLt
      have hj := (σ i).isLt
      have hh := h i
      dsimp [Foulkes.Finite.weightStaircase, jacobiTrudiContent] at *
      omega
    · intro h i
      have hi := i.isLt
      have hj := (σ i).isLt
      have hh := h i
      dsimp [Foulkes.Finite.weightStaircase, jacobiTrudiContent] at *
      omega
  have hd : Foulkes.Finite.stripExponent (fun i => l i + Foulkes.Finite.weightStaircase t i) -
      Foulkes.Finite.stripExponent (fun i => Foulkes.Finite.weightStaircase t (σ i)) =
      Foulkes.Finite.stripExponent (jtShape l σ) := by
    ext i
    simp only [Finsupp.coe_tsub, Pi.sub_apply, Foulkes.Finite.stripExponent_apply]
    have hi := i.isLt
    have hj := (σ i).isLt
    dsimp [Foulkes.Finite.weightStaircase, jtShape, jacobiTrudiContent]
    omega
  by_cases h : jtValid l σ
  · rw [ite_eq_left h, ite_eq_left (hc.mpr h), hd,
      hp (jtShape l σ) (jacobiTrudiContent_sum_toNat l σ h), mul_comm]
  · rw [ite_eq_right h, ite_eq_right (fun hh => h (hc.mp hh)), zero_mul]

end
end Foulkes.FixedScale.Parts
