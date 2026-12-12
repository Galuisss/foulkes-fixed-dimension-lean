import Foulkes.Parts.SchurPositive

namespace Foulkes.FixedScale.Parts

open scoped BigOperators Classical
open Finset MvPolynomial Foulkes.Finite OAI.Problem346.FiniteCharacter

noncomputable section

variable {I J : Type} (H : Subgroup (Equiv.Perm I)) (K : Subgroup (Equiv.Perm J)) {t : ℕ}

private def sumGroup : Subgroup (Equiv.Perm (I ⊕ J)) :=
  (H.prod K).map (Equiv.Perm.sumCongrHom I J)

private theorem sumGroup_orbit_iff (c d : PositionColourings (I ⊕ J) (Fin t)) :
    MulAction.orbitRel (sumGroup H K) _ c d ↔
      MulAction.orbitRel H (PositionColourings I (Fin t)) (c ∘ Sum.inl) (d ∘ Sum.inl) ∧
        MulAction.orbitRel K (PositionColourings J (Fin t)) (c ∘ Sum.inr) (d ∘ Sum.inr) := by
  constructor
  · rintro ⟨⟨g,hg⟩,he⟩
    rcases hg with ⟨⟨g₁,g₂⟩, ⟨h₁,h₂⟩, rfl⟩
    exact ⟨⟨⟨g₁,h₁⟩,funext fun i => congrFun he (Sum.inl i)⟩,
      ⟨⟨g₂,h₂⟩, funext fun j => congrFun he (Sum.inr j)⟩⟩
  · rintro ⟨⟨⟨g₁,h₁⟩,he₁⟩,⟨⟨g₂,h₂⟩,he₂⟩⟩
    refine ⟨⟨_,⟨(g₁,g₂),⟨h₁,h₂⟩,rfl⟩⟩,funext fun x => ?_⟩
    cases x with
    | inl i => exact congrFun he₁ i
    | inr j => exact congrFun he₂ j

private def sumOrbitEquiv (t : ℕ) : ColouringOrbits (sumGroup H K) t ≃
    ColouringOrbits H t × ColouringOrbits K t :=
  Equiv.ofBijective (Quotient.lift (fun c => (orbitClass (G := H) (c ∘ Sum.inl),
    orbitClass (G := K) (c ∘ Sum.inr))) (fun c d h => by
      obtain ⟨h₁,h₂⟩ := (sumGroup_orbit_iff H K c d).1 h
      exact Prod.ext (Quotient.sound h₁) (Quotient.sound h₂))) (by
    constructor
    · intro a b
      induction a using Quotient.inductionOn with
      | _ c =>
        induction b using Quotient.inductionOn with
        | _ d =>
          intro h
          exact Quotient.sound ((sumGroup_orbit_iff H K c d).2
            ⟨Quotient.exact (congrArg Prod.fst h), Quotient.exact (congrArg Prod.snd h)⟩)
    · rintro ⟨q₁,q₂⟩
      refine ⟨orbitClass (G := sumGroup H K) (Sum.elim q₁.out q₂.out), Prod.ext ?_ ?_⟩
      · exact Quotient.out_eq q₁
      · exact Quotient.out_eq q₂)

theorem colouringContent_sum_comp [Finite I] [Finite J]
    (c : PositionColourings (I ⊕ J) (Fin t)) (i : Fin t) :
    colouringContent c i = colouringContent (c ∘ Sum.inl) i + colouringContent (c ∘ Sum.inr) i := by
  unfold colouringContent
  rw [← Nat.card_sum]
  exact Nat.card_congr Equiv.subtypeSum

private theorem orbitContent_sum [Finite I] [Finite J] (q : ColouringOrbits (sumGroup H K) t) :
    orbitContent (sumGroup H K) q =
      orbitContent H (sumOrbitEquiv H K t q).1 + orbitContent K (sumOrbitEquiv H K t q).2 := by
  induction q using Quotient.inductionOn with
  | _ c =>
    change orbitContent (sumGroup H K) (orbitClass (G := sumGroup H K) c) =
      orbitContent H (orbitClass (G := H) (c ∘ Sum.inl)) +
        orbitContent K (orbitClass (G := K) (c ∘ Sum.inr))
    simp only [orbitContent_class]
    funext i
    exact colouringContent_sum_comp c i

theorem orbitPolynomial_sumGroup [Fintype I] [Fintype J] (t : ℕ) :
    orbitPolynomial (sumGroup H K) t = orbitPolynomial H t * orbitPolynomial K t := by
  unfold orbitPolynomial
  rw [sum_mul]
  simp only [mul_sum]
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (sumOrbitEquiv H K t)
    (fun q => (monomial (stripExponent (orbitContent (sumGroup H K) q)) 1 : P t))
    (fun q => monomial (stripExponent (orbitContent H q.1)) 1 *
      monomial (stripExponent (orbitContent K q.2)) 1) (fun q => ?_)
  rw [orbitContent_sum]
  rw [monomial_mul_monomial, one_mul]
  congr 2
  ext i
  simp

/-- A single orbit enumerator can have any finite position set and permutation subgroup. -/
def IsOrbitPolynomial (p : P t) : Prop :=
  ∃ (S : Type) (_ : Fintype S) (G : Subgroup (Equiv.Perm S)), p = orbitPolynomial G t

theorem IsOrbitPolynomial.schurPositive {p : P t} (hp : IsOrbitPolynomial p) : SchurPositive p := by
  obtain ⟨S, hS, G, rfl⟩ := hp
  exact orbitPolynomial_schurPositive G t

theorem IsOrbitPolynomial.mul {p q : P t} (hp : IsOrbitPolynomial p) (hq : IsOrbitPolynomial q) :
    IsOrbitPolynomial (p * q) := by
  obtain ⟨S, hS, G, rfl⟩ := hp
  obtain ⟨T, hT, L, rfl⟩ := hq
  exact ⟨S ⊕ T, inferInstance, sumGroup G L, (orbitPolynomial_sumGroup G L t).symm⟩

theorem IsOrbitPolynomial.plethysm (t d n : ℕ) : IsOrbitPolynomial (plethysmWeight t d n) :=
  ⟨Fin n × Fin d, inferInstance, gridBlockGroup n d, plethysmWeight_eq_blockOrbitWeightPolynomial n d t⟩

theorem IsOrbitPolynomial.one : IsOrbitPolynomial (1 : P t) := by
  rw [← plethysmWeight_zero t 0]
  exact IsOrbitPolynomial.plethysm t 0 0

theorem IsOrbitPolynomial.prod {A : Type*} (s : Finset A) (f : A → P t)
    (hf : ∀ a ∈ s, IsOrbitPolynomial (f a)) : IsOrbitPolynomial (∏ a ∈ s, f a) := by
  induction s using Finset.induction with
  | empty => simpa only [prod_empty] using (IsOrbitPolynomial.one (t := t))
  | @insert a s ha ih =>
    rw [prod_insert ha]
    exact (hf a (mem_insert_self _ _)).mul (ih fun b hb => hf b (mem_insert_of_mem hb))

end
end Foulkes.FixedScale.Parts
