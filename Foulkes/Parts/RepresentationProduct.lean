import Foulkes.Parts.RepresentationWeights
import Foulkes.Parts.OrbitProduct

namespace Foulkes.FixedScale.Parts

open scoped BigOperators Classical TensorProduct
open Finset MvPolynomial Foulkes.Finite OAI.Problem346.FiniteCharacter Representation

noncomputable section

variable {I J : Type} [Fintype I] [Fintype J] {t : ℕ}

omit [Fintype I] in
private theorem colouringContent_relabel (c : PositionColourings I (Fin t))
    (σ : Equiv.Perm (Fin t)) (i : Fin t) :
    colouringContent (σ ∘ c : PositionColourings I (Fin t)) i = colouringContent c (σ.symm i) := by
  apply Nat.card_congr
  exact Equiv.subtypeEquiv (.refl _) (fun _ => σ.eq_symm_apply.symm)

private def fixedColourings_relabel (g : Equiv.Perm I) (σ : Equiv.Perm (Fin t)) :
    {c : PositionColourings I (Fin t) // g • c = c} ≃ {c : PositionColourings I (Fin t) // g • c = c} where
  toFun c := ⟨σ ∘ c.val, funext (fun i => congrArg σ (congrFun c.property i))⟩
  invFun c := ⟨σ.symm ∘ c.val, funext (fun i => congrArg σ.symm (congrFun c.property i))⟩
  left_inv c := Subtype.ext (by funext i; simp)
  right_inv c := Subtype.ext (by funext i; simp)

theorem colouringTrace_isSymmetric (g : Equiv.Perm I) (t : ℕ) : (colouringTrace g t).IsSymmetric := by
  intro σ
  unfold colouringTrace
  rw [map_sum]
  refine Fintype.sum_equiv (fixedColourings_relabel g σ) _ _ (fun c => ?_)
  rw [rename_monomial]
  congr 2
  ext i
  simp only [Finsupp.mapDomain_equiv_apply, stripExponent_apply, fixedColourings_relabel, Equiv.coe_fn_mk,
    colouringContent_relabel]

private def fixedColourings_sum (g : Equiv.Perm I) (h : Equiv.Perm J) :
    {c : PositionColourings (I ⊕ J) (Fin t) // Equiv.Perm.sumCongr g h • c = c} ≃
      {c : PositionColourings I (Fin t) // g • c = c} × {c : PositionColourings J (Fin t) // h • c = c} where
  toFun c :=
    (⟨c.val ∘ Sum.inl, funext (fun i => congrFun c.property (Sum.inl i))⟩,
      ⟨c.val ∘ Sum.inr, funext (fun i => congrFun c.property (Sum.inr i))⟩)
  invFun p := ⟨Sum.elim p.1.val p.2.val, funext (fun x => by
    cases x with
    | inl i => exact congrFun p.1.property i
    | inr j => exact congrFun p.2.property j)⟩
  left_inv c := Subtype.ext (by funext x; cases x <;> rfl)
  right_inv p := rfl

theorem colouringTrace_sumCongr (g : Equiv.Perm I) (h : Equiv.Perm J) (t : ℕ) :
    colouringTrace (Equiv.Perm.sumCongr g h) t = colouringTrace g t * colouringTrace h t := by
  unfold colouringTrace
  rw [sum_mul]
  simp only [mul_sum]
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (fixedColourings_sum (t := t) g h) _ _ (fun c => ?_)
  rw [monomial_mul_monomial, one_mul]
  congr 2
  ext i
  simp only [Finsupp.add_apply, stripExponent_apply, colouringContent_sum_comp]
  rfl

variable {G H V W : Type} [Group G] [Fintype G] [Group H] [Fintype H]
variable [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

omit [FiniteDimensional ℂ V] in
theorem complexRepresentationWeight_isSymmetric (γ : G →* Equiv.Perm I) (ρ : Representation ℂ G V) (t : ℕ) :
    (complexRepresentationWeight γ ρ t).IsSymmetric := by
  intro σ
  simp only [complexRepresentationWeight, map_mul, map_sum, rename_C]
  simp_rw [fun g : G => colouringTrace_isSymmetric (γ g) t σ]

theorem representationWeight_isSymmetric (γ : G →* Equiv.Perm I) (ρ : Representation ℂ G V) (t : ℕ) :
    (representationWeight γ ρ t).IsSymmetric := by
  intro σ
  apply map_injective (Int.castRingHom ℂ) Int.cast_injective
  rw [map_rename, map_representationWeight]
  exact complexRepresentationWeight_isSymmetric γ ρ t σ

/-- The position action on a disjoint union, restricted to a product group. -/
def sumPositionAction (γ : G →* Equiv.Perm I) (ε : H →* Equiv.Perm J) :
    G × H →* Equiv.Perm (I ⊕ J) :=
  (Equiv.Perm.sumCongrHom I J).comp (γ.prodMap ε)

/-- The exterior tensor product of two representations, as a representation of the product group. -/
def outerTensor (ρ : Representation ℂ G V) (π : Representation ℂ H W) :
    Representation ℂ (G × H) (V ⊗[ℂ] W) :=
  Representation.tprod (ρ.comp (MonoidHom.fst G H)) (π.comp (MonoidHom.snd G H))

omit [Fintype G] [Fintype H] in
@[simp] theorem outerTensor_character (ρ : Representation ℂ G V) (π : Representation ℂ H W)
    (g : G × H) : (outerTensor ρ π).character g = ρ.character g.1 * π.character g.2 := by
  unfold outerTensor
  rw [char_tensor]
  rfl

theorem complexRepresentationWeight_mul (γ : G →* Equiv.Perm I) (ε : H →* Equiv.Perm J)
    (ρ : Representation ℂ G V) (π : Representation ℂ H W) (t : ℕ) :
    complexRepresentationWeight (sumPositionAction γ ε) (outerTensor ρ π) t =
      complexRepresentationWeight γ ρ t * complexRepresentationWeight ε π t := by
  simp only [complexRepresentationWeight, Nat.card_prod, Nat.cast_mul, mul_inv, map_mul,
    outerTensor_character, sumPositionAction, MonoidHom.comp_apply,
    Equiv.Perm.sumCongrHom_apply, colouringTrace_sumCongr]
  let A (g : G) := C (ρ.character g⁻¹) * colouringTrace (γ g) t
  let B (h : H) := C (π.character h⁻¹) * colouringTrace (ε h) t
  rw [show (∑ x : G × H, C (ρ.character x⁻¹.1) * C (π.character x⁻¹.2) *
      (colouringTrace ((γ.prodMap ε) x).1 t * colouringTrace ((γ.prodMap ε) x).2 t)) =
      ∑ x : G × H, A x.1 * B x.2 by
    apply sum_congr rfl
    rintro ⟨g,h⟩ _
    change C (ρ.character g⁻¹) * C (π.character h⁻¹) *
      (colouringTrace (γ g) t * colouringTrace (ε h) t) = A g * B h
    dsimp [A, B]
    ring, Fintype.sum_prod_type' (f := fun g h => A g * B h)]
  simp_rw [← mul_sum, ← sum_mul]
  change _ = (C ((Nat.card G : ℂ)⁻¹) * ∑ g, A g) * (C ((Nat.card H : ℂ)⁻¹) * ∑ h, B h)
  ring

theorem representationWeight_mul (γ : G →* Equiv.Perm I) (ε : H →* Equiv.Perm J)
    (ρ : Representation ℂ G V) (π : Representation ℂ H W) (t : ℕ) :
    representationWeight (sumPositionAction γ ε) (outerTensor ρ π) t =
      representationWeight γ ρ t * representationWeight ε π t := by
  apply map_injective (Int.castRingHom ℂ) Int.cast_injective
  simp only [map_mul, map_representationWeight, complexRepresentationWeight_mul]

end
end Foulkes.FixedScale.Parts
