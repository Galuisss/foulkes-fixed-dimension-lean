import Foulkes.FrameInterpolation.OpenRank
import Foulkes.FrameInterpolation.RowCoefficient
import Foulkes.FrameInterpolation.RowReadout

namespace Foulkes.FrameInterpolation

open MvPolynomial Finset
open scoped BigOperators Classical
noncomputable section

variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]

/-- A linear form written in standard coordinates. -/
def coordinateLinear {ι R : Type*} [Fintype ι] [CommRing R] (v : ι → R) :
    MvPolynomial ι R := ∑ j, C (v j) * MvPolynomial.X j

theorem coordinateLinear_map {ι R S : Type*} [Fintype ι] [CommRing R] [CommRing S]
    (φ : R →+* S) (v : ι → R) :
    MvPolynomial.map φ (coordinateLinear v) = coordinateLinear (φ ∘ v) := by
  simp [coordinateLinear, map_sum]

/-- A linear form supported only on the auxiliary coordinates. -/
def auxiliaryLinear {R : Type*} [CommRing R] (v : Y → R) : MvPolynomial (X ⊕ Y) R :=
  ∑ j, C (v j) * MvPolynomial.X (Sum.inr j)

omit [Fintype X] in
theorem auxiliaryLinear_map {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (v : Y → R) :
    MvPolynomial.map φ (auxiliaryLinear (X:=X) v) = auxiliaryLinear (φ ∘ v) := by
  simp [auxiliaryLinear, map_sum]

/-- The coefficient of one distinguished high-degree power, with all other
factors restricted to the auxiliary coordinates. -/
def ordinaryRowProduct {R : Type*} [CommRing R] {a D : ℕ} (Cdeg : ℕ)
    (Q : Fin D → Y → R) (B : Fin a → Y → R) (i : Fin a) (A : X ⊕ Y → R) :
    MvPolynomial (X ⊕ Y) R :=
  (∏ j, auxiliaryLinear (Q j)) *
    (∏ j ∈ univ.erase i, (auxiliaryLinear (B j))^Cdeg) * (coordinateLinear A)^Cdeg

theorem ordinaryRowProduct_map {R S : Type*} [CommRing R] [CommRing S] {a D : ℕ}
    (φ : R →+* S) (Cdeg : ℕ) (Q : Fin D → Y → R) (B : Fin a → Y → R)
    (i : Fin a) (A : X ⊕ Y → R) :
    MvPolynomial.map φ (ordinaryRowProduct Cdeg Q B i A) =
      ordinaryRowProduct Cdeg (fun j => φ ∘ Q j) (fun j => φ ∘ B j) i (φ ∘ A) := by
  simp [ordinaryRowProduct, map_prod, auxiliaryLinear_map, coordinateLinear_map]

variable {K : Type*} [Field K]

/-- The actual row readout associated to fixed auxiliary linear forms. -/
def ordinaryRowFamily {a D : ℕ} (e c l : ℕ) (W : Z → Y → K)
    (Q : Fin D → Y → K) (B : Fin a → Y → K) (i : Fin a) (A : X ⊕ Y → K) :
    RowIndex X Z c l → K :=
  fun r => ordinaryRowCoefficient e (ordinaryRowProduct (c+l) Q B i A)
    (fun z => auxiliaryLinear (W z)) (rowXExponent r.1) (boxExponent r.2)

private abbrev Parameter (D a : ℕ) (Y Z : Type*) := ((Z ⊕ (Fin D ⊕ Fin a)) × Y)

private def rowAtParameters {a D : ℕ} (e c l : ℕ) (i : Fin a) (A : X ⊕ Y → K)
    (r : RowIndex X Z c l) : MvPolynomial (Parameter D a Y Z) K :=
  let P := ordinaryRowProduct (c+l)
    (fun j y => MvPolynomial.X (Sum.inr (Sum.inl j),y)) (fun j y => MvPolynomial.X (Sum.inr (Sum.inr j),y)) i (C ∘ A)
  let V (z : Z) := auxiliaryLinear (X:=X) (fun y : Y => MvPolynomial.X (Sum.inl z,y))
  C (rowFactorial r.2) * (P * ∏ z, (V z)^boxExponent r.2 z).coeff
    ((rowXExponent r.1).sumElim (exponent fun _ : Y => e))

private theorem eval_rowAtParameters {a D : ℕ} (e c l : ℕ) (i : Fin a) (A : X ⊕ Y → K)
    (r : RowIndex X Z c l) (s : Parameter D a Y Z → K) :
    eval s (rowAtParameters e c l i A r) =
      ordinaryRowFamily e c l (fun z y => s (Sum.inl z,y))
        (fun j y => s (Sum.inr (Sum.inl j),y)) (fun j y => s (Sum.inr (Sum.inr j),y)) i A r := by
  simp only [rowAtParameters, map_mul, eval_C, ← MvPolynomial.coeff_map]
  simp only [ordinaryRowProduct_map, map_prod, map_pow, auxiliaryLinear_map,
    Function.comp_def, eval_C, eval_X]
  rfl

variable [Infinite K]

/-- If each distinguished row has a spanning specialization, there is one
common specialization for all the rows. The tests are allowed to vary in
the distinguished linear factor only. -/
theorem exists_common_ordinary_rows {a D : ℕ} (e c l : ℕ)
    (h : ∀ i : Fin a, ∃ (W : Z → Y → K) (Q : Fin D → Y → K) (B : Fin a → Y → K),
      Submodule.span K (Set.range (ordinaryRowFamily (X:=X) e c l W Q B i)) = ⊤) :
    ∃ (W : Z → Y → K) (Q : Fin D → Y → K) (B : Fin a → Y → K),
      ∀ i : Fin a, Submodule.span K (Set.range (ordinaryRowFamily (X:=X) e c l W Q B i)) = ⊤ := by
  have hx (i : Fin a) : ∃ s : Parameter D a Y Z → K,
      Submodule.span K (Set.range fun A : X ⊕ Y → K =>
        fun r : RowIndex X Z c l => eval s (rowAtParameters e c l i A r)) = ⊤ := by
    obtain ⟨W,Q,B,hfull⟩ := h i
    let s (p : Parameter D a Y Z) := p.1.elim W (Sum.elim Q B) p.2
    refine ⟨s, ?_⟩
    simpa only [eval_rowAtParameters, s, Sum.elim_inl, Sum.elim_inr] using hfull
  obtain ⟨s, hs⟩ := exists_common_spanning_specialization (fun i A r => rowAtParameters e c l i A r) hx
  refine ⟨fun z y => s (Sum.inl z,y), fun j y => s (Sum.inr (Sum.inl j),y),
    fun j y => s (Sum.inr (Sum.inr j),y), ?_⟩
  intro i
  simpa only [eval_rowAtParameters] using hs i

end
end Foulkes.FrameInterpolation
