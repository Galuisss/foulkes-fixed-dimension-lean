import Foulkes.MarkedBinary.PolynomialDescent
import Foulkes.MarkedBinary.MatrixHomotopy

namespace Foulkes.MarkedBinary.AffineCech.PolynomialResolution

open Matrix MvPolynomial Finset
open scoped BigOperators Classical
noncomputable section

variable {V K : Type} [Fintype V] [Field K] [IsAlgClosed K]
variable {I : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]

/-- Exactness at the middle of each nonzero fiber gives a Laurent lift
on every nonempty coordinate intersection. -/
theorem canLift_of_fiber_exact (P : PolynomialResolution V K I) (j : ℕ)
    (h : ∀ x : V → K, x ≠ 0 →
      LinearMap.ker ((P.matrix j).map (aeval x)).toLin' =
        LinearMap.range ((P.matrix (j+1)).map (aeval x)).toLin') :
    P.toLaurentResolution.CanLift j := by
  apply P.canLift_of_chart_contraction
  intro n t hn
  let v := t ⟨0,hn⟩
  refine exists_chart_contraction t v ⟨⟨0,hn⟩,rfl⟩ (P.matrix j) (P.matrix (j+1))
    (P.matrix_matrix_zero j) ?_
  intro x hx
  apply matrix_contraction_of_exact
  exact h x (fun he => hx (congrFun he v))

theorem endsAt_of_fiber_injective (P : PolynomialResolution V K I) (j : ℕ)
    (h : ∀ x : V → K, x ≠ 0 → Function.Injective ((P.matrix j).map (aeval x)).toLin') :
    P.toLaurentResolution.EndsAt j := by
  apply P.endsAt_of_chart_leftInverse
  intro n t hn
  let v := t ⟨0,hn⟩
  refine exists_chart_leftInverse t v ⟨⟨0,hn⟩,rfl⟩ (P.matrix j) ?_
  intro x hx
  exact h x (fun he => hx (congrFun he v))

omit [IsAlgClosed K] [∀ i, DecidableEq (I i)] in
/-- A homogeneous polynomial vector in the first kernel vanishes if its
local lifts admit a sufficiently short graded resolution by negatively
twisted free modules. -/
theorem first_kernel_zero (P : PolynomialResolution V K I) (p : ℕ)
    (hp : 1+p < Fintype.card V) (hneg : P.degree 2 < 0)
    (hLift : ∀ j < p+1, P.toLaurentResolution.CanLift j)
    (hEnd : P.toLaurentResolution.EndsAt (1+p))
    (φ : I 1 → MvPolynomial V K) {d : ℕ} (hd : P.degree 1 = (d:ℤ))
    (hφ : ∀ i, (φ i).IsHomogeneous d) (hker : P.matrix 0 *ᵥ φ = 0) :
    φ = 0 := by
  let R := P.toLaurentResolution
  let q : Laurent V (I 1 → K) := laurentCoordinates.symm (inLaurent ∘ φ)
  let f : (Fin 1 → V) → Laurent V (I 1 → K) := fun _ => q
  have hloc : IsLocal f := by
    intro t e he
    funext i
    change (laurentCoordinates.symm (inLaurent ∘ φ)) e i = 0
    rw [laurentCoordinates_symm_coeff,Function.comp_apply,← chartToLaurent_inChart t]
    exact chartToLaurent_coeff_zero t _ e he
  have hdeg : HasDegree f (R.degree 1) := by
    intro t e he
    funext i
    change (laurentCoordinates.symm (inLaurent ∘ φ)) e i = 0
    rw [laurentCoordinates_symm_coeff,Function.comp_apply]
    apply inLaurent_homogeneous (hφ i)
    exact hd ▸ he
  have hzero : R.map 0 ∘ f = 0 := by
    funext t
    apply laurentCoordinates.injective
    change laurentCoordinates (laurentMatrix ((P.matrix 0).map inLaurent) q) = _
    rw [laurentCoordinates_laurentMatrix]
    simp only [q,AddEquiv.apply_symm_apply]
    have he := congrArg (fun x : I 0 → MvPolynomial V K => inLaurent ∘ x) hker
    have hm : inLaurent ∘ (P.matrix 0 *ᵥ φ) = (P.matrix 0).map inLaurent *ᵥ (inLaurent ∘ φ) :=
      funext (RingHom.map_mulVec (inLaurent : MvPolynomial V K →ₐ[K] LaurentRing V K).toRingHom
        (P.matrix 0) φ)
    rw [← hm,he]
    ext i
    simp
  obtain ⟨g,hg,hg_deg,hgf⟩ := hLift 0 (by omega) 1 f (by omega) hloc hdeg hzero
  have hClosed : differential (R.map 1 ∘ g) = 0 := by
    rw [hgf]
    funext t
    simp [f,differential,Fin.sum_univ_two]
  obtain ⟨u,hu,hu_deg,hu_closed,hu_eq⟩ := R.straighten_closed_image p (j:=1)
    hp (fun i _ hi => hLift i (by omega)) hEnd g hg hg_deg hClosed
  have hu_zero : u = 0 :=
    closed_negative_degree_zero (by omega : 1 < Fintype.card V) hneg u hu hu_deg hu_closed
  have hf_zero : f = 0 := by
    rw [← hgf,← hu_eq,hu_zero]
    funext t
    simp
  have hq : q=0 := congrFun hf_zero (fun _ => Classical.choice (by
    have hC : 0 < Fintype.card V := by omega
    exact Fintype.card_pos_iff.mp hC))
  funext i
  apply inLaurent_injective (K:=K)
  have hs := congrFun (congrArg laurentCoordinates hq) i
  simpa [q] using hs

end
end Foulkes.MarkedBinary.AffineCech.PolynomialResolution
