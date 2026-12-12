import Foulkes.MarkedBinary.LaurentProjection
import Foulkes.MarkedBinary.ChartExactness
import Foulkes.MarkedBinary.ChartSplitting

namespace Foulkes.MarkedBinary.AffineCech

open MvPolynomial Matrix Finset
open scoped BigOperators Classical
noncomputable section

variable {V K : Type*} [Fintype V] [CommRing K]

theorem inLaurent_homogeneous {d : ℕ} {p : MvPolynomial V K} (hp : p.IsHomogeneous d) :
    LaurentHomogeneous (d : ℤ) (inLaurent p) := by
  intro e he
  change (AddMonoidAlgebra.mapDomain (natExponents V) p).coeff e = 0
  simp only [AddMonoidAlgebra.coeff_mapDomain,Finsupp.mapDomain_apply,Finsupp.sum,Finsupp.single_apply]
  apply Finset.sum_eq_zero
  intro u hu
  split_ifs with h
  · exfalso
    have hd : u.degree = d := by
      by_contra hn
      exact (Finsupp.mem_support_iff.mp hu) (hp.coeff_eq_zero hn)
    apply he
    rw [← h]
    change (∑ i : V, (u i : ℤ)) = (d : ℤ)
    exact_mod_cast (by
      rw [← hd, Finsupp.degree_eq_sum] : (∑ i : V, u i) = d)
  · rfl

variable {I J : Type*} [Fintype I] [Fintype J]

omit [Fintype V] [Fintype J] in
private theorem chartToLaurent_mulVec {n : ℕ} (t : Fin n → V)
    (A : Matrix J I (MvPolynomial V K)) (p : I → ChartRing t K) :
    (chartToLaurent t ∘ (A.map (inChart t) *ᵥ p)) =
      A.map inLaurent *ᵥ (chartToLaurent t ∘ p) := by
  funext j
  simp only [Function.comp_apply,mulVec,dotProduct,map_sum,map_mul,
    Matrix.map_apply,chartToLaurent_inChart]

omit [Fintype V] in
private theorem exists_chart_representative {n : ℕ} (f : (Fin n → V) → Laurent V (I → K))
    (h : IsLocal f) (t : Fin n → V) :
    ∃ q : I → ChartRing t K, chartToLaurent t ∘ q = laurentCoordinates (f t) := by
  have h' (i : I) : ∀ e, ¬ Admissible t e → (laurentCoordinates (f t) i).coeff e = 0 := by
    intro e he
    simp [h t e he]
  choose q hq using fun i => exists_chartToLaurent_eq (laurentCoordinates (f t) i) (h' i)
  exact ⟨q,funext hq⟩

/-- A graded free matrix complex over the polynomial coordinate ring. -/
structure PolynomialResolution (V K : Type*) [Fintype V] [CommRing K]
    (I : ℕ → Type*) [∀ i, Fintype (I i)] where
  degree : ℕ → ℤ
  matrix : ∀ j, Matrix (I j) (I (j+1)) (MvPolynomial V K)
  homogeneous : ∀ j u v, LaurentHomogeneous (degree j-degree (j+1))
    (inLaurent (matrix j u v))
  matrix_matrix_zero : ∀ j, matrix j * matrix (j+1) = 0

namespace PolynomialResolution

variable {Is : ℕ → Type*} [∀ j, Fintype (Is j)] [∀ j, DecidableEq (Is j)]

def toLaurentResolution (P : PolynomialResolution V K Is) :
    LaurentResolution V (fun j => Is j → K) where
  degree := P.degree
  map j := laurentMatrix ((P.matrix j).map inLaurent)
  local_map j n f hf := laurentMatrix_local (P.matrix j) f hf
  degree_map j n f hf := by
    have h := laurentMatrix_degree ((P.matrix j).map inLaurent) (P.homogeneous j) f hf
    simpa using h
  map_map_zero j p := by
    have hc := DFunLike.congr_fun (laurentMatrix_comp ((P.matrix j).map inLaurent)
      ((P.matrix (j+1)).map inLaurent)) p
    change _ = _
    rw [← AddMonoidHom.comp_apply, hc]
    rw [← Matrix.map_mul (f:=inLaurent),P.matrix_matrix_zero]
    apply laurentCoordinates.injective
    simp

/-- Local chart contractions give graded lifts by projecting an arbitrary
Laurent lift to the required degree. -/
theorem canLift_of_chart_contraction (P : PolynomialResolution V K Is) (j : ℕ)
    (h : ∀ n (t : Fin n → V), 0 < n →
      ∃ H : Matrix (Is (j+2)) (Is (j+1)) (ChartRing t K),
      ∃ G : Matrix (Is (j+1)) (Is j) (ChartRing t K),
        (P.matrix (j+1)).map (inChart t) * H + G * (P.matrix j).map (inChart t) = 1) :
    P.toLaurentResolution.CanLift j := by
  intro n f hn hloc hdeg hker
  have he (t : Fin n → V) : ∃ u : Laurent V (Is (j+2) → K),
      (∀ e, ¬Admissible t e → u e = 0) ∧ P.toLaurentResolution.map (j+1) u = f t := by
    obtain ⟨q,hq⟩ := exists_chart_representative f hloc t
    obtain ⟨H,G,hHG⟩ := h n t hn
    have hz : (P.matrix j).map (inChart t) *ᵥ q = 0 := by
      funext i
      apply (chartToLaurent_injective t)
      have hs := congrFun (chartToLaurent_mulVec t (P.matrix j) q) i
      rw [hq,← laurentCoordinates_laurentMatrix] at hs
      change chartToLaurent t _ = (laurentCoordinates (P.toLaurentResolution.map j (f t))) i at hs
      have hk := congrFun hker t
      change P.toLaurentResolution.map j (f t) = 0 at hk
      rw [hk] at hs
      simpa using hs
    let u := laurentCoordinates.symm (chartToLaurent t ∘ (H *ᵥ q))
    refine ⟨u,?_,?_⟩
    · intro e he
      funext i
      simp only [u,laurentCoordinates_symm_coeff,Function.comp_apply,Pi.zero_apply]
      exact chartToLaurent_coeff_zero _ _ _ he
    · apply laurentCoordinates.injective
      change laurentCoordinates (laurentMatrix ((P.matrix (j+1)).map inLaurent) u) = _
      rw [laurentCoordinates_laurentMatrix]
      simp only [u, AddEquiv.apply_symm_apply]
      rw [← chartToLaurent_mulVec]
      have hu : (P.matrix (j+1)).map (inChart t) *ᵥ (H *ᵥ q) = q := by
        have hs := congrArg (fun A : Matrix (Is (j+1)) (Is (j+1)) (ChartRing t K) => A *ᵥ q) hHG
        simpa [Matrix.add_mulVec,← Matrix.mulVec_mulVec,hz] using hs
      rwa [hu]
  choose u hu hu_eq using he
  let g := degreePart (P.degree (j+2)) ∘ u
  refine ⟨g,degreePart_local _ _ hu,degreePart_degree _ _,?_⟩
  funext t
  change laurentMatrix ((P.matrix (j+1)).map inLaurent) (degreePart (P.degree (j+2)) (u t)) = f t
  have he := laurentMatrix_degreePart ((P.matrix (j+1)).map inLaurent)
    (P.homogeneous (j+1)) (s:=P.degree (j+2)) (u t)
  rw [sub_add_cancel] at he
  rw [← he]
  change (degreePart (P.degree (j+1))) (P.toLaurentResolution.map (j+1) (u t)) = f t
  rw [hu_eq t]
  exact congrFun (degreePart_eq_of_degree _ _ hdeg) t

/-- A chartwise left inverse proves the final kernel is zero. -/
theorem endsAt_of_chart_leftInverse (P : PolynomialResolution V K Is) (j : ℕ)
    (h : ∀ n (t : Fin n → V), 0 < n →
      ∃ L : Matrix (Is (j+1)) (Is j) (ChartRing t K), L * (P.matrix j).map (inChart t) = 1) :
    P.toLaurentResolution.EndsAt j := by
  intro n f hn hloc _ hker
  funext t
  obtain ⟨q,hq⟩ := exists_chart_representative f hloc t
  obtain ⟨L,hL⟩ := h n t hn
  have hz : (P.matrix j).map (inChart t) *ᵥ q = 0 := by
    funext i
    apply (chartToLaurent_injective t)
    have hs := congrFun (chartToLaurent_mulVec t (P.matrix j) q) i
    rw [hq,← laurentCoordinates_laurentMatrix] at hs
    change chartToLaurent t _ = (laurentCoordinates (P.toLaurentResolution.map j (f t))) i at hs
    have hk := congrFun hker t
    change P.toLaurentResolution.map j (f t) = 0 at hk
    rw [hk] at hs
    simpa using hs
  have hq₀ : q = 0 := by
    simpa [← Matrix.mulVec_mulVec,hz] using
      (congrArg (fun A : Matrix (Is (j+1)) (Is (j+1)) (ChartRing t K) => A *ᵥ q) hL).symm
  apply laurentCoordinates.injective
  rw [← hq,hq₀]
  ext i
  simp

end PolynomialResolution
end
end Foulkes.MarkedBinary.AffineCech
