import Foulkes.MarkedBinary.Direction
import Foulkes.MarkedBinary.Euler
import Mathlib.Algebra.MvPolynomial.Funext

namespace Foulkes.MarkedBinary

open MvPolynomial Finset
open scoped BigOperators Classical
noncomputable section

/-- Bihomogeneous coordinates of the product factors and their marker coefficients. -/
abbrev FactorVariable (b q : ℕ) := (Fin b × Fin 2) ⊕ (Fin b × Fin q)
abbrev FactorPolynomial (b q : ℕ) := MvPolynomial (FactorVariable b q) ℂ

def binaryMonomial (n k : ℕ) : Binary := X (0 : Fin 2)^(n-k) * X (1 : Fin 2)^k

theorem binaryMonomial_homogeneous {n k : ℕ} (hk : k ≤ n) :
    (binaryMonomial n k).IsHomogeneous n := by
  have h := ((isHomogeneous_X ℂ (0 : Fin 2)).pow (n-k)).mul
    ((isHomogeneous_X ℂ (1 : Fin 2)).pow k)
  simpa [binaryMonomial, Nat.sub_add_cancel hk] using h

theorem linear_zero_of_binaryMonomials {W : Type*} [AddCommGroup W] [Module ℂ W]
    (G : Binary →ₗ[ℂ] W) (n : ℕ) (hG : ∀ k ≤ n, G (binaryMonomial n k) = 0)
    (S : Binary) (hS : S.IsHomogeneous n) : G S = 0 := by
  rw [← S.support_sum_monomial_coeff, map_sum]
  apply Finset.sum_eq_zero
  intro d hd
  have hw := hS (mem_support_iff.mp hd)
  change Finsupp.weight (fun _ : Fin 2 => 1) d = n at hw
  simp only [Finsupp.weight_eq_sum, smul_eq_mul, mul_one, Fin.sum_univ_two] at hw
  rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two,
    show d 0 = n-d 1 by omega]
  change G (C (S.coeff d) * binaryMonomial n (d 1)) = 0
  rw [C_mul', map_smul, hG _ (by omega), smul_zero]

/-- Weight one on all factor occurrences of a fixed marker. -/
def markerWeight {b q : ℕ} (h : Fin q) : FactorVariable b q → ℕ :=
  Sum.elim (fun _ => 0) (fun p => if p.2=h then 1 else 0)

private theorem marker_euler {b q : ℕ} (h : Fin q) (F : FactorPolynomial b q)
    (hom : F.IsWeightedHomogeneous (markerWeight h) 1) :
    ∑ i, X (Sum.inr (i,h)) * pderiv (Sum.inr (i,h)) F = F := by
  have hh := hom.sum_weight_X_mul_pderiv
  simp only [markerWeight, Fintype.sum_sum_type, Fintype.sum_prod_type, Sum.elim_inr,
    Sum.elim_inl, zero_smul, sum_const_zero, zero_add, one_smul, ite_smul, sum_ite_eq',
    mem_univ, ite_true] at hh
  exact hh

/-- The derivative in the binary direction with coefficients in the factor ring. -/
def directionEvaluation {b q : ℕ} (i : Fin b)
    (D : Binary →ₗ[ℂ] FactorPolynomial b q) (S : Binary) : FactorPolynomial b q :=
  ∑ k, X (Sum.inl (i,k)) * D (X k * S)

def markedDerivative {b q : ℕ} (i : Fin b) (h : Fin q)
    (G : Binary →ₗ[ℂ] FactorPolynomial b q) : Binary →ₗ[ℂ] FactorPolynomial b q :=
  (pderiv (Sum.inr (i,h))).toLinearMap.comp G

/-- A proper marker set with zero derivatives for the larger sets also has
zero derivative itself. The degree bound is needed only in one direction
coordinate of each factor. -/
theorem proper_marker_gradient_zero {b q n m : ℕ} (hm : m < n) (h : Fin q)
    (G : Binary →ₗ[ℂ] FactorPolynomial b q)
    (hom : ∀ S, S.IsHomogeneous n → (G S).IsWeightedHomogeneous (markerWeight h) 1)
    (low : ∀ i k, k ≤ n →
      (markedDerivative i h G (binaryMonomial n k)).degreeOf (Sum.inl (i,1)) ≤ m)
    (ann : ∀ i S, S.IsHomogeneous (n-1) → directionEvaluation i (markedDerivative i h G) S = 0)
    (S : Binary) (hS : S.IsHomogeneous n) : G S = 0 := by
  have zero (i : Fin b) (k : ℕ) (hk : k ≤ n) :
      markedDerivative i h G (binaryMonomial n k) = 0 := by
    let L (k : ℕ) := markedDerivative i h G (binaryMonomial n k)
    apply low_degree_multivariate_functional_zero hm (Sum.inl (i,(0:Fin 2)))
      (Sum.inl (i,(1:Fin 2))) (by simp) L (low i) _ k hk
    intro j hj
    have he := ann i (binaryMonomial (n-1) j) (binaryMonomial_homogeneous (by omega))
    have hu : X (0 : Fin 2) * binaryMonomial (n-1) j = binaryMonomial n j := by
      unfold binaryMonomial
      rw [← mul_assoc, ← pow_succ',show n-1-j+1=n-j by omega]
    have hv : X (1 : Fin 2) * binaryMonomial (n-1) j = binaryMonomial n (j+1) := by
      unfold binaryMonomial
      rw [mul_left_comm, ← pow_succ', show n-1-j=n-(j+1) by omega]
    simpa only [directionEvaluation, Fin.sum_univ_two, hu, hv, L] using he
  have hz (i : Fin b) : pderiv (Sum.inr (i,h)) (G S) = 0 :=
    linear_zero_of_binaryMonomials _ n (zero i) S hS
  rw [← marker_euler h (G S) (hom S hS)]
  simp [hz]

private theorem eval_directionEvaluation {b q : ℕ} (y : FactorVariable b q → ℂ) (i : Fin b)
    (D : Binary →ₗ[ℂ] FactorPolynomial b q) (S : Binary) :
    eval y (directionEvaluation i D S) = ∑ k, y (Sum.inl (i,k)) * eval y (D (X k * S)) := by
  simp [directionEvaluation]

/-- A polynomial family of derivatives at split products, indexed by the
squarefree marker set in the direction argument. The equations record the
mixed derivative of the restriction to one factor, and the infinitesimal
shears moving a binary coordinate into a marker. -/
structure GradientEquations (a b q : ℕ) (G : Finset (Fin q) → Binary →ₗ[ℂ] FactorPolynomial b q) : Prop where
  marker_homogeneous : ∀ J h, h ∉ J → ∀ S, S.IsHomogeneous (b-J.card) →
    (G J S).IsWeightedHomogeneous (markerWeight h) 1
  low_degree : ∀ J h, h ∉ J → ∀ i k, k ≤ b-J.card →
    (markedDerivative i h (G J) (binaryMonomial (b-J.card) k)).degreeOf (Sum.inl (i,1)) ≤ a-2
  polar : ∀ J h, h ∉ J →
    (∀ k, k ∉ J → k ≠ h → ∀ S, S.IsHomogeneous (b-(J.card+1)) → G (insert k J) S = 0) →
    ∀ i S, S.IsHomogeneous (b-(J.card+1)) →
    directionEvaluation i (markedDerivative i h (G J)) S + G (insert h J) S = 0
  shear : ∀ h k T, T.IsHomogeneous (b-q+1) →
    (∑ i, X (Sum.inl (i,k)) * markedDerivative i h (G (univ.erase h)) T) +
      G univ (pderiv k T) = 0

/-- The recursive gradient argument at any number of markers at least three.
It includes the maximal proper-marker descent and the full-marker Euler
contradiction in the polynomial ring with independent factor coordinates. -/
theorem gradient_zero {a b q : ℕ} (hdepth : a+q ≤ b) (hq : 3 ≤ q)
    (G : Finset (Fin q) → Binary →ₗ[ℂ] FactorPolynomial b q)
    (eq : GradientEquations a b q G) :
    ∀ J S, S.IsHomogeneous (b-J.card) → G J S = 0 := by
  have all : ∀ S, S.IsHomogeneous (b-q) → G univ S = 0 := by
    intro S hS
    let h : Fin q := ⟨0,by omega⟩
    let I := (univ : Finset (Fin q)).erase h
    have hc : I.card + 1 = q := by
      simp only [I, card_erase_of_mem (mem_univ h), card_univ, Fintype.card_fin]
      omega
    have hn : h ∉ I := by simp [I]
    have hI : insert h I = univ := by simp [I]
    apply MvPolynomial.funext
    intro y
    let ev : FactorPolynomial b q →ₗ[ℂ] ℂ := (aeval y).toLinearMap
    let x (i : Fin b) (k : Fin 2) := y (Sum.inl (i,k))
    let G' := ev.comp (G univ)
    let D (i : Fin b) := ev.comp (markedDerivative i h (G I))
    change G' S = 0
    apply top_marker_euler_zero hq (by omega) x G' D _ _ S hS
    · intro i U hU
      have hextra (k : Fin q) (hk : k ∉ I) (hne : k ≠ h) : False :=
        hk (mem_erase.mpr ⟨hne,mem_univ k⟩)
      have hp := eq.polar I h hn (fun k hk hne => (hextra k hk hne).elim) i U (by rwa [hc])
      rw [hI] at hp
      have he := congrArg (eval y) hp
      simp only [map_add, map_zero, eval_directionEvaluation] at he
      rw [binaryLinear, sum_mul, map_sum]
      simp only [C_mul', smul_mul_assoc, map_smul, smul_eq_mul]
      change (∑ k, y (Sum.inl (i,k)) * eval y (markedDerivative i h (G I) (X k * U))) =
        -eval y (G univ U)
      linear_combination he
    · intro k T hT
      have hp := congrArg (eval y) (eq.shear h k T hT)
      simp only [map_add,map_sum,map_mul,eval_X,map_zero] at hp
      exact hp
  by_contra! no
  obtain ⟨J,S,hS,hn⟩ := no
  let A := ((univ : Finset (Fin q)).powerset).filter
    fun J => ∃ S : Binary, S.IsHomogeneous (b-J.card) ∧ G J S ≠ 0
  have hnA : A.Nonempty := ⟨J, by simp [A]; exact ⟨S,hS,hn⟩⟩
  obtain ⟨K,hK,hmax⟩ := Finset.exists_mem_eq_sup A hnA Finset.card
  obtain ⟨U,hU,hnu⟩ : ∃ U : Binary, U.IsHomogeneous (b-K.card) ∧ G K U ≠ 0 :=
    (Finset.mem_filter.mp hK).2
  have hproper : K ≠ (univ : Finset (Fin q)) := by
    rintro rfl
    exact hnu (all U (by simpa using hU))
  obtain ⟨h,hno⟩ : ∃ h : Fin q, h ∉ K := by
    by_contra! hall
    exact hproper (Finset.eq_univ_of_forall hall)
  have hKsize : K.card < q := by
    simpa using Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _,hproper⟩)
  have hlarge (k : Fin q) (hk : k ∉ K) (T : Binary)
      (hT : T.IsHomogeneous (b-(K.card+1))) : G (insert k K) T = 0 := by
    by_contra! hn
    have hi : insert k K ∈ A := by
      simp [A]
      exact ⟨T,by simpa [card_insert_of_notMem hk] using hT,hn⟩
    have hl : (insert k K).card ≤ A.sup Finset.card := le_sup (f := Finset.card) hi
    rw [card_insert_of_notMem hk, hmax] at hl
    omega
  apply hnu
  apply proper_marker_gradient_zero (n := b-K.card) (m := a-2) (by omega) h (G K)
    (eq.marker_homogeneous K h hno) (eq.low_degree K h hno) _ U hU
  intro i T hT
  have hT' : T.IsHomogeneous (b-(K.card+1)) := by rwa [Nat.sub_sub] at hT
  simpa only [hlarge h hno T hT', add_zero] using
    eq.polar K h hno (fun k hk _ => hlarge k hk) i T hT'

end
end Foulkes.MarkedBinary
