import Foulkes.FrameCommonRowsPacking
import Foulkes.FrameInterpolation.BinarySplit

namespace Foulkes.FrameInterpolation

open MvPolynomial Finset
open scoped BigOperators Classical
noncomputable section

variable {K : Type*} [Field K]
variable {ι Y Z : Type*} [Fintype ι] [Fintype Y] [Fintype Z]

/-- A product of a specified number of linear factors, with a nonzero scalar. -/
def SplitFactors (n : ℕ) (P : MvPolynomial ι K) : Prop :=
  ∃ s : K, s ≠ 0 ∧ ∃ F : List (ι → K), F.length = n ∧
    P = C s * (F.map coordinateLinear).prod

theorem SplitFactors.mul {n m : ℕ} {P Q : MvPolynomial ι K}
    (hP : SplitFactors n P) (hQ : SplitFactors m Q) : SplitFactors (n+m) (P*Q) := by
  obtain ⟨s,hs,F,hF,rfl⟩ := hP
  obtain ⟨t,ht,G,hG,rfl⟩ := hQ
  refine ⟨s*t,mul_ne_zero hs ht,F++G,by simp [hF,hG],?_⟩
  rw [List.map_append,List.prod_append,map_mul]
  ring

theorem SplitFactors.smul {n : ℕ} {P : MvPolynomial ι K}
    (hP : SplitFactors n P) (t : K) (ht : t ≠ 0) : SplitFactors n (C t * P) := by
  obtain ⟨s,hs,F,hF,rfl⟩ := hP
  exact ⟨t*s,mul_ne_zero ht hs,F,hF,by rw [map_mul,mul_assoc]⟩

theorem SplitFactors.prod {J : Type*} (S : Finset J) (P : J → MvPolynomial ι K) (d : J → ℕ)
    (hP : ∀ j ∈ S, SplitFactors (d j) (P j)) :
    SplitFactors (∑ j ∈ S, d j) (∏ j ∈ S, P j) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1,one_ne_zero,[],by simp,by simp⟩
  | @insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact (hP j (mem_insert_self _ _)).mul (ih (fun k hk => hP k (mem_insert_of_mem hk)))

theorem coordinateLinear_single [DecidableEq ι] (j : ι) (r : K) :
    coordinateLinear (Pi.single j r) = C r * X j := by
  unfold coordinateLinear
  rw [Finset.sum_eq_single_of_mem j (mem_univ _)]
  · simp
  · intro k _ hk
    simp [Pi.single_eq_of_ne hk]

theorem splitFactors_X_pow (j : ι) (n : ℕ) : SplitFactors n (X j^n : MvPolynomial ι K) := by
  refine ⟨1,one_ne_zero,List.replicate n (Pi.single j 1),by simp,?_⟩
  simp [List.map_replicate,coordinateLinear_single]

theorem splitFactors_monomial (d : ι →₀ ℕ) : SplitFactors d.degree (monomial d (1 : K)) := by
  rw [monomial_eq, map_one, one_mul, Finsupp.prod, Finsupp.degree_apply]
  exact SplitFactors.prod d.support _ _ (fun j _ => splitFactors_X_pow j (d j))

theorem splitFactors_to_fin {n : ℕ} {P : MvPolynomial ι K} (h : SplitFactors n P) :
    ∃ s : K, s ≠ 0 ∧ ∃ f : Fin n → ι → K, P = C s * ∏ j, coordinateLinear (f j) := by
  obtain ⟨s,hs,F,hF,hP⟩ := h
  let f (i : Fin n) : ι → K := F.get (Fin.cast hF.symm i)
  refine ⟨s,hs,f,?_⟩
  rw [hP]
  congr 1
  rw [← Equiv.prod_comp (finCongr hF), ← List.prod_ofFn]
  have he : (fun i : Fin F.length => coordinateLinear (f ((finCongr hF) i))) =
      (fun i => coordinateLinear (F.get i)) := by
    funext i
    simp [f]
  rw [he, List.ofFn_comp', List.ofFn_get]

/-- The truncated-exponential binary factor embedded in the actual auxiliary
coordinate ring. -/
def auxiliaryBinaryFactor (m : Y → ℕ) (j : Y) : MvPolynomial (PackedAux Y Z) K :=
  aeval ![X (Sum.inr (some j)), X (Sum.inr none)]
    ((truncatedExponential K (m j)).homogenize (m j))

omit [Fintype Y] [Fintype Z] in
theorem packAux_auxiliaryBinaryFactor (m : Y → ℕ) (j : Y) :
    packAux (auxiliaryBinaryFactor (Z:=Z) (K:=K) m j) = C (weightFactor K m j) := by
  unfold auxiliaryBinaryFactor
  rw [weightFactor_eq_homogenize]
  let a : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (PackedAux Y Z) K :=
    aeval ![X (Sum.inr (some j)), X (Sum.inr none)]
  let b : MvPolynomial (Fin 2) K →ₐ[K] Polynomial (MvPolynomial Y K) :=
    aeval ![Polynomial.C (X j), Polynomial.X]
  have h : (packAux (K:=K)).comp a.toRingHom =
      (C : Polynomial (MvPolynomial Y K) →+* MvPolynomial Z _).comp b.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [a,b]
    · intro k
      fin_cases k <;> simp [a,b]
  exact DFunLike.congr_fun h _

private theorem truncatedExponential_ne_zero (n : ℕ) :
    truncatedExponential K n ≠ 0 := by
  have h : (truncatedExponential K n).coeff 0 = 1 := by
    unfold truncatedExponential
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single_of_mem 0 (mem_univ _)]
    · simp
    · intro j _ hj
      have hj' : (j : ℕ) ≠ 0 := fun h => hj (Fin.ext (by simpa using h))
      simp only [Polynomial.coeff_monomial, hj', ite_false]
  intro hz
  rw [hz, Polynomial.coeff_zero] at h
  exact zero_ne_one h

theorem splitFactors_auxiliaryBinaryFactor [IsAlgClosed K] (m : Y → ℕ) (j : Y) :
    SplitFactors (m j) (auxiliaryBinaryFactor (Z:=Z) (K:=K) m j) := by
  let P := truncatedExponential K (m j)
  let y : PackedAux Y Z := Sum.inr (some j)
  let v : PackedAux Y Z := Sum.inr none
  let e : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (PackedAux Y Z) K := aeval ![X y,X v]
  let L (r : K) : PackedAux Y Z → K := Pi.single y 1 - Pi.single v r
  have hL (r : K) : coordinateLinear (L r) = X y - C r * X v := by
    have h : coordinateLinear (Pi.single y 1 - Pi.single v r) =
        coordinateLinear (Pi.single y 1) - coordinateLinear (Pi.single v r) := by
      simp only [coordinateLinear, Pi.sub_apply, map_sub, sub_mul, sum_sub_distrib]
    dsimp only [L]
    rw [h,coordinateLinear_single,coordinateLinear_single,map_one,one_mul]
  let F := P.roots.toList.map L
  have hcard := (IsAlgClosed.splits P).natDegree_eq_card_roots
  have hsplit : SplitFactors P.natDegree
      ((P.roots.map (fun r => X y - C r * X v : K → MvPolynomial (PackedAux Y Z) K)).prod) := by
    refine ⟨1,one_ne_zero,F,by simp [F,← hcard],?_⟩
    simp only [F,map_one,one_mul,List.map_map,Function.comp_def,hL]
    rw [← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList]
  have hp := homogenize_eq_product_linearFactors P (truncatedExponential_natDegree_le (m j))
  have he := congrArg e hp
  have he0 : e (X 0) = X y := by simp [e]
  have he1 : e (X 1) = X v := by simp [e]
  have heC (z : K) : e (C z) = C z := by simp [e]
  change auxiliaryBinaryFactor (Z:=Z) (K:=K) m j = _ at he
  simp only [map_mul, heC, he0, he1, map_pow, map_multiset_prod, Multiset.map_map,
    Function.comp_def, map_sub] at he
  rw [he, ← mul_assoc]
  have hn : P.natDegree + (m j-P.natDegree) = m j :=
    Nat.add_sub_of_le (truncatedExponential_natDegree_le (m j))
  apply hn ▸ (hsplit.smul _ (Polynomial.leadingCoeff_ne_zero.mpr (truncatedExponential_ne_zero _))).mul
    (splitFactors_X_pow v _)

end
end Foulkes.FrameInterpolation
