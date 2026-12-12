import Foulkes.MarkedBinary.BinarySplit

namespace Foulkes.MarkedBinary

open MvPolynomial Finset
open scoped BigOperators Classical
noncomputable section

/-- Evaluation of the symbolic split coefficients at an arbitrary factor array. -/
theorem formalCoefficients_eval {b q : ℕ} (z : FactorVariable b q → ℂ) (d : FormIndex q) :
    eval z (formalCoefficients b q d) =
      (∏ i : Fin b, ∑ j : FormLetter q, C (z (factorOccurrence i j)) * X j).coeff d := by
  change (eval z) (formalSplit.coeff d) = _
  rw [← coeff_map]
  simp only [formalSplit,map_prod,map_sum,map_mul,map_C,map_X,eval_X]

/-- Binary products detect coefficient equations with no marked letters. -/
theorem zero_marker_detection (a b : ℕ) (hab : a ≤ b) : SquarefreeDetection 0 a b := by
  intro F hom formDegree _ split
  by_cases ha : a=0
  · exact constant_equation_zero F (ha ▸ hom) split
  have hb : 0 < b := by omega
  let E : FormLetter 0 ≃ Fin 2 := Equiv.sumEmpty (Fin 2) (Fin 0)
  apply MvPolynomial.funext
  intro y
  let A : MvPolynomial (FormLetter 0) ℂ := ∑ d ∈ F.vars, monomial d (y d)
  have hA : A.IsHomogeneous b := IsHomogeneous.sum _ _ _ fun d hd =>
    isHomogeneous_monomial _ (formDegree d hd)
  let B : Binary := rename E A
  obtain ⟨v,hv⟩ := exists_binary_split hb B hA.rename_isHomogeneous
  have hv' : A = ∏ i, rename E.symm (binaryLinear (v i)) := by
    have he := congrArg (rename E.symm) hv
    rw [map_prod] at he
    have hh : rename E.symm B = A := by
      rw [show B = rename E A from rfl, rename_rename]
      have hE : E.symm ∘ E = id := funext E.symm_apply_apply
      rw [hE,rename_id, AlgHom.id_apply]
    simpa only [hh] using he
  let z : FactorVariable b 0 → ℂ := Sum.elim (fun p => v p.1 p.2) (fun p => Fin.elim0 p.2)
  have hpoint (d : FormIndex 0) : eval z (formalCoefficients b 0 d) = A.coeff d := by
    rw [formalCoefficients_eval,hv']
    apply congrArg (fun P : MvPolynomial (FormLetter 0) ℂ => P.coeff d)
    apply Finset.prod_congr rfl
    intro i _
    simp [binaryLinear, Fintype.sum_sum_type, factorOccurrence, z, E]
  have hsplit := congrArg (eval z) split
  have he : (eval z).comp (aeval (formalCoefficients b 0)).toRingHom =
      eval (fun d => A.coeff d) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp
    · intro d
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X,eval_X,hpoint]
  change ((eval z).comp (aeval (formalCoefficients b 0)).toRingHom) F = 0 at hsplit
  rw [he] at hsplit
  rw [map_zero, ← hsplit]
  apply eval₂Hom_congr' rfl _ rfl
  intro d hd _
  dsimp [A]
  rw [coeff_sum, Finset.sum_eq_single_of_mem d hd]
  · simp
  · intro j _ hj
    simp [coeff_monomial, hj]

end
end Foulkes.MarkedBinary
