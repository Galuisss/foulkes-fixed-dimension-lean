import Foulkes.Parts.TrimSize

namespace Foulkes.FixedScale.Parts

open scoped BigOperators Classical
open Finset MvPolynomial Foulkes.Finite Foulkes.TailStability

noncomputable section

abbrev NonsingletonAlphabet (t B : ℕ) := Σ k : Fin (B - 1), InnerWeights t (k.val + 2)

theorem nonsingleton_degree {t B : ℕ} (m : NonsingletonAlphabet t B) :
    (stripExponent m.2.val).degree = m.1.val + 2 := by
  simp only [Finsupp.degree_eq_sum, stripExponent_apply]
  exact (mem_piAntidiag.1 m.2.property).1

def nonsingletonIndex {t B : ℕ} : NonsingletonAlphabet t B ≃ PartIndex t 2 B :=
  Equiv.ofBijective (fun m => ⟨stripExponent m.2.val, by
    have h := m.1.isLt
    rw [nonsingleton_degree]; omega⟩) (by
      constructor
      · rintro ⟨k,e⟩ ⟨l,f⟩ h
        have he : (stripExponent e.val).degree = (stripExponent f.val).degree :=
          congrArg (fun m : PartIndex _ _ _ => m.val.degree) h
        rw [nonsingleton_degree (⟨k,e⟩ : NonsingletonAlphabet t B),
          nonsingleton_degree (⟨l,f⟩ : NonsingletonAlphabet t B)] at he
        have hk : k = l := Fin.ext (Nat.add_right_cancel he)
        subst l
        have hev : e = f := Subtype.ext (stripExponent_inj.1 (congrArg Subtype.val h))
        rw [hev]
      · intro e
        let k : Fin (B - 1) := ⟨e.val.degree - 2, by have := e.property; omega⟩
        have hk : k.val + 2 = e.val.degree := Nat.sub_add_cancel e.property.1
        refine ⟨⟨k,⟨(e.val : Fin t → ℕ), mem_piAntidiag.2 ⟨?_,by simp⟩⟩⟩, ?_⟩
        · rw [hk,Finsupp.degree_eq_sum]
        · apply Subtype.ext
          ext i
          exact stripExponent_apply _ _)

theorem nonSingletons_eq_completeSeries (t B : ℕ) : nonSingletons t B =
    completeSeries (fun m : PartIndex t 2 B => (monomial m.val 1 : P t)) := by
  have he : nonSingletons t B = completeSeries (fun m : NonsingletonAlphabet t B =>
      innerWeight t (m.1.val + 2) m.2) := by
    unfold nonSingletons completeSeries
    rw [Fintype.prod_sigma, ← Fin.prod_univ_eq_prod_range (fun j => shell t (j + 2)) (B - 1)]
    rfl
  rw [he, completeSeries, completeSeries]
  exact Fintype.prod_equiv (nonsingletonIndex (t := t) (B := B)) _ _ (fun _ => rfl)

theorem E_eq_completePrefix (t B : ℕ) :
    E t B = completePrefix B (fun m : PartIndex t 2 B => (monomial m.val 1 : P t)) := by
  rw [E, nonSingletons_eq_completeSeries, completePrefix]
  rfl

theorem E_agree_ordinaryPartProduct (t B : ℕ) :
    AgreeThrough Finsupp.degree B (E t B) (ordinaryPartProduct t B B) := by
  rw [E_eq_completePrefix, ordinaryPartProduct]
  exact completePrefix_agree_geomProduct _ _ _ (fun m =>
    (MinGrade.monomial _ _ _).of_le ((by decide : 1 ≤ 2).trans m.property.1))

private theorem radialRegrade_completePrefix {A : Type*} [Fintype A] {t : ℕ}
    (u : A → P (t + 1)) (N : ℕ) : radialRegrade t (completePrefix N u) =
      completePrefix N (fun a => radialRegrade t (u a)) := by
  unfold completePrefix
  rw [map_sum]
  exact sum_congr rfl (fun n _ => completeWeight_map (radialRegrade t).toRingHom u n)

theorem radialRegrade_E_agree_ordinaryPartProduct (t B : ℕ) :
    AgreeThrough (radialGrade t) B (radialRegrade t (E (t + 1) B))
      (radialRegrade t (ordinaryPartProduct (t + 1) B B)) := by
  rw [E_eq_completePrefix, radialRegrade_completePrefix]
  simp only [ordinaryPartProduct, geomPrefix, map_prod, map_sum, map_pow]
  exact completePrefix_agree_geomProduct _ _ _ (fun m => by
    rw [radialRegrade_monomial]
    exact (MinGrade.monomial _ _ _).of_le ((by decide : 1 ≤ 2).trans m.property.1))

private theorem nonemptyParts_eq_index (t d : ℕ) : nonemptyParts (t + 1) d =
    completeSeries (fun m : PartIndex (t + 1) 1 d => (monomial m.val 1 : P (t + 1))) := by
  rw [nonemptyParts_eq_completeSeries, completeSeries, completeSeries]
  exact Fintype.prod_equiv (nonemptyAlphabetEquiv (t := t) (a := d)) _ _ (fun _ => rfl)

theorem firstRowPlethysm_completePrefix (t d n : ℕ) : firstRowPlethysm (t + 1) d n =
    completePrefix n (fun m : PartIndex (t + 1) 1 d => (monomial m.val 1 : P (t + 1))) := by
  have he : series (t + 1) d = nonemptyParts (t + 1) d * weightGeom 1 := by
    rw [series, prod_range_succ', shell_zero]
    rfl
  rw [← series_coeff, he, PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    nonemptyParts_eq_index, completePrefix]
  simp only [coeff_weightGeom, one_pow, mul_one]
  rfl

end
end Foulkes.FixedScale.Parts
