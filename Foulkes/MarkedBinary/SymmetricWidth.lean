import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.Data.Finsupp.Weight

namespace Foulkes.MarkedBinary

open MvPolynomial AddMonoidAlgebra Finset
open scoped Classical

noncomputable section

variable {R : Type*} [CommRing R]

private theorem accumulate_first {n : ℕ} (hn : 0<n) (d : Fin n →₀ ℕ) :
    Fin.accumulate n n d ⟨0,hn⟩ = d.degree := by
  rw [Fin.accumulate_apply,Finsupp.degree_eq_sum]
  simp

/-- A symmetric polynomial whose exponent in each root is at most a has an
elementary-symmetric expression of ordinary total degree at most a. -/
theorem symmetric_esymm_degree {n a : ℕ} (p : MvPolynomial (Fin n) R) (hp : p.IsSymmetric)
    (hdeg : ∀ i, p.degreeOf i ≤ a) :
    ∃ q : MvPolynomial (Fin n) R, q.totalDegree ≤ a ∧
      aeval (fun i : Fin n => esymm (Fin n) R (i+1)) q = p := by
  obtain ⟨q,hq⟩ := (esymmAlgHom_fin_bijective R n).surjective ⟨p,hp⟩
  have heq : aeval (fun i : Fin n => esymm (Fin n) R (i+1)) q = p := by
    rw [← esymmAlgHom_apply,hq]
  refine ⟨q,?_ ,heq⟩
  by_cases hn : 0<n
  · by_cases hq0 : q=0
    · simp [hq0]
    let T (d : Fin n →₀ ℕ) := esymmAlgHomMonomial (Fin n) d (q.coeff d)
    let L (d : Fin n →₀ ℕ) := (T d).supDegree toLex
    obtain ⟨d,hd,hmax⟩ := Finset.exists_max_image q.support L (support_nonempty.mpr hq0)
    have hd' : q.coeff d ≠ 0 := mem_support_iff.mp hd
    have hL (e : Fin n →₀ ℕ) (he : e∈q.support) :
        ⇑(ofLex (L e)) = Fin.accumulate n n e :=
      supDegree_esymmAlgHomMonomial (mem_support_iff.mp he) e le_rfl
    have hstrict (e : Fin n →₀ ℕ) (he : e ∈ q.support) (hne : e≠d) : L e < L d := by
      refine (hmax e he).lt_of_ne (fun h => hne ?_)
      apply DFunLike.ext'
      apply Fin.accumulate_injective le_rfl
      rw [← hL e he,← hL d hd,h]
    have hsum : p = ∑ e ∈ q.support, T e := by
      rw [← heq]
      nth_rw 1 [← q.support_sum_monomial_coeff]
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro e _
      exact (esymmAlgHom_apply _).symm
    have hl := supDegree_leadingCoeff_sum_eq
      (D:=toLex) (f:=T) hd hstrict
    rw [← hsum] at hl
    have hlc : p.leadingCoeff toLex ≠ 0 := by
      rw [hl.2]
      exact (leadingCoeff_esymmAlgHomMonomial d le_rfl).trans_ne hd'
    have hm : ofLex (L d) ∈ p.support := by
      change ofLex ((T d).supDegree toLex) ∈ p.support
      rw [← hl.1]
      have he := supDegree_mem_support toLex.injective (leadingCoeff_ne_zero toLex.injective |>.mp hlc)
      have hi : Function.invFun (toLex : (Fin n →₀ ℕ) ≃ Lex (Fin n →₀ ℕ))
          (p.supDegree toLex) = ofLex (p.supDegree toLex) := by
        calc
          _ = Function.invFun (toLex : (Fin n →₀ ℕ) ≃ Lex (Fin n →₀ ℕ))
              (toLex (ofLex (p.supDegree toLex))) := by simp
          _ = _ := Function.leftInverse_invFun toLex.injective _
      change ofLex (supDegree (⇑toLex) p) ∈ p.coeff.support
      simpa only [hi] using he
    have hm0 := degreeOf_le_iff.mp (hdeg ⟨0,hn⟩) _ hm
    have hD (e : Fin n →₀ ℕ) (he : e ∈ q.support) : e.degree ≤ d.degree := by
      by_contra! hlt
      apply (hmax e he).not_gt
      refine ⟨⟨0,hn⟩, ?_, ?_⟩
      · intro j hj
        exact (Nat.not_lt_zero _ hj).elim
      · change (ofLex (L d)) ⟨0,hn⟩ < (ofLex (L e)) ⟨0,hn⟩
        rw [congrFun (hL d hd) ⟨0,hn⟩,congrFun (hL e he) ⟨0,hn⟩,
          accumulate_first hn,accumulate_first hn]
        exact hlt
    rw [totalDegree_eq]
    apply Finset.sup_le
    intro e he
    rw [Finsupp.card_toMultiset]
    have hm' := congrFun (hL d hd) ⟨0,hn⟩
    rw [accumulate_first hn] at hm'
    exact (hD e he).trans (hm'.symm ▸ hm0)
  · have hz : n=0 := by omega
    subst n
    have he (e : Fin 0 →₀ ℕ) : e=0 := Finsupp.ext fun i => Fin.elim0 i
    rw [totalDegree_eq]
    apply Finset.sup_le
    intro e _
    simp [he e]

end
end Foulkes.MarkedBinary
