import Foulkes.Parts.TranslationSingletonPower

namespace Foulkes.FixedScale.Parts

open scoped BigOperators Classical
open Finset MvPolynomial

noncomputable section

variable {a t : ℕ}

def singletonVariableIdeal (ha : 0 < a) : Ideal (TranslationPolynomial a t) :=
  Ideal.span (X '' Set.range (translationSingletonEmbedding ha))

theorem singletonPowerGenerators_eq_pow (ha : 0 < a) (k : ℕ) :
    (exponentIdeal (singletonPowerGenerators ha k) : Ideal (TranslationPolynomial a t)) =
      singletonVariableIdeal ha ^ k := by
  let e := translationSingletonEmbedding (t := t) ha
  have hJ : singletonVariableIdeal ha = Ideal.map (rename e) (idealOfVars (Fin t) ℂ) := by
    rw [singletonVariableIdeal,idealOfVars,Ideal.map_span]
    congr 1
    ext p
    constructor
    · rintro ⟨_,⟨i,rfl⟩,rfl⟩
      exact ⟨X i,⟨i,rfl⟩,rename_X e i⟩
    · rintro ⟨_,⟨i,rfl⟩,rfl⟩
      exact ⟨e i,⟨i,rfl⟩,(rename_X e i).symm⟩
  rw [hJ,← Ideal.map_pow,MvPolynomial.pow_idealOfVars_eq_span,Ideal.map_span,exponentIdeal]
  congr 1
  ext p
  constructor
  · rintro ⟨_,⟨m,hm,rfl⟩,rfl⟩
    let u : Fin t →₀ ℕ := Finsupp.equivFunOnFinite.symm m
    have hu : u.degree = k := by rw [Finsupp.degree_eq_sum]; exact hm
    refine ⟨monomial u 1,⟨u,hu,rfl⟩,?_⟩
    rw [rename_monomial,extendPowerExponent,Finsupp.embDomain_eq_mapDomain]
  · rintro ⟨_,⟨u,hu,rfl⟩,rfl⟩
    have hm : (∑ i : Fin t, u i) = k := by rwa [← Finsupp.degree_eq_sum]
    refine ⟨extendPowerExponent e u,⟨u,hm,rfl⟩,?_⟩
    rw [rename_monomial,extendPowerExponent,Finsupp.embDomain_eq_mapDomain]
    have he : Finsupp.equivFunOnFinite.symm (fun i => u i) = u := Finsupp.ext fun _ => rfl
    rw [he]

private theorem exists_subcount_of_le_sum (b : Fin t → ℕ) (k : ℕ) (h : k ≤ ∑ i, b i) :
    ∃ f : Fin t → ℕ, (∑ i, f i) = k ∧ ∀ i, f i ≤ b i := by
  induction t generalizing k with
  | zero =>
    have hk : k = 0 := Nat.eq_zero_of_le_zero (by simpa using h)
    subst k
    exact ⟨0,by simp,fun i => i.elim0⟩
  | succ t ih =>
    let c := min k (b 0)
    have hc : k - c ≤ ∑ i : Fin t, b i.succ := by
      rw [Fin.sum_univ_succ] at h
      dsimp only [c]
      omega
    obtain ⟨f,hf,hfb⟩ := ih (fun i => b i.succ) (k - c) hc
    refine ⟨Fin.cons c f,?_,?_⟩
    · rw [Fin.sum_univ_succ,Fin.cons_zero]
      simp only [Fin.cons_succ,hf]
      exact Nat.add_sub_of_le (min_le_left _ _)
    · intro i
      cases i using Fin.cases with
      | zero => exact min_le_right _ _
      | succ j => exact hfb j

private theorem extendPowerExponent_le {σ : Type*} (e : Fin t ↪ σ) (m : Fin t → ℕ) (b : σ →₀ ℕ) :
    extendPowerExponent e m ≤ b ↔ ∀ i, m i ≤ b (e i) := by
  constructor
  · intro h i
    have he := Finsupp.le_def.1 h (e i)
    simpa [extendPowerExponent] using he
  · intro h
    apply Finsupp.le_def.2
    intro i
    by_cases hi : i ∈ Set.range e
    · obtain ⟨j,rfl⟩ := hi
      simpa [extendPowerExponent] using h j
    · rw [extendPowerExponent,Finsupp.embDomain_of_notMem_range e _ i hi]
      exact Nat.zero_le _

theorem singletonPowerGenerators_dom_iff (ha : 0 < a) (k : ℕ) (b : TranslationAlphabet a t →₀ ℕ) :
    (∃ m ∈ singletonPowerGenerators ha k, m ≤ b) ↔
      k ≤ ∑ i : Fin t, b (translationSingleLetter a i ha) := by
  let e := translationSingletonEmbedding (t := t) ha
  constructor
  · rintro ⟨_,⟨m,hm,rfl⟩,hle⟩
    calc
      k = ∑ i, m i := hm.symm
      _ ≤ _ := sum_le_sum (fun i _ => (extendPowerExponent_le e m b).1 hle i)
  · intro h
    obtain ⟨m,hm,hmb⟩ := exists_subcount_of_le_sum (fun i => b (e i)) k h
    exact ⟨extendPowerExponent e m,⟨m,hm,rfl⟩,(extendPowerExponent_le e m b).2 hmb⟩

theorem mem_singletonVariableIdeal_pow (ha : 0 < a) (k : ℕ) (p : TranslationPolynomial a t) :
    p ∈ singletonVariableIdeal ha ^ k ↔
      ∀ b ∈ p.support, k ≤ ∑ i : Fin t, b (translationSingleLetter a i ha) := by
  rw [← singletonPowerGenerators_eq_pow,mem_exponentIdeal]
  exact forall₂_congr (fun b _ => singletonPowerGenerators_dom_iff ha k b)

end
end Foulkes.FixedScale.Parts
