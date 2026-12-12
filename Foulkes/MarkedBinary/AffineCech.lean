import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Tactic

namespace Foulkes.MarkedBinary.AffineCech

open Finset
open scoped BigOperators Classical

variable {V M : Type*} [AddCommGroup M]

/-- A cochain on tuples of chart indices. The degree-zero tuple is the
augmentation. -/
def differential {n : ℕ} (f : (Fin n → V) → M) (t : Fin (n+1) → V) : M :=
  ∑ i : Fin (n+1), ((-1 : ℤ)^i.val) • f (t ∘ i.succAbove)

/-- Prepending one chart gives a contraction on any coefficient which can
be localized at that chart without changing whether it is defined. -/
theorem differential_prepend {n : ℕ} (v : V) (f : (Fin (n+1) → V) → M)
    (t : Fin (n+1) → V) :
    differential f (Fin.cons v t) + differential (fun u => f (Fin.cons v u)) t = f t := by
  rw [differential,Fin.sum_univ_succ]
  simp only [Fin.val_zero,pow_zero,one_smul,Fin.succAbove_zero,Fin.cons_comp_succ,
    Fin.val_succ,Fin.cons_comp_succ_succAbove,pow_succ]
  have hsign (i : Fin (n+1)) :
      ((-1 : ℤ)^i.val * -1) • f (Fin.cons v (i.removeNth t)) =
        -(((-1 : ℤ)^i.val) • f (Fin.cons v (i.removeNth t))) := by
    simp
  simp only [hsign, Finset.sum_neg_distrib]
  unfold differential
  have he : (∑ i : Fin (n+1), ((-1 : ℤ)^i.val) • f (Fin.cons v (i.removeNth t))) =
      ∑ i : Fin (n+1), ((-1 : ℤ)^i.val) • f (Fin.cons v (t ∘ i.succAbove)) := rfl
  rw [he]
  abel

/-- Deleting two chart indices in the opposite order changes the sign. -/
theorem differential_squared {n : ℕ} (f : (Fin n → V) → M) :
    differential (differential f) = 0 := by
  funext t
  change differential (differential f) t = 0
  simp only [differential,smul_sum,smul_smul]
  rw [Finset.sum_comm, ← Finset.sum_product', Finset.univ_product_univ]
  let P := Fin (n+1) × Fin (n+2)
  let S : Finset P := {ij | (ij.2:ℕ) ≤ (ij.1:ℕ)}
  rw [← Finset.sum_add_sum_compl S, ← eq_neg_iff_add_eq_zero, ← Finset.sum_neg_distrib]
  let φ : ∀ ij : P, ij ∈ S → P := fun ij hij =>
    (Fin.castLT ij.2 (lt_of_le_of_lt (Finset.mem_filter.mp hij).2 ij.1.isLt),ij.1.succ)
  apply Finset.sum_bij φ
  · intro ij hij
    simp_rw [S,φ,Finset.compl_filter,Finset.mem_filter_univ,Fin.val_castLT,Fin.val_succ] at hij ⊢
    omega
  · rintro ⟨i,j⟩ hij ⟨i',j'⟩ hij' he
    rw [Prod.mk_inj]
    exact ⟨by simpa [φ] using! congrArg Prod.snd he,
      by simpa [φ,Fin.castSucc_castLT] using! congrArg (Fin.castSucc ∘ Prod.fst) he⟩
  · rintro ⟨i,j⟩ hij
    have hlt : (i:ℕ) < (j:ℕ) := by
      simpa [S,Finset.compl_filter] using hij
    have hj : j ≠ 0 := by intro hz; subst j; simp at hlt
    refine ⟨(j.pred hj,i.castSucc),?_,?_⟩
    · simpa [S] using Nat.le_sub_one_of_lt hlt
    · simp only [φ,Fin.castLT_castSucc,Fin.succ_pred]
  · rintro ⟨i,j⟩ hij
    have hle : (j:ℕ) ≤ (i:ℕ) := (Finset.mem_filter.mp hij).2
    have he1 : j.succAbove i = i.succ := Fin.succAbove_of_le_castSucc j i hle
    have he2 : i.predAbove j = (φ (i,j) hij).1 := by
      rw [Fin.predAbove_of_le_castSucc _ _ hle]
      rfl
    simp only [← neg_smul]
    congr 1
    · simp only [φ,Fin.val_succ,Fin.val_castLT,pow_succ,mul_neg,neg_mul,neg_neg]
      ring
    · change f (i.removeNth (j.removeNth t)) =
        f ((φ (i,j) hij).1.removeNth ((φ (i,j) hij).2.removeNth t))
      rw [Fin.removeNth_removeNth_eq_swap,he1,he2]

theorem differential_map {n : ℕ} {N : Type*} [AddCommGroup N]
    (L : M →+ N) (f : (Fin n → V) → M) (t : Fin (n+1) → V) :
    L (differential f t) = differential (L ∘ f) t := by
  simp only [differential,map_sum,map_zsmul,Function.comp_apply]

variable [Fintype V]

/-- Laurent monomials are indexed by integral exponent vectors. -/
abbrev Laurent (V M : Type*) [Zero M] := (V → ℤ) →₀ M

/-- A coefficient can occur on a chart intersection precisely when all its
negative exponents are supported on the indices of that intersection. -/
def Admissible {n : ℕ} (t : Fin n → V) (e : V → ℤ) : Prop :=
  ∀ i : V, e i < 0 → i ∈ Set.range t

/-- Cochains with exactly the Laurent-monomial support imposed by the chart
localizations. -/
def IsLocal {n : ℕ} (f : (Fin n → V) → Laurent V M) : Prop :=
  ∀ t e, ¬ Admissible t e → f t e = 0

/-- Fixed weight pieces are compatible with the contraction. -/
def HasDegree {n : ℕ} (f : (Fin n → V) → Laurent V M) (d : ℤ) : Prop :=
  ∀ t e, (∑ i, e i) ≠ d → f t e = 0

omit [Fintype V] in
private theorem prepend_admissible {n : ℕ} {t : Fin n → V} {e : V → ℤ}
    {v : V} (hv : 0 ≤ e v) (h : Admissible (Fin.cons v t) e) : Admissible t e := by
  intro i hi
  obtain ⟨j, hj⟩ := h i hi
  refine Fin.cases ?_ (fun k hk => ⟨k,hk⟩) j hj
  intro he
  have hv' : v=i := he
  rw [← hv'] at hi
  exact (not_lt_of_ge hv hi).elim

private theorem admissible_has_nonnegative {n : ℕ} (hn : n < Fintype.card V)
    {t : Fin n → V} {e : V → ℤ} (ht : Admissible t e) :
    ∃ v, 0 ≤ e v := by
  by_contra! h
  have surj : Function.Surjective t := fun v => ht v (h v)
  have hc := Fintype.card_le_of_surjective t surj
  simp only [Fintype.card_fin] at hc
  omega

private noncomputable def chosenVertex (e : V → ℤ) : Option V :=
  if h : ∃ v, 0 ≤ e v then some (Classical.choose h) else none

private theorem chosenVertex_of_nonnegative {e : V → ℤ} (h : ∃ v, 0 ≤ e v) :
    ∃ v, chosenVertex e = some v ∧ 0 ≤ e v := by
  exact ⟨Classical.choose h,by simp [chosenVertex,h], Classical.choose_spec h⟩

/-- Coefficientwise contraction. The sum over chart indices keeps the
resulting Laurent polynomial finitely supported. -/
noncomputable def primitive {n : ℕ} (f : (Fin (n+1) → V) → Laurent V M) (t : Fin n → V) :
    Laurent V M :=
  ∑ v : V, (f (Fin.cons v t)).filter (fun e => chosenVertex e = some v)

private theorem primitive_coeff_of_some {n : ℕ} (f : (Fin (n+1) → V) → Laurent V M)
    (t : Fin n → V) (e : V → ℤ) (v : V) (hv : chosenVertex e = some v) :
    primitive f t e = f (Fin.cons v t) e := by
  simp [primitive,Finsupp.finsetSum_apply,Finsupp.filter_apply,hv]

private theorem primitive_coeff_of_none {n : ℕ} (f : (Fin (n+1) → V) → Laurent V M)
    (t : Fin n → V) (e : V → ℤ) (hv : chosenVertex e = none) :
    primitive f t e = 0 := by
  simp [primitive,Finsupp.finsetSum_apply,hv]

theorem primitive_isLocal {n : ℕ} (f : (Fin (n+1) → V) → Laurent V M) (hf : IsLocal f) :
    IsLocal (primitive f) := by
  intro t e ht
  by_cases he : ∃ v, 0 ≤ e v
  · obtain ⟨v,hv,hv'⟩ := chosenVertex_of_nonnegative he
    rw [primitive_coeff_of_some f t e v hv]
    exact hf _ _ (fun hh => ht (prepend_admissible hv' hh))
  · exact primitive_coeff_of_none f t e (by simp [chosenVertex,he])

theorem primitive_hasDegree {n : ℕ} (f : (Fin (n+1) → V) → Laurent V M) (d : ℤ)
    (hf : HasDegree f d) : HasDegree (primitive f) d := by
  intro t e he
  cases hv : chosenVertex e with
  | none => exact primitive_coeff_of_none f t e hv
  | some v => rw [primitive_coeff_of_some f t e v hv]; exact hf _ _ he

omit [Fintype V] in
private theorem differential_coeff {n : ℕ} (f : (Fin n → V) → Laurent V M)
    (t : Fin (n+1) → V) (e : V → ℤ) :
    differential f t e = differential (fun s => f s e) t := by
  simp only [differential,Finsupp.finsetSum_apply,Finsupp.smul_apply]

/-- Intermediate-degree Čech exactness of the coordinate cover, at every
homogeneous degree. The primitive preserves the degree of every coefficient. -/
theorem exists_primitive {n : ℕ} (hn : n+1 < Fintype.card V)
    (f : (Fin (n+1) → V) → Laurent V M) (hf : IsLocal f)
    (closed : differential f = 0) :
    ∃ g : (Fin n → V) → Laurent V M,
      IsLocal g ∧ differential g = f ∧ ∀ d, HasDegree f d → HasDegree g d := by
  refine ⟨primitive f, primitive_isLocal f hf, ?_, fun d => primitive_hasDegree f d⟩
  funext t
  apply Finsupp.ext
  intro e
  by_cases he : ∃ v, 0 ≤ e v
  · obtain ⟨v,hv,_⟩ := chosenVertex_of_nonnegative he
    rw [differential_coeff]
    have h := differential_prepend v (fun u => f u e) t
    rw [← differential_coeff,closed] at h
    simp only [Pi.zero_apply,Finsupp.zero_apply,zero_add] at h
    simpa only [primitive_coeff_of_some f _ e v hv] using h
  · rw [differential_coeff]
    have hv : chosenVertex e = none := by simp [chosenVertex,he]
    simp only [primitive_coeff_of_none f _ e hv,differential,smul_zero,sum_const_zero]
    exact (hf t e (fun h => he (admissible_has_nonnegative hn h))).symm

/-- A closed zero-cochain of negative homogeneous degree is zero. -/
theorem closed_negative_degree_zero (hV : 1 < Fintype.card V) {d : ℤ} (hd : d < 0)
    (f : (Fin 1 → V) → Laurent V M) (hf : IsLocal f)
    (hdeg : HasDegree f d) (hclosed : differential f = 0) : f = 0 := by
  obtain ⟨g,hg,hfg,hh⟩ := exists_primitive hV f hf hclosed
  have hg0 : g = 0 := by
    funext t
    apply Finsupp.ext
    intro e
    simp only [Pi.zero_apply,Finsupp.zero_apply]
    by_cases he : Admissible t e
    · have hn (v : V) : 0 ≤ e v := by
        by_contra! hn
        obtain ⟨i,_⟩ := he v hn
        exact Fin.elim0 i
      exact hh d hdeg t e (ne_of_gt (hd.trans_le (Finset.sum_nonneg fun v _ => hn v)))
    · exact hg t e he
  rw [← hfg,hg0]
  funext t
  simp [differential]

end Foulkes.MarkedBinary.AffineCech
