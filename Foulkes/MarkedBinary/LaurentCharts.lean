import Foulkes.MarkedBinary.CechDescent
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Localization.Away.Basic

namespace Foulkes.MarkedBinary.AffineCech

open Finset MvPolynomial
open scoped BigOperators Classical

noncomputable section

variable {V K : Type*} [CommRing K]

/-- The exponent monoid of a coordinate chart intersection. -/
def chartExponents {n : ℕ} (t : Fin n → V) : AddSubmonoid (V → ℤ) where
  carrier := {e | Admissible t e}
  zero_mem' := by simp [Admissible]
  add_mem' := by
    intro x y hx hy i hi
    by_contra hh
    have hx' : 0 ≤ x i := le_of_not_gt (fun h => hh (hx i h))
    have hy' : 0 ≤ y i := le_of_not_gt (fun h => hh (hy i h))
    exact (not_lt_of_ge (add_nonneg hx' hy')) hi

abbrev LaurentRing (V K : Type*) [CommRing K] := AddMonoidAlgebra K (V → ℤ)

abbrev ChartRing {n : ℕ} (t : Fin n → V) (K : Type*) [CommRing K] :=
  AddMonoidAlgebra K (chartExponents t)

def natExponents (V : Type*) : (V →₀ ℕ) →+ (V → ℤ) where
  toFun d i := d i
  map_zero' := by ext; simp
  map_add' p q := by ext; simp

theorem natExponents_injective (V : Type*) : Function.Injective (natExponents V) := by
  intro p q hp
  ext i
  exact Int.ofNat_inj.mp (congrFun hp i)

def liftNatExponents {n : ℕ} (t : Fin n → V) : (V →₀ ℕ) →+ chartExponents t :=
  (natExponents V).codRestrict _ (fun d i hi => by
    change (d i : ℤ) < 0 at hi
    omega)

def inLaurent : MvPolynomial V K →ₐ[K] LaurentRing V K :=
  AddMonoidAlgebra.mapDomainAlgHom K K (natExponents V)

def inChart {n : ℕ} (t : Fin n → V) : MvPolynomial V K →ₐ[K] ChartRing t K :=
  AddMonoidAlgebra.mapDomainAlgHom K K (liftNatExponents t)

def chartToLaurent {n : ℕ} (t : Fin n → V) : ChartRing t K →ₐ[K] LaurentRing V K :=
  AddMonoidAlgebra.mapDomainAlgHom K K (chartExponents t).subtype

theorem chartToLaurent_inChart {n : ℕ} (t : Fin n → V) (p : MvPolynomial V K) :
    chartToLaurent t (inChart t p) = inLaurent p := by
  change ((chartToLaurent t).comp (inChart t)) p = _
  unfold chartToLaurent inChart inLaurent
  rw [← AddMonoidAlgebra.mapDomainAlgHom_comp]
  rfl

theorem inLaurent_injective : Function.Injective (inLaurent : MvPolynomial V K → LaurentRing V K) := by
  intro p q hpq
  ext d
  have h := congrArg (fun s : LaurentRing V K => s.coeff (natExponents V d)) hpq
  simpa [inLaurent, AddMonoidAlgebra.coeff_mapDomain, Finsupp.mapDomain_apply_of_injective
    (natExponents_injective V)] using h

theorem chartToLaurent_injective {n : ℕ} (t : Fin n → V) :
    Function.Injective (chartToLaurent t : ChartRing t K → LaurentRing V K) := by
  intro p q hpq
  ext d
  have h := congrArg (fun s : LaurentRing V K => s.coeff d.val) hpq
  simpa [chartToLaurent, AddMonoidAlgebra.coeff_mapDomain, Finsupp.mapDomain_apply_of_injective
    (show Function.Injective ((chartExponents t).subtype) from Subtype.val_injective)] using h

theorem chartToLaurent_coeff_zero {n : ℕ} (t : Fin n → V) (p : ChartRing t K)
    (e : V → ℤ) (he : ¬ Admissible t e) : (chartToLaurent t p).coeff e = 0 := by
  change (AddMonoidAlgebra.mapDomain (chartExponents t).subtype p).coeff e = 0
  simp only [AddMonoidAlgebra.coeff_mapDomain, Finsupp.mapDomain_apply,
    Finsupp.sum, Finsupp.single_apply]
  apply sum_eq_zero
  intro d _
  split_ifs with h
  · exact False.elim (he (h ▸ d.property))
  · rfl

/-- A Laurent polynomial admits a representative on a coordinate chart
exactly when its exponent support satisfies the chart restriction. -/
theorem exists_chartToLaurent_eq {n : ℕ} {t : Fin n → V} (p : LaurentRing V K)
    (hp : ∀ e, ¬Admissible t e → p.coeff e = 0) :
    ∃ q : ChartRing t K, chartToLaurent t q = p := by
  let f := (chartExponents t).subtype
  have hf : Function.Injective f := Subtype.val_injective
  have hs : ↑p.coeff.support ⊆ Set.range f := by
    intro e he
    have hin : Admissible t e :=
      not_not.mp (fun h => Finsupp.mem_support_iff.mp he (hp _ h))
    exact ⟨⟨e, hin⟩, rfl⟩
  exact ⟨AddMonoidAlgebra.comapDomain f hf p, AddMonoidAlgebra.mapDomain_comapDomain hs hf⟩

omit [CommRing K] in
theorem chartExponent_neg_one {n : ℕ} (t : Fin n → V) (v : V) (hv : v ∈ Set.range t) :
    Admissible t (-Finsupp.single v 1 : V →₀ ℤ) := by
  intro i hi
  by_cases h : i = v
  · rwa [h]
  · simp [h] at hi

theorem isUnit_inChart_X {n : ℕ} (t : Fin n → V) (v : V) (hv : v ∈ Set.range t) :
    IsUnit (inChart t (X v : MvPolynomial V K)) := by
  let e : chartExponents t :=
    ⟨-Finsupp.single v 1, chartExponent_neg_one t v hv⟩
  rw [isUnit_iff_exists_inv]
  refine ⟨AddMonoidAlgebra.single e 1,?_⟩
  change (AddMonoidAlgebra.mapDomain _ (AddMonoidAlgebra.single (Finsupp.single v 1) 1)) *
    AddMonoidAlgebra.single e 1 = 1
  rw [AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.single_mul_single, one_mul,
    show liftNatExponents t (Finsupp.single v 1) + e = 0 by
      apply Subtype.ext
      funext i
      simp [e, liftNatExponents, natExponents, Finsupp.single_apply]]
  rfl

end
end Foulkes.MarkedBinary.AffineCech
