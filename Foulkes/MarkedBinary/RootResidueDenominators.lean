import Foulkes.MarkedBinary.ResidueCancellation
import Mathlib.RingTheory.Localization.FractionRing

namespace Foulkes.MarkedBinary.RootResidues

open Finset MvPolynomial
open scoped BigOperators Classical
noncomputable section

variable {V : Type*} [Fintype V] [LinearOrder V]

abbrev RootRing (V : Type*) := MvPolynomial V ℂ
abbrev RootField (V : Type*) := FractionRing (RootRing V)
abbrev Edge (V : Type*) [LT V] := {e : V × V // e.1 < e.2}

def Incident (i : V) (e : Edge V) : Prop := e.val.1 = i ∨ e.val.2 = i

private def incidentEquiv (i : V) : {j : V // j ≠ i} ≃ {e : Edge V // Incident i e} where
  toFun j := if h : i < j.val then ⟨⟨(i,j.val),h⟩,Or.inl rfl⟩
    else ⟨⟨(j.val,i),lt_of_le_of_ne (le_of_not_gt h) j.property⟩,Or.inr rfl⟩
  invFun e := if h : e.val.val.1 = i then
    ⟨e.val.val.2,fun h' => e.val.property.ne (h.trans h'.symm)⟩
    else ⟨e.val.val.1,h⟩
  left_inv j := by
    by_cases h : i < j.val
    · simp [h]
    · simp [h,j.property]
  right_inv e := by
    rcases e with ⟨⟨⟨k,l⟩,hkl⟩,h⟩
    change k = i ∨ l = i at h
    rcases h with rfl | rfl
    · simp [hkl]
    · simp [hkl.ne, not_lt_of_ge hkl.le]

def edgeFactor (e : Edge V) : RootRing V := (X e.val.1-X e.val.2)^3

def denominator (i : V) : RootRing V := ∏ j : {j : V // j ≠ i}, (X i-X j.val)^3

def commonDenominator : RootRing V := ∏ e : Edge V, edgeFactor e

private def orientation (i : V) (j : {j : V // j ≠ i}) : (RootRing V)ˣ :=
  if i < j.val then 1 else -1

omit [Fintype V] in
private theorem orientation_factor (i : V) (j : {j : V // j ≠ i}) :
    (X i-X j.val : RootRing V)^3 =
      (orientation i j : RootRing V) * edgeFactor (incidentEquiv i j).val := by
  by_cases h : i < j.val
  · simp [incidentEquiv,orientation,edgeFactor,h]
  · rw [incidentEquiv]
    simp only [Equiv.coe_fn_mk,dite_eq_right h,edgeFactor,orientation,ite_eq_right h,Units.val_neg,
      Units.val_one,neg_one_mul]
    ring

theorem commonDenominator_ne_zero : (commonDenominator : RootRing V) ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro e _
  exact pow_ne_zero _ (rootDifference_prime (K:=ℂ) e.property.ne).ne_zero

theorem denominator_ne_zero (i : V) : denominator i ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro j _
  exact pow_ne_zero _ (rootDifference_prime (K:=ℂ) j.property.symm).ne_zero

/-- The quotient of the common denominator by a node denominator retains
every edge that is disjoint from the node. -/
theorem exists_commonDenominator_quotient (i : V) :
    ∃ Q : RootRing V, commonDenominator = denominator i * Q ∧
      ∀ e : Edge V, ¬Incident i e → edgeFactor e ∣ Q := by
  let s : (RootRing V)ˣ := ∏ j : {j : V // j ≠ i}, orientation i j
  have heq : denominator i = s.val * ∏ e : {e : Edge V // Incident i e}, edgeFactor e.val := by
    unfold denominator
    simp_rw [orientation_factor i,Finset.prod_mul_distrib]
    change (∏ j : {j : V // j ≠ i}, Units.coeHom (RootRing V) (orientation i j)) * _ =
      Units.coeHom (RootRing V) s * _
    rw [← map_prod]
    congr 1
    exact Fintype.prod_equiv (incidentEquiv i) _ _ (fun _ => rfl)
  refine ⟨s.inv * ∏ e : {e : Edge V // ¬Incident i e}, edgeFactor e.val, ?_,?_⟩
  · rw [heq]
    unfold commonDenominator
    rw [← Fintype.prod_subtype_mul_prod_subtype (Incident i) edgeFactor]
    calc
      _ = (s.val * s.inv) * (∏ e : {e : Edge V // Incident i e}, edgeFactor e.val) *
          (∏ e : {e : Edge V // ¬Incident i e}, edgeFactor e.val) := by rw [s.val_inv,one_mul]
      _ = _ := by ring
  · intro e he
    let e' : {f : Edge V // ¬Incident i f} := ⟨e,he⟩
    let D : {f : Edge V // ¬Incident i f} → RootRing V := fun f => edgeFactor f.val
    let S : Finset {f : Edge V // ¬Incident i f} := univ
    have hs : e' ∈ S := mem_univ _
    refine ⟨s.inv * ∏ f ∈ S.erase e', D f,?_⟩
    change s.inv * (∏ f ∈ S, D f) = D e' * (s.inv * ∏ f ∈ S.erase e', D f)
    rw [← Finset.mul_prod_erase S D hs]
    ring

private abbrev toField : RootRing V →+* RootField V := algebraMap _ _

/-- A weighted sum of root fractions with cubic congruent weights is
polynomial if their unweighted sum vanishes. -/
theorem weightedFractions_integral (g P : V → RootRing V)
    (hg : ∀ i j, (X i-X j)^3 ∣ g i-g j)
    (hP : (∑ i, toField (P i) / toField (denominator i)) = 0) :
    ∃ F : RootRing V, toField F =
      ∑ i, toField (g i) * (toField (P i) / toField (denominator i)) := by
  choose Q hQ hdiv using exists_commonDenominator_quotient (V:=V)
  have hδ : toField (commonDenominator : RootRing V) ≠ 0 :=
    fun h => commonDenominator_ne_zero ((IsFractionRing.injective (RootRing V) (RootField V)) (by rwa [map_zero]))
  have hδi (i : V) : toField (denominator i) ≠ 0 :=
    fun h => denominator_ne_zero i ((IsFractionRing.injective (RootRing V) (RootField V)) (by rwa [map_zero]))
  let T := fun i => P i * Q i
  have hm (i : V) : toField (T i) = toField (commonDenominator : RootRing V) *
      (toField (P i) / toField (denominator i)) := by
    change toField (P i * Q i) = _
    rw [hQ i, map_mul, map_mul]
    field_simp [hδi i]
  have hz : (∑ i, T i) = 0 := by
    apply IsFractionRing.injective (RootRing V) (RootField V)
    rw [map_sum,map_zero]
    simp_rw [hm,← Finset.mul_sum,hP,mul_zero]
  obtain ⟨F,hF⟩ := residue_numerator_dvd
    (fun e : Edge V => e.val.1) (fun e : Edge V => e.val.2) (fun e => X e.val.1-X e.val.2) 3 g T
    (fun e => rootDifference_prime e.property.ne)
    (fun e f h => rootDifference_not_dvd_of_increasing e.property f.property
      (fun he => h (Subtype.ext he))) hz
    (fun e => hg e.val.1 e.val.2)
    (fun e i hi hj => dvd_mul_of_dvd_right (hdiv i e (by simp [Incident, hi.symm,hj.symm])) _)
  refine ⟨F,?_⟩
  apply mul_left_cancel₀ hδ
  change (∑ i, g i * T i) = commonDenominator * F at hF
  have hF' := congrArg toField hF
  rw [map_mul] at hF'
  rw [← hF',map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul,hm]
  ring

end
end Foulkes.MarkedBinary.RootResidues
