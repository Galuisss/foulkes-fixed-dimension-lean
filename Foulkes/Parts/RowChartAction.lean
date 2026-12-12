import Foulkes.Parts.RowChartInjective
import Foulkes.Parts.HighestTriangular

namespace Foulkes.FixedScale.Parts

open scoped BigOperators Classical
open Finset MvPolynomial Representation Foulkes.Finite OAI.Problem346.FiniteCharacter
open OAI.Problem346.FiniteCharacter.Highest

noncomputable section

variable {n d t : ℕ}

/-- The action of a matrix fixing the first coordinate vector on the affine row chart. -/
def rowChartAction (n : ℕ) (A : Matrix (Fin (t + 1)) (Fin (t + 1)) ℂ) :
    RowPolynomial ℂ n t →ₐ[ℂ] RowPolynomial ℂ n t :=
  aeval (fun p : Fin n × Fin t => ∑ j : Fin (t + 1), C (A j p.2.succ) * chartLetter p.1 j)

private theorem rowChartAction_chartLetter (A : Matrix (Fin (t + 1)) (Fin (t + 1)) ℂ)
    (h₀ : A 0 0 = 1) (hzero : ∀ j : Fin t, A j.succ 0 = 0) (i : Fin n) (k : Fin (t + 1)) :
    rowChartAction n A (chartLetter i k) = ∑ j : Fin (t + 1), C (A j k) * chartLetter i j := by
  cases k using Fin.cases
  · rw [Fin.sum_univ_succ]
    simp [h₀, hzero, chartLetter]
  · simp [chartLetter, rowChartAction]

private theorem rowChartAction_word (A : Matrix (Fin (t + 1)) (Fin (t + 1)) ℂ)
    (h₀ : A 0 0 = 1) (hzero : ∀ j : Fin t, A j.succ 0 = 0)
    (w : PositionColourings (Fin n × Fin d) (Fin (t + 1))) :
    rowChartAction n A (wordRowChart w) =
      ∑ u : PositionColourings (Fin n × Fin d) (Fin (t + 1)),
        C (colourChangeKernel A u w) * wordRowChart u := by
  unfold wordRowChart
  rw [map_prod]
  simp_rw [rowChartAction_chartLetter A h₀ hzero]
  rw [Fintype.prod_sum]
  let E : ((Fin n × Fin d) → Fin (t + 1)) ≃ PositionColourings (Fin n × Fin d) (Fin (t + 1)) :=
    Equiv.refl _
  refine Fintype.sum_equiv E
    (fun u => ∏ i, C (A (u i) (w i)) * chartLetter i.1 (u i))
    (fun u => C (colourChangeKernel A u w) * ∏ p, chartLetter p.1 (u p)) (fun u => ?_)
  change (∏ i, C (A (u i) (w i)) * chartLetter i.1 (u i)) =
    C (colourChangeKernel A u w) * ∏ p, chartLetter p.1 (u p)
  rw [prod_mul_distrib, colourChangeKernel, map_prod]

abbrev ChartContent (n d t : ℕ) := ↥(piAntidiag (univ : Finset (Fin (t + 1))) (n * d))

theorem chartContent_sum (m : ChartContent n d t) : ∑ j, m.val j = n * d :=
  (mem_piAntidiag.1 m.property).1

private def chartContentPack (u : PositionColourings (Fin n × Fin d) (Fin (t + 1))) :
    ChartContent n d t :=
  ⟨colouringContent u, mem_piAntidiag.2 ⟨by rw [colouringContent_total, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin], by simp⟩⟩

private def chartContentEquiv (n d t : ℕ) : PositionColourings (Fin n × Fin d) (Fin (t + 1)) ≃
    Σ m : ChartContent n d t, ContentColourings (Fin n × Fin d) (Fin (t + 1)) m.val where
  toFun u := ⟨chartContentPack u,⟨u,fun _ => rfl⟩⟩
  invFun p := p.2.val
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨m,hm⟩,⟨u,hu⟩⟩
    obtain rfl : m = colouringContent u := (funext hu).symm
    rfl

/-- A matrix action on the chart splits over the finite target contents. -/
theorem rowChartAction_eq_sum (A : Matrix (Fin (t + 1)) (Fin (t + 1)) ℂ)
    (h₀ : A 0 0 = 1) (hzero : ∀ j : Fin t, A j.succ 0 = 0)
    (l : Fin (t + 1) → ℕ) (v : ContentColourings (Fin n × Fin d) (Fin (t + 1)) l →₀ ℂ) :
    rowChartAction n A (rowChart n d l v) =
      ∑ m : ChartContent n d t, rowChart n d m.val (colourChangeMap A l m.val v) := by
  rw [rowChart_apply, map_sum]
  have hC (z : ℂ) : rowChartAction n A (C z) = C z := by
    rw [rowChartAction, aeval_C, algebraMap_eq]
  simp only [map_mul, hC, rowChartAction_word A h₀ hzero, mul_sum]
  rw [sum_comm]
  let F (u : PositionColourings (Fin n × Fin d) (Fin (t + 1))) :=
    C (∑ w : ContentColourings (Fin n × Fin d) (Fin (t + 1)) l, v w * colourChangeKernel A u w.val) *
      wordRowChart u
  have hF : (∑ u : PositionColourings (Fin n × Fin d) (Fin (t + 1)),
      ∑ w : ContentColourings (Fin n × Fin d) (Fin (t + 1)) l,
        C (v w) * (C (colourChangeKernel A u w.val) * wordRowChart u)) = ∑ u, F u := by
    apply sum_congr rfl
    intro u _
    simp only [F, map_sum, map_mul, sum_mul, mul_assoc]
  rw [hF]
  let G (p : Σ m : ChartContent n d t, ContentColourings (Fin n × Fin d) (Fin (t + 1)) m.val) :=
    F p.2.val
  rw [Fintype.sum_equiv (chartContentEquiv n d t) F G (fun _ => rfl), Fintype.sum_sigma]
  apply sum_congr rfl
  intro m _
  rw [rowChart_apply]
  apply sum_congr rfl
  intro u _
  change C (∑ w : ContentColourings (Fin n × Fin d) (Fin (t + 1)) l,
    v w * colourChangeKernel A u.val w.val) * wordRowChart u.val = _
  rw [colourChangeMap_apply]

private def chartTailWeight (m : Fin (t + 1) → ℕ) : Fin t →₀ ℕ :=
  stripExponent (fun j : Fin t => m j.succ)

private theorem chartTailWeight_inj (m k : ChartContent n d t) :
    chartTailWeight m.val = chartTailWeight k.val ↔ m = k := by
  constructor
  · intro h
    have he := stripExponent_inj.1 h
    have hs := (chartContent_sum m).trans (chartContent_sum k).symm
    apply Subtype.ext
    funext i
    cases i using Fin.cases
    · rw [Fin.sum_univ_succ, Fin.sum_univ_succ, he] at hs
      exact Nat.add_right_cancel hs
    · exact congrFun he _
  · rintro rfl
    rfl

/-- Extracting the column multidegree isolates one actual content map. -/
theorem rowChartAction_component (A : Matrix (Fin (t + 1)) (Fin (t + 1)) ℂ)
    (h₀ : A 0 0 = 1) (hzero : ∀ j : Fin t, A j.succ 0 = 0)
    (l : Fin (t + 1) → ℕ) (v : ContentColourings (Fin n × Fin d) (Fin (t + 1)) l →₀ ℂ)
    (m : ChartContent n d t) :
    weightedHomogeneousComponent (columnWeight n t) (chartTailWeight m.val)
      (rowChartAction n A (rowChart n d l v)) =
      rowChart n d m.val (colourChangeMap A l m.val v) := by
  rw [rowChartAction_eq_sum A h₀ hzero, map_sum, sum_eq_single m]
  · exact (rowChart_isColumnHomogeneous _).weightedHomogeneousComponent_same
  · intro k _ hk
    exact (rowChart_isColumnHomogeneous _).weightedHomogeneousComponent_ne _
      (fun h => hk (((chartTailWeight_inj m k).1 h).symm))
  · simp

private theorem colourChangeMap_innerFixed (A : Matrix (Fin (t + 1)) (Fin (t + 1)) ℂ)
    (l m : Fin (t + 1) → ℕ) (v : ContentColourings (Fin n × Fin d) (Fin (t + 1)) l →₀ ℂ)
    (hfix : ∀ τ : Fin n → Equiv.Perm (Fin d), Y (Fin n × Fin d) l (gridInnerPerm τ) v = v)
    (τ : Fin n → Equiv.Perm (Fin d)) :
    Y (Fin n × Fin d) m (gridInnerPerm τ) (colourChangeMap A l m v) = colourChangeMap A l m v := by
  have h := IntertwiningMap.isIntertwining (Y (Fin n × Fin d) l) (Y (Fin n × Fin d) m)
    (colourChangeMap A l m) (gridInnerPerm τ) v
  rw [hfix τ] at h
  exact h.symm

/-- In an inner-invariant weight space, invariance of the polynomial chart
under upper unitriangular substitutions implies highest weight. -/
theorem rowChart_reflects_highest {l : Fin (t + 1) → ℕ}
    (v : ContentColourings (Fin n × Fin d) (Fin (t + 1)) l →₀ ℂ) (hsize : ∑ j, l j = n * d)
    (hfix : ∀ τ : Fin n → Equiv.Perm (Fin d), Y (Fin n × Fin d) l (gridInnerPerm τ) v = v)
    (hChart : ∀ (A : Matrix (Fin (t + 1)) (Fin (t + 1)) ℂ),
      A.IsUpperTriangular → (∀ i, A i i = 1) → rowChartAction n A (rowChart n d l v) = rowChart n d l v) :
    v ∈ (space (Fin n × Fin d) l).toSubmodule := by
  apply mem_highest_of_upperFixed
  intro A hA hd u
  let m := chartContentPack u
  let L : ChartContent n d t := ⟨l, mem_piAntidiag.2 ⟨hsize,by simp⟩⟩
  let u' : ContentColourings (Fin n × Fin d) (Fin (t + 1)) m.val := ⟨u,fun _ => rfl⟩
  have hzero (j : Fin t) : A j.succ 0 = 0 := hA (Fin.succ_pos j)
  have hcomp := rowChartAction_component A (hd 0) hzero l v m
  rw [hChart A hA hd] at hcomp
  by_cases hu : colouringContent u = l
  · have hh : m = L := Subtype.ext hu
    have hrow : rowChart n d l (colourChangeMap A l l v) = rowChart n d l v := by
      rw [hh] at hcomp
      exact hcomp.symm.trans ((rowChart_isColumnHomogeneous v).weightedHomogeneousComponent_same)
    have hv : colourChangeMap A l l v = v := by
      by_contra hneq
      let z := colourChangeMap A l l v - v
      have hzfix (τ : Fin n → Equiv.Perm (Fin d)) : Y (Fin n × Fin d) l (gridInnerPerm τ) z = z := by
        change Y (Fin n × Fin d) l (gridInnerPerm τ) (colourChangeMap A l l v - v) = colourChangeMap A l l v - v
        rw [map_sub, colourChangeMap_innerFixed A l l v hfix τ, hfix τ]
      have hz := rowChart_ne_zero_of_innerInvariant z hzfix (sub_ne_zero.mpr hneq)
      exact hz (by
        change rowChart n d l (colourChangeMap A l l v - v) = 0
        rw [map_sub, hrow, sub_self])
    rw [dite_eq_left hu]
    let w : ContentColourings (Fin n × Fin d) (Fin (t + 1)) l := ⟨u,congrFun hu⟩
    exact (colourChangeMap_apply A l l v w).symm.trans (congrArg (fun f => f w) hv)
  · have hne : chartTailWeight m.val ≠ chartTailWeight l := by
      intro he
      exact hu (congrArg Subtype.val ((chartTailWeight_inj m L).1 he))
    rw [(rowChart_isColumnHomogeneous v).weightedHomogeneousComponent_ne _ hne] at hcomp
    have hz : colourChangeMap A l m.val v = 0 := by
      by_contra hn
      exact rowChart_ne_zero_of_innerInvariant _ (colourChangeMap_innerFixed A l m.val v hfix) hn hcomp.symm
    rw [dite_eq_right hu]
    exact (colourChangeMap_apply A l m.val v u').symm.trans (congrArg (fun z => z u') hz)

/-- Highest weight descends to invariance under every affine upper unitriangular substitution. -/
theorem rowChartAction_fixes_highest {l : Fin (t + 1) → ℕ}
    (v : ContentColourings (Fin n × Fin d) (Fin (t + 1)) l →₀ ℂ) (hsize : ∑ j, l j = n * d)
    (hv : v ∈ (space (Fin n × Fin d) l).toSubmodule)
    (A : Matrix (Fin (t + 1)) (Fin (t + 1)) ℂ) (hA : A.IsUpperTriangular) (hd : ∀ i, A i i = 1) :
    rowChartAction n A (rowChart n d l v) = rowChart n d l v := by
  let L : ChartContent n d t := ⟨l,mem_piAntidiag.2 ⟨hsize,by simp⟩⟩
  have hzero (j : Fin t) : A j.succ 0 = 0 := hA (Fin.succ_pos j)
  have hfix := upperFixed_of_mem_highest hv A hA hd
  rw [rowChartAction_eq_sum A (hd 0) hzero, sum_eq_single L]
  · have he : colourChangeMap A l l v = v := by
      ext u : 1
      rw [colourChangeMap_apply, hfix, dite_eq_left (funext u.property)]
      rfl
    change rowChart n d l (colourChangeMap A l l v) = _
    rw [he]
  · intro m _ hm
    have hz : colourChangeMap A l m.val v = 0 := by
      ext u : 1
      rw [colourChangeMap_apply, hfix,
        dite_eq_right (fun h => hm (Subtype.ext ((funext u.property).symm.trans h)))]
      rfl
    rw [hz, map_zero]
  · simp

end
end Foulkes.FixedScale.Parts
