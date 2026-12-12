module

public import Foulkes.FrameInterpolation.Embedding
public import Mathlib.LinearAlgebra.Vandermonde

@[expose] public noncomputable section

open scoped BigOperators
open Finset Matrix

namespace Foulkes.FrameInterpolation

variable {ι : Type*} [Fintype ι]
variable {K : Type*} [Field K]
variable {h c j mMin : ℕ} {m : ι → ℕ}

omit [Fintype ι] in
/-- Any `h` distinct Vandermonde columns span the `h`-dimensional space. -/
theorem span_vandermonde_columns (x : ι → K) (hx : Function.Injective x)
    (s : Finset ι) (hs : s.card = h) :
    Submodule.span K ((fun i (k : Fin h) => x i ^ (k : ℕ)) '' (s : Set ι)) = ⊤ := by
  classical
  let e : Fin h ≃ s := (Fintype.equivFinOfCardEq ((Fintype.card_coe s).trans hs)).symm
  let V := vandermonde fun i => x (e i)
  have hV : IsUnit V := (Matrix.isUnit_iff_isUnit_det _).2
    (isUnit_iff_ne_zero.2 (det_vandermonde_ne_zero_iff.2
      (hx.comp (Subtype.val_injective.comp e.injective))))
  refine eq_top_iff.2 (fun v _ => ?_)
  obtain ⟨a, ha⟩ := vecMul_surjective_iff_isUnit.2 hV v
  have hv : v = ∑ i, a i • (fun k : Fin h => x (e i) ^ (k : ℕ)) := by
    rw [← ha]
    funext k
    simp [V, Matrix.vecMul, dotProduct, Matrix.vandermonde, Finset.sum_apply]
  rw [hv]
  apply Submodule.sum_mem
  intro i _
  apply Submodule.smul_mem _ _
  exact Submodule.subset_span ⟨e i, (e i).property, rfl⟩

/-- Each exhausted column costs at least `mMin` choices. The number of active
Vandermonde columns therefore stays at least `h` throughout the interpolation. -/
theorem columnsSpanAfter_vandermonde (x : ι → K) (hx : Function.Injective x)
    (hm : ∀ i, mMin ≤ m i) (hmMin : 0 < mMin) (hj : j ≤ c)
    (hsize : h + (c - 1) / mMin ≤ Fintype.card ι) :
    ColumnsSpanAfter (fun i (k : Fin h) => x i ^ (k : ℕ)) m j := by
  classical
  intro used hused
  let exhausted := univ.filter fun i => m i ≤ used i
  let active := univ.filter fun i => used i < m i
  have hsum : exhausted.card * mMin ≤ ∑ i, used i := by
    calc
      _ = ∑ _i ∈ exhausted, mMin := by simp
      _ ≤ ∑ i ∈ exhausted, used i := sum_le_sum fun i hi => (hm i).trans (mem_filter.1 hi).2
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  have hex : exhausted.card ≤ (c - 1) / mMin := by
    apply (Nat.le_div_iff_mul_le hmMin).2
    omega
  have hcard : active.card + exhausted.card = Fintype.card ι := by
    simpa [active, exhausted, not_lt] using
      (card_filter_add_card_filter_not (s := (univ : Finset ι)) (p := fun i => used i < m i))
  have hac : h ≤ active.card := by omega
  obtain ⟨s, hs, hsc⟩ := exists_subset_card_eq hac
  have hsub : (s : Set ι) ⊆ {i | used i < m i} :=
    fun i hi => (mem_filter.1 (hs hi)).2
  exact eq_top_iff.2 ((span_vandermonde_columns x hx s hsc).ge.trans
    (Submodule.span_mono (Set.image_mono hsub)))

end Foulkes.FrameInterpolation
