module

public import Foulkes.FrameInterpolation.Powers
public import Foulkes.FrameInterpolation.Specialization

@[expose] public noncomputable section

open scoped BigOperators
open Finset MvPolynomial

namespace Foulkes.FrameInterpolation

variable {ι χ τ : Type*} [Fintype ι] [DecidableEq ι] [Fintype χ] [DecidableEq χ]
variable [Fintype τ] [DecidableEq τ]
variable {K : Type*} [Field K] [Infinite K]
variable {p : ℕ} [Fact p.Prime] [CharP K p]
variable {m : ι → ℕ} {c l : ℕ} {A : ι → τ → K}

/-- As the linear form varies, its `(c+l)`-th powers give readouts spanning the row space. -/
theorem span_rowReadout_powers_eq_top (hl : c ≤ l) (hp : c + l < p) (hm : ∀ i, m i < p)
    (hsize : 2 * c ≤ ∑ i, m i) (hcong : (∑ i, m i) ≡ 2 * c [MOD p])
    (hspan : ∀ j ≤ c, ColumnsSpanAfter A m j) :
    Submodule.span K (Set.range fun x : χ ⊕ ι → K =>
      rowReadout m c l A ((∑ i, x i • X i) ^ (c + l))) = ⊤ := by
  have hc : c < p := by omega
  have hmap : (homogeneousSubmodule (χ ⊕ ι) K (c + l)).map (rowReadout m c l A) = ⊤ := by
    refine eq_top_iff.2 (fun target _ => ?_)
    obtain ⟨P, hP, hval⟩ := exists_rowReadout_eq hl hc hm hsize hcong hspan target
    exact ⟨P, hP, hval⟩
  conv_lhs =>
    rw [Set.range_comp', ← Submodule.map_span, span_linearPowers_eq_homogeneousSubmodule hp]
  exact hmap

/-- Choose capacities and Vandermonde evaluation parameters satisfying all the algebraic
conditions for the individual row readouts of the frame construction. -/
theorem exists_span_rowReadout_powers_eq_top {u h lo hi : ℕ}
    (hl : c ≤ l) (hp : c + l < p) (hlo : 0 < lo) (hlohi : lo ≤ hi) (hhip : hi < p)
    (hmin : 2 * c ≤ u * lo) (hroom : p - 1 ≤ u * (hi - lo))
    (hcols : h + (c - 1) / lo ≤ u) :
    ∃ m : Fin u → ℕ, ∃ x : Fin u → K, Function.Injective x ∧
      (∀ i, lo ≤ m i ∧ m i ≤ hi) ∧
      Submodule.span K (Set.range fun v : χ ⊕ Fin u → K =>
        rowReadout m c l (fun i (k : Fin h) => x i ^ (k : ℕ))
          ((∑ i, v i • X i) ^ (c + l))) = ⊤ := by
  obtain ⟨m, hm, hsize, hcong⟩ :=
    exists_capacities (Fact.out : Nat.Prime p).pos hlohi hmin hroom
  let x (i : Fin u) := Infinite.natEmbedding K i.val
  have hx : Function.Injective x := (Infinite.natEmbedding K).injective.comp Fin.val_injective
  refine ⟨m, x, hx, hm, span_rowReadout_powers_eq_top hl hp
    (fun i => (hm i).2.trans_lt hhip) hsize hcong ?_⟩
  intro j hj
  exact columnsSpanAfter_vandermonde x hx (fun i => (hm i).1) hlo hj (by simpa using hcols)

end Foulkes.FrameInterpolation
