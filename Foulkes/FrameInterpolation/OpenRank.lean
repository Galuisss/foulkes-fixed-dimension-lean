module

public import Foulkes.FrameInterpolation.Lift
public import Mathlib.Algebra.MvPolynomial.Funext

@[expose] public noncomputable section

open scoped BigOperators
open Matrix Finset MvPolynomial

namespace Foulkes.FrameInterpolation

variable {I σ : Type*} [Fintype I]
variable {r s : I → Type*} [∀ i, Fintype (r i)] [∀ i, Fintype (s i)]
variable {K : Type*} [Field K] [Infinite K]

/-- Finitely many polynomial matrix families that each attain full row rank admit a common
specialization of full row rank. -/
theorem exists_common_fullRank_specialization (A : ∀ i : I, Matrix (r i) (s i) (MvPolynomial σ K))
    (h : ∀ i, ∃ x : σ → K, Function.Surjective ((A i).map (eval x)).mulVec) :
    ∃ x : σ → K, ∀ i, Function.Surjective ((A i).map (eval x)).mulVec := by
  classical
  choose x hx using h
  have hex (i : I) : ∃ B : Matrix (s i) (r i) K, (A i).map (eval (x i)) * B = 1 :=
    Matrix.mulVec_surjective_iff_exists_right_inverse.1 (hx i)
  choose B hB using hex
  let M i := A i * (B i).map C
  have hmap (i : I) (y : σ → K) : (M i).map (eval y) = (A i).map (eval y) * B i := by
    rw [Matrix.map_mul]
    congr 1
    ext j k
    simp
  let D (i : I) := (M i).det
  have hdet (i : I) (y : σ → K) :
      eval y (D i) = ((A i).map (eval y) * B i).det := by
    have he := (eval y).map_det (M i)
    change eval y (D i) = ((M i).map (eval y)).det at he
    rwa [hmap] at he
  have hnz (i : I) : D i ≠ 0 := by
    intro hz
    have he := hdet i (x i)
    rw [hz, map_zero, hB i, det_one] at he
    exact zero_ne_one he
  have hp : (∏ i : I, D i) ≠ 0 := prod_ne_zero_iff.2 (fun i _ => hnz i)
  have hex' : ∃ y : σ → K, eval y (∏ i : I, D i) ≠ 0 := by
    by_contra! hn
    apply hp
    apply MvPolynomial.funext
    intro y
    simpa only [map_zero] using hn y
  obtain ⟨y, hy⟩ := hex'
  rw [map_prod] at hy
  refine ⟨y, fun i => ?_⟩
  have hi := (prod_ne_zero_iff.1 hy) i (mem_univ i)
  rw [hdet] at hi
  have hisurj := Matrix.mulVec_surjective_iff_isUnit.2
    ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hi))
  intro v
  obtain ⟨w, hw⟩ := hisurj v
  exact ⟨B i *ᵥ w, by rwa [mulVec_mulVec]⟩

section SpanningFamilies

open MvPolynomial

variable {T : I → Type*}

/-- Polynomial families that individually span at separate points can be made
to span at one common parameter value. The test families may be infinite. -/
theorem exists_common_spanning_specialization (P : ∀ i : I, T i → r i → MvPolynomial σ K)
    (h : ∀ i, ∃ x : σ → K,
      Submodule.span K (Set.range fun t : T i => fun a => eval x (P i t a)) = ⊤) :
    ∃ x : σ → K, ∀ i,
      Submodule.span K (Set.range fun t : T i => fun a => eval x (P i t a)) = ⊤ := by
  classical
  choose x hx using h
  have hex (i : I) (j : r i) : ∃ f : T i →₀ K,
      (f.sum fun t c => c • (fun a => eval (x i) (P i t a))) = Pi.single j 1 := by
    apply Finsupp.mem_span_range_iff_exists_finsupp.1
    rw [hx i]
    exact Submodule.mem_top
  choose f hf using hex
  let A (i : I) : Matrix (r i) (r i) (MvPolynomial σ K) :=
    fun a j => (f i j).sum fun t c => C c * P i t a
  have hA (i : I) : (A i).map (eval (x i)) = 1 := by
    ext a j
    have hj := congrFun (hf i j) a
    change eval (x i) ((f i j).sum fun t c => C c * P i t a) = (1 : Matrix (r i) (r i) K) a j
    simpa [Finsupp.sum, Finset.sum_apply, Pi.single_apply, Matrix.one_apply, eq_comm] using hj
  have hsurj (i : I) : ∃ y : σ → K, Function.Surjective ((A i).map (eval y)).mulVec := by
    refine ⟨x i, ?_⟩
    rw [hA i]
    exact fun v => ⟨v, one_mulVec v⟩
  obtain ⟨y, hy⟩ := exists_common_fullRank_specialization A hsurj
  refine ⟨y, fun i => ?_⟩
  have hrange : LinearMap.range (((A i).map (eval y)).mulVecLin) = ⊤ :=
    LinearMap.range_eq_top.2 (hy i)
  rw [Matrix.range_mulVecLin] at hrange
  apply eq_top_iff.2
  rw [← hrange]
  apply Submodule.span_le.2
  rintro _ ⟨j, rfl⟩
  have hj : ((A i).map (eval y)).col j =
      (f i j).sum fun t c => c • (fun a => eval y (P i t a)) := by
    funext a
    change eval y ((f i j).sum fun t c => C c * P i t a) =
      ((f i j).sum fun t c => c • (fun a => eval y (P i t a))) a
    simp [Finsupp.sum, Finset.sum_apply]
  rw [hj, Finsupp.sum]
  exact Submodule.sum_mem _ (fun t _ => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨t, rfl⟩))

end SpanningFamilies

end Foulkes.FrameInterpolation
