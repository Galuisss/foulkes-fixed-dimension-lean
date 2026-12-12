import Foulkes.FixedScale.BinaryPieriTailCoefficients
import Foulkes.FixedScale.BinaryTableauPieri
import Foulkes.FixedScale.BinaryTableauHook

open scoped BigOperators Classical
open Foulkes.Finite

namespace Foulkes.FixedScale

open Parts

private abbrev BinaryCountShape (K i j : ℕ) :=
  Σ m : ↥(binarySmallCountSet K i j), ↥(binarySmallShapeSet m.val)

private noncomputable def binaryForwardFirst {K i j : ℕ} (hK : 0 < K) (g : BinaryCountShape K i j) :=
  (binaryPartitionSet K (g.1.val ⟨0,hK⟩+j)).filter
    (fun τ ↦ Vertical τ (g.2.val ⟨0,hK⟩) j)

private noncomputable def binaryForwardSecond {K i j : ℕ} (hK : 0 < K) (g : BinaryCountShape K i j)
    (τ : Fin K → ℕ) :=
  (binaryPartitionSet K (g.1.val ⟨0,hK⟩+j+i)).filter (fun σ ↦ Vertical σ τ i)

private abbrev BinaryForwardPath {K i j : ℕ} (hK : 0 < K) (g : BinaryCountShape K i j) :=
  Σ τ : ↥(binaryForwardFirst hK g), ↥(binaryForwardSecond hK g τ.val)

private abbrev BinaryReversePath {K : ℕ} (hK : 0 < K) (g : BinaryCountShape K 0 0) (i j : ℕ) :=
  Σ τ : ↥(verticalPredecessors (g.2.val ⟨0,hK⟩) i), ↥(verticalPredecessors τ.val j)

private def binaryPieriEndpoint {K i j : ℕ} (hK : 0 < K) (g : BinaryCountShape K i j)
    (p : BinaryForwardPath hK g) : BinaryCountShape K 0 0 := by
  have hσ := (Finset.mem_filter.mp p.2.property).1
  rw [add_right_comm] at hσ
  obtain ⟨hm,hrows⟩ := binaryUpdateFirst_mem hK g.1.property g.2.property hσ
  exact ⟨⟨binaryUpdateFirstCounts hK g.1.val (i+j),hm⟩,⟨binaryUpdateFirstShapes hK g.2.val p.2.val,hrows⟩⟩

private theorem binaryPieriEndpoint_first {K i j : ℕ} (hK : 0 < K) (g : BinaryCountShape K i j)
    (p : BinaryForwardPath hK g) : (binaryPieriEndpoint hK g p).2.val ⟨0,hK⟩ = p.2.val := by
  change binaryUpdateFirstShapes hK g.2.val p.2.val ⟨0,hK⟩ = p.2.val
  exact Function.update_self _ _ _

private def binaryPieriReverse {K i j : ℕ} (hK : 0 < K) (g : BinaryCountShape K i j)
    (p : BinaryForwardPath hK g) : BinaryReversePath hK (binaryPieriEndpoint hK g p) i j := by
  refine ⟨⟨p.1.val,?_⟩,⟨g.2.val ⟨0,hK⟩,?_⟩⟩
  · rw [mem_verticalPredecessors,binaryPieriEndpoint_first]
    exact (Finset.mem_filter.mp p.2.property).2
  · rw [mem_verticalPredecessors]
    exact (Finset.mem_filter.mp p.1.property).2

private def binaryPieriAssignment {K i j : ℕ} (hK : 0 < K) :
    (Σ g : BinaryCountShape K i j, BinaryForwardPath hK g) →
      (Σ g : BinaryCountShape K 0 0, BinaryReversePath hK g i j) :=
  fun gp ↦ ⟨binaryPieriEndpoint hK gp.1 gp.2,binaryPieriReverse hK gp.1 gp.2⟩

private theorem binaryPieriAssignment_injective {K i j : ℕ} (hK : 0 < K) :
    Function.Injective (binaryPieriAssignment (i := i) (j := j) hK) := by
  rintro ⟨⟨⟨m,hm⟩,⟨rows,hrows⟩⟩,⟨⟨τ,hτ⟩,⟨σ,hσ⟩⟩⟩ ⟨⟨⟨m',hm'⟩,⟨rows',hrows'⟩⟩,⟨⟨τ',hτ'⟩,⟨σ',hσ'⟩⟩⟩ h
  have hc := congrArg (fun gp : Σ g : BinaryCountShape K 0 0, BinaryReversePath hK g i j ↦ gp.1.1.val) h
  have hrowsUp := congrArg (fun gp : Σ g : BinaryCountShape K 0 0, BinaryReversePath hK g i j ↦ gp.1.2.val) h
  have hτe := congrArg (fun gp : Σ g : BinaryCountShape K 0 0, BinaryReversePath hK g i j ↦ gp.2.1.val) h
  have hρ := congrArg (fun gp : Σ g : BinaryCountShape K 0 0, BinaryReversePath hK g i j ↦ gp.2.2.val) h
  change binaryUpdateFirstCounts hK m (i+j) = binaryUpdateFirstCounts hK m' (i+j) at hc
  change binaryUpdateFirstShapes hK rows σ = binaryUpdateFirstShapes hK rows' σ' at hrowsUp
  change τ = τ' at hτe
  change rows ⟨0,hK⟩ = rows' ⟨0,hK⟩ at hρ
  have hme : m = m' := by
    funext v
    have hv := congrFun hc v
    unfold binaryUpdateFirstCounts at hv
    by_cases he : v = (⟨0,hK⟩ : Fin K)
    · subst v
      simpa only [Function.update_self, Nat.add_right_cancel_iff] using hv
    · simpa only [Function.update_of_ne he] using hv
  have hrowe : rows = rows' := by
    funext v
    have hv := congrFun hrowsUp v
    by_cases he : v = (⟨0,hK⟩ : Fin K)
    · simpa only [he] using hρ
    · simpa only [binaryUpdateFirstShapes,Function.update_of_ne he] using hv
  have hσe : σ = σ' := by
    have hv := congrFun hrowsUp (⟨0,hK⟩ : Fin K)
    simpa only [binaryUpdateFirstShapes,Function.update_self] using hv
  subst m' rows' τ' σ'
  rfl

private theorem binaryPieri_forward_sum {r K i j : ℕ} (hK : 0 < K) (tail : Fin r → ℕ)
    (g : BinaryCountShape K i j) :
    (binaryCommonTailCoefficientInt tail i j g.2.val : ℝ) =
      ∑ p : BinaryForwardPath hK g,
        (binaryCommonTailCoefficientInt tail 0 0 (binaryPieriEndpoint hK g p).2.val : ℝ) := by
  let f (p : BinaryForwardPath hK g) :=
    (binaryCommonTailCoefficientInt tail 0 0 (binaryPieriEndpoint hK g p).2.val : ℝ)
  change _ = ∑ p, f p
  rw [Fintype.sum_sigma f]
  rw [binaryCommonTailCoefficientInt_eq_two_vertical_strips hK tail g.1.property g.2.property]
  push_cast
  change _ = ∑ τ : ↥(binaryForwardFirst hK g), ∑ σ : ↥(binaryForwardSecond hK g τ.val),
    (binaryCommonTailCoefficientInt tail 0 0 (binaryUpdateFirstShapes hK g.2.val σ.val) : ℝ)
  let F (σ : Fin K → ℕ) := (binaryCommonTailCoefficientInt tail 0 0 (binaryUpdateFirstShapes hK g.2.val σ) : ℝ)
  change _ = ∑ τ : ↥(binaryForwardFirst hK g), ∑ σ : ↥(binaryForwardSecond hK g τ.val), F σ.val
  rw [Finset.sum_coe_sort (binaryForwardFirst hK g) (fun τ ↦ ∑ σ : ↥(binaryForwardSecond hK g τ), F σ.val)]
  simp_rw [show ∀ τ : Fin K → ℕ, (∑ σ : ↥(binaryForwardSecond hK g τ), F σ.val) =
    ∑ σ ∈ binaryForwardSecond hK g τ, F σ from fun τ ↦ Finset.sum_coe_sort _ F]
  simp_rw [binaryForwardFirst,binaryForwardSecond,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro τ hτ
  by_cases hv : Vertical τ (g.2.val ⟨0,hK⟩) j
  · simp [hv,F]
  · simp [hv]

private theorem binaryPieri_reverse_sum {K i j : ℕ} (hK : 0 < K) (g : BinaryCountShape K 0 0)
    (hσ : Antitone (g.2.val ⟨0,hK⟩)) :
    (∑ p : BinaryReversePath hK g i j, (binaryStandardCount
      ⟨p.2.val,((mem_verticalPredecessors _ _ _).1 p.2.property).sorted⟩ : ℝ)) ≤
      (binaryStandardCount ⟨g.2.val ⟨0,hK⟩,hσ⟩ : ℝ) := by
  let f (p : BinaryReversePath hK g i j) := (binaryStandardCount
    ⟨p.2.val,((mem_verticalPredecessors _ _ _).1 p.2.property).sorted⟩ : ℝ)
  change (∑ p, f p) ≤ _
  rw [Fintype.sum_sigma f]
  dsimp only [f]
  exact_mod_cast binary_standardCount_sum_verticalPredecessors_two_steps_le (g.2.val ⟨0,hK⟩) hσ i j

private def binaryGroupFirstShape {K i j : ℕ} (hK : 0 < K) (g : BinaryCountShape K i j) :
    { rows : Fin K → ℕ // Antitone rows } :=
  ⟨g.2.val ⟨0,hK⟩,(binaryPartitionSet_mem_iff.mp (Fintype.mem_piFinset.mp g.2.property ⟨0,hK⟩)).2⟩

/-- The actual two-strip coefficient expansion, followed by the
tableau bound on incoming paths, charges each principal group at most
once. The pathwise bound may use that group's chosen contour. -/
theorem binaryLong_weighted_sum_le {r K i j : ℕ} (hK : 0 < K) (tail : Fin r → ℕ)
    (htail : Antitone tail) {ε : ℝ} (hε : 0 ≤ ε) (W P : (Fin K → ℕ) → BinarySmallShapes K → ℝ)
    (hP : ∀ m ∈ binarySmallCountSet K 0 0, ∀ rows ∈ binarySmallShapeSet m, 0 ≤ P m rows)
    (hW : ∀ m ∈ binarySmallCountSet K i j, ∀ rows ∈ binarySmallShapeSet m,
      ∀ τ ∈ binaryPartitionSet K (m ⟨0,hK⟩+j), ∀ σ ∈ binaryPartitionSet K (m ⟨0,hK⟩+j+i),
      ∀ (hτρ : Vertical τ (rows ⟨0,hK⟩) j) (_ : Vertical σ τ i),
      ∀ (hσ : Antitone σ),
      W m rows ≤ ε*((binaryStandardCount ⟨rows ⟨0,hK⟩,hτρ.sorted⟩ : ℝ)/
        (binaryStandardCount ⟨σ,hσ⟩ : ℝ))*P (binaryUpdateFirstCounts hK m (i+j)) (binaryUpdateFirstShapes hK rows σ)) :
    (∑ m ∈ binarySmallCountSet K i j, ∑ rows ∈ binarySmallShapeSet m,
      (binaryCommonTailCoefficientInt tail i j rows : ℝ)*W m rows) ≤
      ε*(∑ m ∈ binarySmallCountSet K 0 0, ∑ rows ∈ binarySmallShapeSet m,
        (binaryCommonTailCoefficientInt tail 0 0 rows : ℝ)*P m rows) := by
  let G := BinaryCountShape K i j
  let G₀ := BinaryCountShape K 0 0
  let C (g : G₀) := (binaryCommonTailCoefficientInt tail 0 0 g.2.val : ℝ)
  let T (g : G₀) := binaryStandardCount (binaryGroupFirstShape hK g)
  let L (gp : Σ g : G, BinaryForwardPath hK g) := C (binaryPieriEndpoint hK gp.1 gp.2)*W gp.1.1.val gp.1.2.val
  let R (gp : Σ g : G₀, BinaryReversePath hK g i j) :=
    C gp.1*(ε*((binaryStandardCount ⟨gp.2.2.val,
      ((mem_verticalPredecessors _ _ _).1 gp.2.2.property).sorted⟩ : ℝ)/(T gp.1 : ℝ))*P gp.1.1.val gp.1.2.val)
  have hC (g : G₀) : 0 ≤ C g := by
    dsimp only [C]
    exact_mod_cast binaryCommonTailCoefficientInt_nonneg htail 0 0 g.2.property
  have hT (g : G₀) : 0 < (T g : ℝ) := by
    exact_mod_cast binaryStandardCount_pos _ (binaryGroupFirstShape hK g).property
  have hgroups (u v : ℕ) (B : (Fin K → ℕ) → BinarySmallShapes K → ℝ) :
      (∑ g : BinaryCountShape K u v, B g.1.val g.2.val) =
        ∑ m ∈ binarySmallCountSet K u v, ∑ rows ∈ binarySmallShapeSet m, B m rows := by
    rw [Fintype.sum_sigma (fun g : BinaryCountShape K u v ↦ B g.1.val g.2.val)]
    change (∑ m : ↥(binarySmallCountSet K u v), ∑ rows : ↥(binarySmallShapeSet m.val), B m.val rows.val) = _
    rw [Finset.sum_coe_sort (binarySmallCountSet K u v)
      (fun m ↦ ∑ rows : ↥(binarySmallShapeSet m), B m rows.val)]
    exact Finset.sum_congr rfl (fun m _ ↦ Finset.sum_coe_sort _ (B m))
  calc
    _ = ∑ gp, L gp := by
      rw [Fintype.sum_sigma L]
      change _ = ∑ g : G, ∑ p : BinaryForwardPath hK g, C (binaryPieriEndpoint hK g p)*W g.1.val g.2.val
      simp_rw [← Finset.sum_mul]
      have hsum (g : G) : (∑ p : BinaryForwardPath hK g, C (binaryPieriEndpoint hK g p)) =
          (binaryCommonTailCoefficientInt tail i j g.2.val : ℝ) := (binaryPieri_forward_sum hK tail g).symm
      simp_rw [hsum]
      exact (hgroups i j _).symm
    _ ≤ ∑ gp, R gp := by
      apply Finset.sum_le_sum_of_injOn (binaryPieriAssignment hK)
        (binaryPieriAssignment_injective hK).injOn (Finset.subset_univ _)
      · intro gp _
        let g := binaryPieriEndpoint hK gp.1 gp.2
        have hσ₀ := (binaryPartitionSet_mem_iff.mp (Finset.mem_filter.mp gp.2.2.property).1).2
        have he := binaryPieriEndpoint_first hK gp.1 gp.2
        have hT' : T g = binaryStandardCount ⟨gp.2.2.val,hσ₀⟩ := by
          apply congrArg binaryStandardCount
          exact Subtype.ext he
        apply mul_le_mul_of_nonneg_left _ (hC g)
        change W gp.1.1.val gp.1.2.val ≤ ε*((binaryStandardCount ⟨gp.1.2.val ⟨0,hK⟩,_⟩ : ℝ)/
          (T g : ℝ))*P g.1.val g.2.val
        rw [hT']
        exact hW gp.1.1.val gp.1.1.property gp.1.2.val gp.1.2.property gp.2.1.val
          (Finset.mem_filter.mp gp.2.1.property).1 gp.2.2.val (Finset.mem_filter.mp gp.2.2.property).1
          (Finset.mem_filter.mp gp.2.1.property).2 (Finset.mem_filter.mp gp.2.2.property).2 hσ₀
      · intro gp _ _
        have hp := hP gp.1.1.val gp.1.1.property gp.1.2.val gp.1.2.property
        unfold R
        exact mul_nonneg (hC gp.1) (mul_nonneg (mul_nonneg hε (by positivity)) hp)
    _ ≤ _ := by
      rw [Fintype.sum_sigma R]
      have hlimit : (∑ g : G₀, ∑ p : BinaryReversePath hK g i j, R ⟨g,p⟩) ≤
          ∑ g : G₀, ε*(C g*P g.1.val g.2.val) := by
        apply Finset.sum_le_sum
        intro g _
        let coeff := C g*ε*P g.1.val g.2.val/(T g : ℝ)
        have hp := hP g.1.val g.1.property g.2.val g.2.property
        have hc : 0 ≤ coeff := div_nonneg (mul_nonneg (mul_nonneg (hC g) hε) hp) (hT g).le
        have hSum := binaryPieri_reverse_sum (i := i) (j := j) hK g (binaryGroupFirstShape hK g).property
        calc
          _ = coeff*(∑ p : BinaryReversePath hK g i j, (binaryStandardCount
              ⟨p.2.val,((mem_verticalPredecessors _ _ _).1 p.2.property).sorted⟩ : ℝ)) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro p _
            unfold R coeff
            ring
          _ ≤ coeff*(T g : ℝ) := mul_le_mul_of_nonneg_left hSum hc
          _ = _ := by
            unfold coeff
            rw [div_mul_cancel₀ _ (hT g).ne']
            ring
      calc
        _ ≤ _ := hlimit
        _ = _ := by
          rw [← Finset.mul_sum]
          exact congrArg (ε*·) (hgroups 0 0
            (fun m rows ↦ (binaryCommonTailCoefficientInt tail 0 0 rows : ℝ)*P m rows))

end Foulkes.FixedScale
