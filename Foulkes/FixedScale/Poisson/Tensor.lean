import Foulkes.FixedScale.Poisson.Domination
import Foulkes.FixedScale.Diagonal.PoissonDet

namespace Foulkes.FixedScale.LargeBox
open Finset Real Filter Topology Saddle MeasureTheory Diagonal
open scoped Classical
noncomputable section
variable {r : ℕ} {s : CaseSequence r} {B : Finset (Fin (r+3))} {L : Fin (r+3) → ℕ}

theorem TailProfile.weyl_tensor (h : TailProfile s B L) (v : Phases r) :
    frozenLimit B L v =
      (∏ i : B, ∏ j ∈ univ.filter (fun j : B => i < j),
        (poissonPoint (L i) (v i) - poissonPoint (L j) (v j)) /
        ((poissonEta (L i):ℂ) - (poissonEta (L j):ℂ))) := by
  let f (i j : Fin (r+3)) := (poissonPoint (L i) (v i) - poissonPoint (L j) (v j)) /
        ((poissonEta (L i):ℂ) - (poissonEta (L j):ℂ))
  let g (i : Fin (r+3)) := ∏ j ∈ B, if i < j then f i j else 1
  have he : frozenLimit B L v = ∏ i ∈ B, g i := by
    have he (i) : (∏ j ∈ Ioi i, rootLimit B L v i j) = if i ∈ B then g i else 1 := by
      by_cases hi : i ∈ B
      · rw [ite_eq_left hi]
        have hs : (Ioi i) = B.filter (fun j => i < j) := by
          ext j
          simp only [mem_Ioi,mem_filter]
          exact ⟨fun hij => ⟨h.last hi hij.le,hij⟩,And.right⟩
        unfold g
        rw [← prod_filter,← hs]
        apply prod_congr rfl
        intro j _
        simp [rootLimit,hi,f,poissonPoint,poissonEta,tailPhase]
      simp [rootLimit,hi]
    simp only [frozenLimit,he,← prod_filter,filter_mem_eq_inter,univ_inter]
  rw [he,← prod_coe_sort B g]
  apply prod_congr rfl
  intro i _
  rw [prod_filter]
  exact (prod_coe_sort B (fun j => if i.val < j then f i j else 1)).symm

theorem poisson_mem {i} (L : Fin (r+3) → ℕ) (v : Phases r) :
    v i ∈ poissonArc (L i) ↔ |v i| ≤ π*√((L i:ℝ)+1) := by
  simp only [poissonArc,poissonEta,Set.mem_Icc,abs_le,neg_mul]

theorem poisson_product_rows (B : Finset (Fin (r+3))) (L : Fin (r+3) → ℕ) (v : Phases r) :
    (∏ i : B, poissonRow (L i) (v i)) =
      (window B L).indicator (fun v => ∏ i ∈ B, Complex.exp (atomPhase L v i)) v := by
  rw [prod_coe_sort B (fun i => poissonRow (L i) (v i))]
  by_cases hv : v ∈ window B L
  · rw [Set.indicator_of_mem hv]
    apply prod_congr rfl
    intro i hi
    rw [poissonRow,Set.indicator_of_mem ((poisson_mem L v).mpr (hv i hi))]
    simp [atomPhase,tailPhase,poissonEta]
  · rw [Set.indicator_of_notMem hv]
    change ¬∀ i ∈ B, _ at hv
    push Not at hv
    obtain ⟨i,hi,he⟩ := hv
    exact prod_eq_zero hi (Set.indicator_of_notMem (mt (poisson_mem L v).mp (not_le.mpr he)) _)

def gaussianPart (B : Finset (Fin (r+3))) (q : Phases r → ℝ) (v : Phases r) :=
  (exp (-q (blank B v)):ℂ)

theorem TailProfile.tensor (h : TailProfile s B L) (q : Phases r → ℝ) :
    poissonProduct B L q = (fun v => gaussianPart B q v *
      poissonTensor (fun i : B => L i) (fun i : B => v i)) := by
  funext v
  unfold poissonProduct poissonTensor gaussianPart
  rw [poisson_product_rows,← h.weyl_tensor v]
  by_cases hv : v ∈ window B L <;> simp [hv,mul_assoc]

end
end Foulkes.FixedScale.LargeBox
