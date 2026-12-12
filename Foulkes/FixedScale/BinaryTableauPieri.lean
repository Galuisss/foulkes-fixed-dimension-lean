import Foulkes.FixedScale.BinaryTableauRows
import Foulkes.Parts.VerticalPieri

open scoped BigOperators

namespace Foulkes.FixedScale

open Parts

/-- The standard-tableau weights of the actual dual Pieri
predecessors sum to at most the weight of the endpoint. -/
theorem binary_standardCount_sum_verticalPredecessors_le {K : ℕ} (μ : Fin K → ℕ)
    (hμ : Antitone μ) (p : ℕ) :
    (∑ ρ : ↥(verticalPredecessors μ p), binaryStandardCount
      ⟨ρ.val,((mem_verticalPredecessors μ ρ.val p).mp ρ.property).sorted⟩) ≤
      binaryStandardCount ⟨μ,hμ⟩ := by
  let P := verticalPredecessors μ p
  let e : ↥P ↪ { rows : Fin K → ℕ // Antitone rows } :=
    ⟨fun ρ ↦ ⟨ρ.val,((mem_verticalPredecessors μ ρ.val p).mp ρ.property).sorted⟩,
      fun _ _ h ↦ Subtype.ext (congrArg (fun v : { rows : Fin K → ℕ // Antitone rows } ↦ v.val) h)⟩
  let S := (Finset.univ : Finset ↥P).map e
  calc
    _ = ∑ ρ ∈ S, binaryStandardCount ρ := (Finset.sum_map _ e _).symm
    _ ≤ _ := by
      apply binary_standardCount_sum_rows_le (p := p)
      intro ρ hρ
      obtain ⟨τ,_,rfl⟩ := Finset.mem_map.mp hρ
      have hV := (mem_verticalPredecessors μ τ.val p).mp τ.property
      exact ⟨hV.below,hV.size⟩

/-- The two vertical strips used in the binary coefficient expansion
have total initial tableau weight at most the final shape's weight. -/
theorem binary_standardCount_sum_verticalPredecessors_two_steps_le {K : ℕ} (μ : Fin K → ℕ)
    (hμ : Antitone μ) (i j : ℕ) :
    (∑ τ : ↥(verticalPredecessors μ i), ∑ ρ : ↥(verticalPredecessors τ.val j), binaryStandardCount
      ⟨ρ.val,((mem_verticalPredecessors τ.val ρ.val j).mp ρ.property).sorted⟩) ≤
      binaryStandardCount ⟨μ,hμ⟩ := by
  calc
    _ ≤ ∑ τ : ↥(verticalPredecessors μ i), binaryStandardCount
        ⟨τ.val,((mem_verticalPredecessors μ τ.val i).mp τ.property).sorted⟩ := by
      apply Finset.sum_le_sum
      intro τ _
      exact binary_standardCount_sum_verticalPredecessors_le τ.val
        ((mem_verticalPredecessors μ τ.val i).mp τ.property).sorted j
    _ ≤ _ := binary_standardCount_sum_verticalPredecessors_le μ hμ i

end Foulkes.FixedScale
