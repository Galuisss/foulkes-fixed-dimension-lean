import Foulkes.Highest.Multiply
import Foulkes.TailStability.InnerDegree

namespace OAI.Problem346.FiniteCharacter.Highest
open Representation
open scoped Classical
noncomputable section
variable {n k d r : ℕ}

def row (r t : ℕ) (i : Fin (r+1)) : ℕ := if i = 0 then t else 0

theorem row_antitone (r t : ℕ) : Antitone (row r t) := by
  intro i j hij
  by_cases hj : j = 0
  · rw [show i = j from le_antisymm hij (hj.symm ▸ Fin.zero_le i)]
  · simp [row,hj]

theorem row_sum (r t : ℕ) : ∑ i, row r t i = t := by simp [row]

theorem row_pos (r k d : ℕ) : 0 < schurMultiplicity k d (row r (k*d)) := by
  rw [schur_finrank _ _ _ (row_antitone _ _) (row_sum _ _)]
  let w : Word (Fin k × Fin d) (row r (k*d)) :=
    ⟨fun _ => 0,fun j => by
      rw [content_count]
      by_cases hj : j = 0 <;> simp [row,hj,Ne.symm]⟩
  let v := Finsupp.single w (1:ℂ)
  have hv : v ∈ (space (Fin k × Fin d) (row r (k*d))).toSubmodule := by
    intro m _ hm
    have h : level (row r (k*d)) = 0 := by simp [level,row,mul_ite]
    omega
  have hf : (⟨v,hv⟩ : ↥(space _ _).toSubmodule) ∈ vectors k d (row r (k*d)) := by
    intro g
    apply Subtype.ext
    change Y _ _ g.val v = v
    have hfix : g.val • w = w := by apply Subtype.ext; rfl
    simp only [v,Y,youngPermutationRep,permutationRep_single,hfix]
  let u : ↥(vectors k d (row r (k*d))) := ⟨⟨v,hv⟩,hf⟩
  have hne : u ≠ 0 := fun h => one_ne_zero (α:=ℂ) (by
    have hz : v = 0 := congrArg (raw _ _ _) h
    simpa [v] using DFunLike.congr_fun hz w)
  have hp : 0 < Module.finrank ℂ (vectors k d (row r (k*d))) :=
    (Module.finrank_pos_iff_exists_ne_zero (R:=ℂ) (M:=↥(vectors k d (row r (k*d))))).mpr ⟨u,hne⟩
  exact_mod_cast hp

/-- Increasing the outer degree while adding all new boxes to the first row. -/
theorem schur_outer {N : ℕ} (l L : Fin (r+1) → ℕ) (hl : Antitone l)
    (sl : ∑ i, l i = n*d) (sL : ∑ i, L i = N*d)
    (htail : ∀ i : Fin r, l i.succ = L i.succ) (hn : n ≤ N) :
    schurMultiplicity n d l ≤ schurMultiplicity N d L := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  have he : l + row r (k*d) = L := by
    rw [Fin.sum_univ_succ] at sl
    rw [Fin.sum_univ_succ,add_mul] at sL
    simp_rw [htail] at sl
    funext i
    cases i using Fin.cases with
    | zero => simp only [Pi.add_apply,row,ite_true]; omega
    | succ i => simp [row,htail]
  simpa only [he] using schur_add hl (row_antitone _ _) sl (row_sum _ _) (row_pos r k d)

/-- Stability above a finite comparison at the same outer degree. -/
theorem compare_from_inner {a b D : ℕ} (l : Fin (r+1) → ℕ) (hl : Antitone l)
    (sl : ∑ i, l i = a*b) (ht : ∀ i : Fin r, l i.succ ≤ D)
    (hd : D ≤ b) (ha : r+1 ≤ a)
    (h : ∀ m : Fin (r+1) → ℕ, Antitone m → ∑ i, m i = a*D →
      schurMultiplicity a D m ≤ schurMultiplicity D a m) :
    schurMultiplicity a b l ≤ schurMultiplicity b a l := by
  let t := ∑ i : Fin r, l i.succ
  have ht' : t ≤ r * D := by
    simpa using (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => ht i))
  have hD := Nat.mul_le_mul_right D ha
  rw [add_mul,one_mul] at hD
  let m : Fin (r+1) → ℕ := Fin.cons (a*D-t) (fun i => l i.succ)
  have htail (i : Fin r) : m i.succ = l i.succ := Fin.cons_succ _ _ _
  have hm : ∑ i, m i = a*D := by
    rw [Fin.sum_univ_succ]
    simp_rw [htail]
    change a*D-t+t = _
    omega
  have hs : Antitone m := by
    intro i j hij
    cases j using Fin.cases with
    | zero => rw [show i = 0 from le_antisymm hij (Fin.zero_le i)]
    | succ j =>
      rw [htail]
      cases i using Fin.cases with
      | zero => exact (ht j).trans (show D ≤ a*D-t by omega)
      | succ i => rw [htail]; exact hl hij
  rw [← Foulkes.TailStability.schurMultiplicity_stable_inner m l hm sl htail
    (fun i => (htail i).trans_le (ht i)) hd]
  exact (h m hs hm).trans (schur_outer m l hs (hm.trans (Nat.mul_comm _ _))
    (sl.trans (Nat.mul_comm _ _)) htail hd)

end
end OAI.Problem346.FiniteCharacter.Highest
