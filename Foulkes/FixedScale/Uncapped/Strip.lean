import Foulkes.Parts.ShiftComparison

open scoped BigOperators

namespace Foulkes.FixedScale.Uncapped

open Parts

private theorem exists_fin_counts {t : ℕ} (u : Fin t → ℕ) (k : ℕ)
    (h : k ≤ ∑ i, u i) : ∃ v : Fin t → ℕ, v ≤ u ∧ (∑ i, v i) = k := by
  induction t generalizing k with
  | zero =>
    have hk : k = 0 := by simpa using h
    exact ⟨0,fun i ↦ i.elim0,by simp [hk]⟩
  | succ t ih =>
    let q := min k (u 0)
    have hq : q ≤ k := min_le_left _ _
    have hq' : q ≤ u 0 := min_le_right _ _
    have ht : k-q ≤ ∑ i : Fin t, u i.succ := by
      rw [Fin.sum_univ_succ] at h
      unfold q
      omega
    obtain ⟨v,hv,hvt⟩ := ih (fun i ↦ u i.succ) (k-q) ht
    refine ⟨Fin.cons q v,?_ ,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact hq'
      | succ i => exact hv i
    · rw [Fin.sum_univ_succ,Fin.cons_zero]
      simp only [Fin.cons_succ,hvt,Nat.add_sub_of_le hq]

/-- A horizontal strip can be removed up to the length of the first row. -/
theorem horizontal_exists_of_head {t k : ℕ} {ν : Fin (t+1) → ℕ}
    (hν : Antitone ν) (hν₀ : k ≤ ν 0) : ∃ η : Fin (t+1) → ℕ, Horizontal ν η k := by
  let next : Fin (t+1) → ℕ := Fin.snoc (α := fun _ ↦ ℕ) (fun i : Fin t ↦ ν i.succ) 0
  have hnext (i : Fin (t+1)) : next i ≤ ν i := by
    cases i using Fin.lastCases with
    | last => simp [next]
    | cast i => simpa only [next,Fin.snoc_castSucc] using hν (Fin.castSucc_lt_succ (i := i)).le
  let gap (i : Fin (t+1)) := ν i-next i
  have hsum : (∑ i, gap i)+(∑ i, next i) = ∑ i, ν i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ ↦ Nat.sub_add_cancel (hnext i))
  have hnextsum : (∑ i, next i) = ∑ i : Fin t, ν i.succ := by
    rw [Fin.sum_univ_castSucc]
    simp [next]
  rw [hnextsum,Fin.sum_univ_succ ν] at hsum
  obtain ⟨v,hv,hvsum⟩ := exists_fin_counts gap k (by omega)
  let η (i : Fin (t+1)) := ν i-v i
  have hbelow (i : Fin (t+1)) : η i ≤ ν i := Nat.sub_le _ _
  have hηnext (i : Fin (t+1)) : next i ≤ η i := by
    have h := hv i
    change v i ≤ ν i-next i at h
    unfold η
    have hi := hnext i
    omega
  have hInter (i : Fin t) : ν i.succ ≤ η i.castSucc := by
    simpa only [next,Fin.snoc_castSucc] using hηnext i.castSucc
  refine ⟨η,⟨Fin.antitone_iff_succ_le.mpr (fun i ↦ (hbelow i.succ).trans (hInter i)),hbelow,hInter,?_⟩⟩
  rw [← hvsum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hi := (hv i).trans (Nat.sub_le _ _)
  exact Nat.sub_add_cancel hi

theorem horizontal_two_exists {t : ℕ} {ν : Fin (t+1) → ℕ}
    (hν : Antitone ν) (hν₀ : 2 ≤ ν 0) : ∃ η : Fin (t+1) → ℕ, Horizontal ν η 2 :=
  horizontal_exists_of_head hν hν₀

theorem configuration_horizontal_two_exists {r : ℕ} {x : Configuration r} (hn : x.Normal) :
    ∃ η : Fin (r+1) → ℕ, Horizontal (fun i ↦ x.rows i.succ.succ) η 2 := by
  apply horizontal_two_exists
  · exact fun i j hij ↦ x.sorted (Fin.succ_le_succ_iff.mpr (Fin.succ_le_succ_iff.mpr hij))
  · exact_mod_cast hn.2.1

end Foulkes.FixedScale.Uncapped
