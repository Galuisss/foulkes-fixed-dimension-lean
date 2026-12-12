import Foulkes.Parts.HorizontalLayers
import Foulkes.FixedScale.Spatial.Crossing

open scoped BigOperators
open Finset Filter Topology Foulkes.Finite

namespace Foulkes.FixedScale.ShiftSparse

open Parts

noncomputable section

def shiftedLoads {t : ℕ} (ρ : Fin t → ℕ) (i : Fin t) : ℝ :=
  ((youngShifted ρ i+1 : ℕ) : ℝ)

def rowLift {t : ℕ} (σ : Fin t → ℕ) (i : Fin t) (v : ℕ) (j : Fin t) : ℕ :=
  σ j+if j=i then v else 0

theorem rowLift_sum {t : ℕ} (σ : Fin t → ℕ) (i : Fin t) (v : ℕ) :
    (∑ j, rowLift σ i v j) = (∑ j, σ j)+v := by
  unfold rowLift
  rw [Finset.sum_add_distrib]
  simp

theorem horizontal_rowLift {t : ℕ} {μ σ : Fin (t+1) → ℕ} {k : ℕ}
    (h : Horizontal μ σ k) (i : Fin (t+1)) {v : ℕ} (hv : v ≤ μ i-σ i) :
    Horizontal μ (rowLift σ i v) (k-v) := by
  have hle (j : Fin (t+1)) : rowLift σ i v j ≤ μ j := by
    by_cases hj : j = i
    · subst j
      have := h.below i
      simp only [rowLift,ite_true]
      omega
    · simpa only [rowLift,ite_eq_right hj,add_zero] using h.below j
  have hσ (j : Fin (t+1)) : σ j ≤ rowLift σ i v j := Nat.le_add_right _ _
  have hInt (j : Fin t) : μ j.succ ≤ rowLift σ i v j.castSucc := (h.interlaces j).trans (hσ _)
  have hkv : v ≤ k := by
    have hs := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (t+1)))) (fun j _ ↦ hle j)
    rw [rowLift_sum] at hs
    have ht := h.size
    omega
  refine ⟨Fin.antitone_iff_succ_le.mpr (fun j ↦ (hle j.succ).trans (hInt j)),hle,hInt,?_⟩
  rw [rowLift_sum,add_assoc,Nat.add_sub_of_le hkv,h.size]

theorem exists_row_slack {t : ℕ} {μ σ : Fin (t+1) → ℕ} {k : ℕ} (h : Horizontal μ σ k) :
    ∃ i : Fin (t+1), k ≤ (t+1)*(μ i-σ i) := by
  let slack (i : Fin (t+1)) := μ i-σ i
  have hsum : (∑ i, σ i)+(∑ i, slack i) = ∑ i, μ i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ ↦ Nat.add_sub_of_le (h.below i))
  have hk : (∑ i, slack i) = k := Nat.add_left_cancel (hsum.trans h.size.symm)
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (t+1))) slack Finset.univ_nonempty
  refine ⟨i,?_⟩
  rw [← hk]
  calc
    _ ≤ ∑ _ : Fin (t+1), slack i := Finset.sum_le_sum hi
    _ = _ := by simp [slack]

theorem shiftedLoads_pos {t : ℕ} (σ : Fin t → ℕ) (i : Fin t) : 1 ≤ shiftedLoads σ i := by
  unfold shiftedLoads
  exact_mod_cast Nat.succ_pos _

theorem shiftedLoads_strict {t : ℕ} {σ : Fin t → ℕ} (hs : Antitone σ) :
    StrictAnti (shiftedLoads σ) := by
  intro i j hij
  have h := youngShifted_strictAnti _ hs hij
  unfold shiftedLoads
  exact_mod_cast Nat.add_lt_add_right h 1

theorem shiftedLoads_lift {r : ℕ} (σ : Fin (r+2) → ℕ) (i : Fin (r+2)) (v : ℕ) :
    shiftedLoads (rowLift σ i v) = Spatial.lift (shiftedLoads σ) i v := by
  funext j
  unfold shiftedLoads rowLift youngShifted Spatial.lift
  push_cast
  split_ifs <;> ring

/-- The real load prescription may vary through the entire legal
interval without collisions between the shifted row loads. -/
theorem shiftedLoads_real_lift_strict {r : ℕ} {μ σ : Fin (r+2) → ℕ} {k : ℕ} (h : Horizontal μ σ k)
    (i : Fin (r+2)) {v : ℝ} (hv : 0 ≤ v) (hcap : v ≤ (μ i-σ i : ℕ)) :
    StrictAnti (Spatial.lift (shiftedLoads σ) i v) := by
  let ρ (j : Fin (r+2)) : ℝ := (σ j : ℝ)+if j=i then v else 0
  have hlow (j : Fin (r+2)) : (σ j : ℝ) ≤ ρ j := le_add_of_nonneg_right (by
    split_ifs <;> first | assumption | exact le_rfl)
  have hhigh (j : Fin (r+2)) : ρ j ≤ μ j := by
    by_cases hj : j = i
    · subst j
      unfold ρ
      rw [ite_eq_left rfl]
      rw [Nat.cast_sub (h.below i)] at hcap
      linarith only [hcap]
    · unfold ρ
      rw [ite_eq_right hj,add_zero]
      exact_mod_cast h.below j
  have hρ : Antitone ρ := Fin.antitone_iff_succ_le.mpr fun j ↦
    (hhigh j.succ).trans ((by exact_mod_cast h.interlaces j : (μ j.succ : ℝ) ≤ σ j.castSucc).trans (hlow _))
  intro a b hab
  have hδ : (weightStaircase (r+2) b : ℝ) < weightStaircase (r+2) a := by
    have ha := a.isLt
    have hb := b.isLt
    change a.val < b.val at hab
    exact_mod_cast (show weightStaircase (r+2) b < weightStaircase (r+2) a by
      unfold weightStaircase
      omega)
  have he (j : Fin (r+2)) : Spatial.lift (shiftedLoads σ) i v j = ρ j+weightStaircase (r+2) j+1 := by
    unfold Spatial.lift shiftedLoads ρ youngShifted
    push_cast
    ring
  rw [he,he]
  linarith only [hρ hab.le,hδ]

theorem shiftedLoads_real_lift_bounds {r : ℕ} {μ σ : Fin (r+2) → ℕ} {k : ℕ} (h : Horizontal μ σ k)
    (i : Fin (r+2)) {v : ℝ} (hv : 0 ≤ v) (hcap : v ≤ (μ i-σ i : ℕ)) (j : Fin (r+2)) :
    shiftedLoads σ j ≤ Spatial.lift (shiftedLoads σ) i v j ∧
      Spatial.lift (shiftedLoads σ) i v j ≤ shiftedLoads μ j := by
  unfold Spatial.lift
  have hbase : shiftedLoads σ j ≤ shiftedLoads μ j := by
    unfold shiftedLoads youngShifted
    exact_mod_cast Nat.add_le_add_right (Nat.add_le_add_right (h.below j) _) _
  by_cases hj : j = i
  · subst j
    rw [ite_eq_left rfl]
    refine ⟨le_add_of_nonneg_right hv,?_⟩
    rw [Nat.cast_sub (h.below i)] at hcap
    unfold shiftedLoads youngShifted
    push_cast
    linarith only [hcap]
  · rw [ite_eq_right hj,add_zero]
    exact ⟨le_rfl,hbase⟩

theorem shiftedLoads_first_ge_third {r : ℕ} (x : Configuration r) {σ : Fin (r+2) → ℕ} {k : ℕ}
    (h : Horizontal (fun i ↦ x.rows i.succ) σ k) : x.k ≤ shiftedLoads σ 0 := by
  have h' : x.rows (0 : Fin (r+1)).succ.succ ≤ σ 0 := h.interlaces 0
  unfold shiftedLoads youngShifted
  exact_mod_cast (h'.trans (by omega : σ 0 ≤ σ 0+weightStaircase (r+2) 0+1))

/-- The continuous crossing argument accepts the tilt prescribed
by the current spatial scale along the row-lift interval. -/
theorem lift_to_adaptive_count {r d : ℕ} {w : Fin (r+2) → ℝ} {M : ℝ}
    (i : Fin (r+2)) {l m R₀ R₁ : ℝ} (hlm : l ≤ m)
    (u : ℝ → ℝ) (hu : ContinuousOn u (Set.Icc l m))
    (hu' : ∀ t ∈ Set.Icc l m, u t ∈ Set.Icc (-M) (0 : ℝ))
    (hr : ∀ t ∈ Set.Icc l m, Spatial.Regular d (Spatial.lift w i t) M)
    (hs₀ : Spatial.Scale (Spatial.lift w i l) R₀) (hs₁ : Spatial.Scale (Spatial.lift w i m) R₁)
    (hl : l ≤ Spatial.Saddle.floorConstant r M*R₀)
    (hm : (r+2:ℝ)*(1+Spatial.Saddle.lowerConstant r M*2^(r+2)*Spatial.lift w i m 0/R₁)*
      Real.log (2*((d:ℝ)+1))+2^(r+2)*Spatial.Saddle.volumeConstant r M*R₁*2 ≤ m) :
    ∃ t ∈ Set.Icc l m, ∃ y : Spatial.Saddle d (Spatial.lift w i t) (u t), y.countMean = t := by
  let lo : Set.Icc l m := ⟨l,Set.left_mem_Icc.mpr hlm⟩
  let hi : Set.Icc l m := ⟨m,Set.right_mem_Icc.mpr hlm⟩
  have hp : Continuous (fun t : Set.Icc l m ↦ Spatial.lift w i t.val) := by
    apply continuous_pi
    intro j
    unfold Spatial.lift
    split_ifs <;> fun_prop
  let : PreconnectedSpace (Set.Icc l m) := Subtype.preconnectedSpace isPreconnected_Icc
  obtain ⟨t,y,he⟩ := Spatial.crossing (p:=fun t : Set.Icc l m ↦ Spatial.lift w i t.val)
    (a:=fun t ↦ u t.val) (f:=fun t ↦ t.val) (lo:=hi) (hi:=lo) hp
    (continuousOn_iff_continuous_domRestrict.mp hu) continuous_subtype_val
    (fun t ↦ hr t t.property) (fun t ↦ hu' t t.property)
    (fun y ↦ (y.count_upper_log (hr _ hi.property).lower (hu' _ hi.property).1 hs₁).trans hm)
    (fun y ↦ hl.trans (y.count_lower (hr _ lo.property).lower (hu' _ lo.property).1 hs₀))
  exact ⟨t,t.property,y,he⟩

end
end Foulkes.FixedScale.ShiftSparse
