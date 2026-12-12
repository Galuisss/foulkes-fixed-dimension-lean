import Foulkes.FixedScale.ShiftSparse.SelectionSequence
import Foulkes.FixedScale.Uncapped.Regime

namespace Foulkes.FixedScale.ShiftSparse

open Finset Filter Topology Real Foulkes.Finite Parts Spatial

noncomputable section

/-- In the sparse comparable-row branch the second and third rows are
comparable, and the third row is at least a fixed multiple of `a`. -/
theorem comparable_rows {r : ℕ} (x : Configuration r) (j : ℕ) {K : ℝ}
    (hn : x.Normal) (hj : j < min x.b x.second)
    (hcap : x.a ≤ 3*(Uncapped.radialDegree x j+x.tail))
    (hd : (Uncapped.radialDegree x j:ℝ) ≤ K*x.k) :
    (x.a:ℝ) ≤ (3*(K+(r:ℝ)+1))*x.k ∧
      x.m ≤ (4*(K+(r:ℝ)+1))*x.k := by
  have hcap' : (x.a:ℝ) ≤ 3*((Uncapped.radialDegree x j:ℝ)+x.tail) := by exact_mod_cast hcap
  have J : (x.a:ℝ) ≤ (3*(K+(r:ℝ)+1))*x.k := by
    nlinarith only [hcap',hd,x.tail_le]
  have hdj : x.second = Uncapped.radialDegree x j+(j+1) := by
    unfold Uncapped.radialDegree
    exact (Nat.sub_add_cancel (Nat.succ_le_of_lt (lt_of_lt_of_le hj (min_le_right _ _)))).symm
  have hb : ((j+1:ℕ):ℝ) ≤ x.b := by exact_mod_cast Nat.succ_le_of_lt (lt_of_lt_of_le hj (min_le_left _ _))
  have hm : x.m = (Uncapped.radialDegree x j:ℝ)+((j+1:ℕ):ℝ) := by exact_mod_cast hdj
  exact ⟨J,by nlinarith only [J,hm,hb,hd,x.b_le hn]⟩

theorem shiftedLoads_le_scale {r : ℕ} (x : Configuration r) {w : Fin (r+2) → ℝ} {R : ℝ}
    (hs : Scale w R) (hw : ∀ i, w i ≤ shiftedLoads (fun j ↦ x.rows j.succ) i) :
    R ≤ (r+3:ℝ)*x.scale := by
  have hx := configuration_scale x
  have hc : 0 < (r+3:ℝ)*x.scale := mul_pos (by positivity) hx.pos
  by_contra! h
  have hAt (i : Fin (r+2)) : w i ≤ (x.rows i.succ:ℝ)+(r+2:ℝ) := by
    refine (hw i).trans ?_
    have ht : weightStaircase (r+2) i+1 ≤ r+2 := by
      have hi := i.isLt
      unfold weightStaircase
      omega
    unfold shiftedLoads youngShifted
    push_cast
    have hh : (weightStaircase (r+2) i:ℝ)+1 ≤ r+2 := by exact_mod_cast ht
    linarith only [hh]
  have hdiv (i : Fin (r+2)) : w i/R ≤ max 1 ((x.rows i.succ:ℝ)/x.scale) := by
    let B := max 1 ((x.rows i.succ:ℝ)/x.scale)
    have hB : 0 ≤ B := zero_le_one.trans (le_max_left _ _)
    have hB₀ : 1 ≤ B*x.scale := hx.ge.trans (le_mul_of_one_le_left hx.pos.le (le_max_left _ _))
    have hB₁ : (x.rows i.succ:ℝ) ≤ B*x.scale := (div_le_iff₀ hx.pos).mp (le_max_right _ _)
    apply (div_le_iff₀ hs.pos).mpr
    have hB₂ : (r+2:ℝ) ≤ (r+2:ℝ)*(B*x.scale) := le_mul_of_one_le_right (by positivity) hB₀
    calc
      _ ≤ (x.rows i.succ:ℝ)+(r+2:ℝ) := hAt i
      _ ≤ (r+3:ℝ)*(B*x.scale) := by linarith only [hB₁,hB₂]
      _ ≤ _ := (show (r+3:ℝ)*(B*x.scale) = B*((r+3:ℝ)*x.scale) by ring) ▸
        mul_le_mul_of_nonneg_left h.le hB
  have hp : sizeProduct w R ≤ sizeProduct (fun j ↦ (x.rows j.succ:ℝ)) x.scale :=
    prod_le_prod₀ (fun _ _ ↦ zero_le_one.trans (le_max_left _ _))
      (fun i _ ↦ max_le (le_max_left _ _) (hdiv i))
  rw [← hs.eq,← hx.eq] at hp
  exact h.not_ge (hp.trans (le_mul_of_one_le_left hx.pos.le (by linarith only [Nat.cast_nonneg (α:=ℝ) r])))

/-- Bounds uniform along any legal row lift. -/
theorem row_lift_geometry {r : ℕ} (x : Configuration r) {σ : Fin (r+2) → ℕ} {k : ℕ}
    (hσ : Horizontal (fun i ↦ x.rows i.succ) σ k)
    (i : Fin (r+2)) {t : ℝ} (ht : 0 ≤ t) (hcap : t ≤ (x.rows i.succ-σ i : ℕ)) :
    let w := lift (shiftedLoads σ) i t
    let R := liftScale (shiftedLoads σ) i t
    let A := w 0/R
    x.k ≤ w 0 ∧ w 0 ≤ x.m+(r+2:ℝ) ∧
      R ≤ (r+3:ℝ)*x.scale ∧ w 0 ≤ A^(r+3) ∧ A^2 ≤ w 0 := by
  intro w R A
  have hp (j) := shiftedLoads_real_lift_bounds hσ i ht hcap j
  have hs := liftScale_spec_of_nonneg (shiftedLoads_pos σ) i ht
  refine ⟨(shiftedLoads_first_ge_third x hσ).trans (hp 0).1,(hp 0).2.trans ?_,
    shiftedLoads_le_scale x hs (fun j ↦ (hp j).2),hs.head_ratio_power
      (shiftedLoads_real_lift_strict hσ i ht hcap).antitone ((shiftedLoads_pos σ 0).trans (hp 0).1),?_⟩
  · unfold shiftedLoads youngShifted weightStaircase
    simp
    change x.m+((r:ℝ)+1)+1 ≤ x.m+((r:ℝ)+2)
    linarith
  · change (w 0/R)^2 ≤ w 0
    rw [div_pow,div_le_iff₀ (sq_pos_of_pos hs.pos)]
    exact (show w 0^2 = w 0*w 0 by ring) ▸
      mul_le_mul_of_nonneg_left (hs.square 0) (zero_le_one.trans ((shiftedLoads_pos σ 0).trans (hp 0).1))

end
end Foulkes.FixedScale.ShiftSparse
