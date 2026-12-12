import Foulkes.FixedScale.ShiftSparse.Picked

namespace Foulkes.FixedScale.ShiftSparse

open Finset Filter Topology Real Parts Spatial Foulkes.Finite

noncomputable section

variable {r : ℕ} {x : ℕ → Configuration r} {j : ℕ → ℕ}

namespace RowPlan
variable {x₀ : Configuration r} {j₀ : ℕ} (p : RowPlan x₀ j₀) (q : p.Pick 1)

theorem pick_mem : ((q.n:ℕ):ℝ) ∈ Set.Icc (0:ℝ) p.upper :=
  ⟨Nat.cast_nonneg _,(Nat.floor_le q.nonneg).trans q.inside.2⟩

theorem pick_cap : q.n ≤ x₀.rows p.i.succ-p.σ p.i := q.cap (μ:=fun i ↦ x₀.rows i.succ) (min_le_right _ _)

theorem pick_le : q.n ≤ x₀.a := Nat.cast_le.mp ((p.pick_mem q).2.trans (min_le_left _ _))

theorem pick_geometry (hg : ∀ t ∈ Set.Icc (0:ℝ) p.upper,
    let w := lift (shiftedLoads p.σ) p.i t
    let R := liftScale (shiftedLoads p.σ) p.i t
    let A := w 0/R
    x₀.k ≤ w 0 ∧ w 0 ≤ (x₀.a:ℝ)^(7/4:ℝ) ∧ R ≤ (r+3:ℝ)*x₀.scale ∧
      (x₀.a:ℝ)^(headExponent r) ≤ A ∧ A ≤ (x₀.a:ℝ)^(7/8:ℝ)) :
    x₀.k ≤ shiftedLoads q.rho 0 ∧ shiftedLoads q.rho 0 ≤ (x₀.a:ℝ)^(7/4:ℝ) ∧
      q.scale ≤ (r+3:ℝ)*x₀.scale ∧ (x₀.a:ℝ)^(headExponent r) ≤ q.A ∧ q.A ≤ (x₀.a:ℝ)^(7/8:ℝ) := by
  unfold Pick at q
  unfold RoundedCount.A RoundedCount.scale
  rw [RoundedCount.rho,shiftedLoads_lift]
  exact hg _ (p.pick_mem q)

end RowPlan

/-- The count selected by the crossing realizes the row gain and has room
for the translation layer in the exact comparison. -/
theorem picked_gain_room (p : ∀ n, RowPlan (x n) (j n)) (q : ∀ n, (p n).Pick 1)
    (ha : Tendsto (fun n ↦ (x n).a) atTop atTop)
    (hR : Tendsto (fun n ↦ (x n).scale/((x n).a:ℝ)) atTop (𝓝 0))
    (hRows : ∃ J D : ℝ, 1 ≤ J ∧ 1 ≤ D ∧
      ∀ᶠ n in atTop, ((x n).a:ℝ) ≤ J*(x n).k ∧ (x n).m+(r+2:ℝ) ≤ D*(x n).k) :
    ∃ g : ℝ, 0 < g ∧ ∀ᶠ n in atTop,
      2*(x n).tailSize + (1+(r+2))*(x n).a ≤ (q n).n*(x n).a ∧
      g*max (q n).A ((q n).scale/(q n).A) ≤ (q n).n*(-(q n).z.v (p n).i) := by
  unfold RowPlan.Pick at q
  have hGeom := (eventual_comparable_geometry x j p ha hR hRows).mono fun n h ↦ (p n).pick_geometry (q n) h
  obtain ⟨J,D,hJ,hD,hRows⟩ := hRows
  let a (n : ℕ) : ℝ := (x n).a
  let f := Saddle.floorConstant r 1
  let b := 1+Saddle.lowerConstant r 1*(2:ℝ)^(r+2)
  let c := 2*(D+(r+1:ℝ))
  have hf : 0 < f := Saddle.floorConstant_pos r 1
  have hb : 0 < b := by unfold b; have := Saddle.lowerConstant_pos r 1; positivity
  have hc : 0 < c := by unfold c; linarith only [hD,Nat.cast_nonneg (α:=ℝ) r]
  have ha' : Tendsto a atTop atTop := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp ha
  have hk : Tendsto (fun n ↦ (x n).k) atTop atTop := tendsto_atTop_mono' (f₁:=fun n ↦ a n/J) atTop
    (hRows.mono fun n h ↦ (div_le_iff₀ (zero_lt_one.trans_le hJ)).mpr (by simpa only [a,mul_comm] using h.1))
    (ha'.atTop_div_const (zero_lt_one.trans_le hJ))
  have hS : Tendsto (fun n ↦ (q n).scale) atTop atTop := by
    apply tendsto_atTop_mono' (f₁:=fun n ↦ √((x n).k)) atTop _ (tendsto_sqrt_atTop.comp hk)
    filter_upwards [hGeom] with n hn
    rw [sqrt_le_iff]
    exact ⟨(q n).scale_spec.pos.le,hn.1.trans ((q n).scale_spec.square 0)⟩
  have hSA : Tendsto (fun n ↦ (q n).scale/a n) atTop (𝓝 0) := by
    have he := hR.const_mul (r+3:ℝ)
    rw [mul_zero] at he
    apply squeeze_zero' _ _ he
    · exact Eventually.of_forall fun n ↦ div_nonneg (q n).scale_spec.pos.le (x n).a_pos.le
    · filter_upwards [hGeom] with n hn
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hn.2.2.1 (x n).a_pos.le
  refine ⟨f/(2*(2*D*b)),div_pos hf (by linarith only [mul_pos (zero_lt_one.trans_le hD) hb]),?_⟩
  filter_upwards [hGeom,hRows,hS.eventually_ge_atTop (4*(r+4:ℝ)/f),
    hSA.eventually (gt_mem_nhds (show 0 < f/(4*c) by positivity))] with n hg hr hS₀ hSA₀
  let y := q n
  let R := y.scale
  have hR₀ : 0 < R := y.scale_spec.pos
  have hroom₀ := (div_le_iff₀ hf).mp hS₀
  have hcount := y.count_lower
  have hn : f/2*R ≤ y.n := by
    have h := Nat.cast_nonneg (α:=ℝ) r
    linarith only [hroom₀,hcount,h]
  have hroom₁ : (x n).tailSize = (x n).second+(x n).tail := by rw [Configuration.tailSize,Fin.sum_univ_succ,Configuration.tail]
  have hroom₂ : 2*((x n).tailSize:ℝ) ≤ c*(x n).k := by
    rw [hroom₁,Nat.cast_add]
    change 2*((x n).m + (x n).tail) ≤ _
    unfold c
    linarith only [(x n).tail_le,hr.2,Nat.cast_nonneg (α:=ℝ) r]
  have hroom₃ : (x n).k ≤ R^2 := hg.1.trans (y.scale_spec.square 0)
  have hSA₁ := (div_le_iff₀ (x n).a_pos).mp hSA₀.le
  have hroom₄ : c*R^2 ≤ (f/4*R)*a n := by
    have hh := mul_le_mul_of_nonneg_right hSA₁ (show 0 ≤ c*R by positivity)
    have he : f/(4*c)*a n*(c*R) = (f/4*R)*a n := by field_simp [hc.ne']
    rw [he] at hh
    nlinarith only [hh]
  have hroom₅ : (r+3:ℝ) ≤ f/4*R := by linarith only [hroom₀]
  constructor
  · have ht := (((hroom₂.trans (mul_le_mul_of_nonneg_left hroom₃ hc.le)).trans hroom₄))
    have hh := mul_le_mul_of_nonneg_right hroom₅ (x n).a_pos.le
    have hN := mul_le_mul_of_nonneg_right hn (x n).a_pos.le
    have he : 2*((x n).tailSize:ℝ)+(r+3:ℝ)*a n ≤ (y.n:ℝ)*a n := by
      linarith only [ht,hh,hN]
    exact_mod_cast (show 2*((x n).tailSize:ℝ)+((1+(r+2):ℕ):ℝ)*(x n).a ≤ (y.n:ℝ)*(x n).a from (by
      push_cast
      linarith only [he]))
  · have hcap := (p n).pick_cap y
    have hW₀ : shiftedLoads y.rho 0 ≤ (x n).m+(r+2:ℝ) := by
      have ht := row_lift_geometry (x n) (p n).strip (p n).i (t:=(y.n:ℝ)) (Nat.cast_nonneg _) (Nat.cast_le.mpr hcap)
      rw [RoundedCount.rho,shiftedLoads_lift]
      exact ht.2.1
    have hcase : (p n).i = 1 ∨ shiftedLoads y.rho 0 ≤ (2*D)*shiftedLoads y.rho 1 := by
      rcases (p n).gain with h|h
      · exact Or.inl h
      · apply Or.inr
        have hw : ((p n).σ 1:ℝ) ≤ shiftedLoads y.rho 1 := by
          unfold shiftedLoads youngShifted RoundedCount.rho rowLift
          push_cast
          split_ifs <;> linarith [Nat.cast_nonneg (α:=ℝ) (Foulkes.Finite.weightStaircase (r+2) (1:Fin (r+2))),Nat.cast_nonneg (α:=ℝ) y.n]
        have hh : (x n).k ≤ 2*((p n).σ 1:ℝ) := by exact_mod_cast h
        exact (hW₀.trans hr.2).trans ((mul_le_mul_of_nonneg_left
          (hh.trans (mul_le_mul_of_nonneg_left hw (by norm_num))) (zero_le_one.trans hD)).trans_eq (by ring))
    have he := gain_row_le y.z y.scale_spec y.regular.strict.antitone y.regular.lower
      ((zero_le_one.trans (shiftedLoads_pos _ _))) y.tilt.1 (show 0 < f/2 by positivity)
      (show 1 ≤ 2*D by linarith only [hD]) hn hcase
    have hs : 0 < 2*D*b := by positivity
    rw [div_mul_eq_mul_div,div_le_iff₀ (show 0 < 2*(2*D*b) by positivity)]
    change f*max y.A (y.scale/y.A) ≤ _
    have hh := mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2)
    change 2*(f/2*max y.A (y.scale/y.A)) ≤ _ at hh
    linarith only [hh]

end
end Foulkes.FixedScale.ShiftSparse
