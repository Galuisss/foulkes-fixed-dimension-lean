import Foulkes.Transition.ActiveGapReal.BoundedWindow
import Foulkes.Transition.Assembly.Range

namespace Foulkes.FixedScale.Transition.ActiveGapReal

open Real Finset Filter Topology Spatial
open ActiveReal (Centered)
open Assembly (Near)
open scoped Classical
noncomputable section

variable {r : ℕ}

/-- For bounded color scale, use the target point in the near range and
a separately centered source point in the distant range. -/
theorem bounded_active_gain (s : CaseSequence r) (Y : ℕ → Sample r)
    (ha : Tendsto (fun t => (s t).a) atTop atTop) (hn : ∀ t, (s t).Normal)
    (hm : Tendsto (fun t => (s t).m/((s t).a:ℝ)^2) atTop (𝓝 0))
    (hlog : UpperBound (fun t => (s t).hScale) (fun t => log ((s t).a:ℝ)))
    (hk : UpperBound (fun t => (s t).scale) (fun t => (s t).k))
    {B₀ : ℝ} (hB₀ : 0 < B₀) (hB : ∀ᶠ t in atTop, colorScale (s t) ≤ B₀)
    {M : ℝ} (hM : 0 ≤ M)
    (hcenters : ∀ᶠ t in atTop, ∀ j d, (s t).a ≤ j → j ≤ (s t).b → (s t).a ≤ d →
      ∃ x : Sample r, Centered (s t) j d x ∧ -M ≤ x.u ∧ x.u < 0)
    (hpole : ∀ ε > (0:ℝ), ∀ᶠ t in atTop, ∀ j d x, Centered (s t) j d x →
      j ≤ (s t).b → (s t).a ≤ d → ((s t).a:ℝ)^(-ε) ≤ 1-exp x.u)
    (hY : ∀ᶠ t in atTop, Centered (s t) (s t).b (s t).a (Y t) ∧
      -M ≤ (Y t).u ∧ (Y t).u < 0) :
    ∃ c > (0:ℝ), ∀ᶠ t in atTop, ∃ z : Sample r, (Near (s t) → z = Y t) ∧
      c*(((s t).b-(s t).a:ℕ):ℝ)*((s t).a:ℝ)^(-(1/64:ℝ)) ≤
      finiteAction (s t) (s t).b (s t).a (Y t).u (Y t).z.v -
        finiteAction (s t) (s t).a (s t).b z.u z.z.v := by
  have hp := hpole (1/64) (by norm_num)
  obtain ⟨κ,hκ,hcontrol⟩ := eventually_bounded_control s ha hn hm hlog hk hB₀ hB hM hp
  let c := 1-exp (-κ/2)
  have hc : 0 < c := sub_pos.mpr (exp_lt_one_iff.mpr
    (div_neg_of_neg_of_pos (neg_neg_of_pos hκ) (by norm_num)))
  refine ⟨c,hc,?_⟩
  filter_upwards [hcenters,hY,hp,hcontrol] with t hcents hYt hpt hCt
  let q := s t
  let δ := (q.a:ℝ)^(-(1/64:ℝ))
  obtain ⟨ref,hcontrol'⟩ := hCt
  by_cases hNear : Near q
  · refine ⟨Y t,fun _ => rfl,?_⟩
    have hy := hcontrol' q.b q.a (Y t) hYt.1 q.a_le_b le_rfl le_rfl hYt.2.1
    have hnear : (-(Y t).z.v 0)*((q.b:ℝ)-q.a) ≤ κ/16 := by
      apply le_trans _ hy.near_width
      apply mul_le_mul_of_nonneg_left _ (neg_nonneg.mpr ((Y t).z.neg 0).le)
      rw [← Nat.cast_sub q.a_le_b]
      exact hNear
    have hg := bounded_near_gain q.a_le_b hκ (hy.proxy hYt.1.degree) hy.colors hnear
      (hy.shell_gap q.a le_rfl)
    have hδ : δ ≤ 1-exp (Y t).u := hpt q.b q.a (Y t) hYt.1 le_rfl le_rfl
    rw [Nat.cast_sub q.a_le_b]
    exact ((mul_le_mul_of_nonneg_left hδ
      (mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr q.a_le_b)) hc.le)).trans hg).trans_eq'
      (by unfold c; ring)
  · have hx (j : ℕ) (hj : j ∈ Icc q.a q.b) :
        ∃ x : Sample r, Centered q j q.a x ∧ -M ≤ x.u ∧ x.u < 0 := by
      obtain ⟨ha,hb⟩ := mem_Icc.mp hj
      exact hcents j q.a ha hb le_rfl
    have hy (j : ℕ) (hj : j ∈ Icc q.a q.b) :
        ∃ x : Sample r, Centered q q.a j x ∧ -M ≤ x.u ∧ x.u < 0 := by
      obtain ⟨ha,_⟩ := mem_Icc.mp hj
      exact hcents q.a j le_rfl q.a_le_b ha
    let x (j : ℕ) := if j=q.b then Y t else if h : j ∈ Icc q.a q.b then (hx j h).choose else Y t
    let y (j : ℕ) := if h : j ∈ Icc q.a q.b then (hy j h).choose else Y t
    have hx' (j : ℕ) (hj : j ∈ Icc q.a q.b) :
        Centered q j q.a (x j) ∧ -M ≤ (x j).u ∧ (x j).u < 0 := by
      unfold x
      split_ifs with h
      · subst j
        exact hYt
      · exact (hx j hj).choose_spec
    have hy' (j : ℕ) (hj : j ∈ Icc q.a q.b) :
        Centered q q.a j (y j) ∧ -M ≤ (y j).u ∧ (y j).u < 0 := by
      unfold y
      rw [dite_eq_left hj]
      exact (hy j hj).choose_spec
    refine ⟨y q.b,fun h => (hNear h).elim,?_⟩
    have hstep (j : ℕ) (hj : j ∈ Ico q.a q.b) :
        c*δ ≤ (finiteAction q (j+1) q.a (x (j+1)).u (x (j+1)).z.v-
          finiteAction q q.a (j+1) (y (j+1)).u (y (j+1)).z.v) -
          (finiteAction q j q.a (x j).u (x j).z.v-
            finiteAction q q.a j (y j).u (y j).z.v) := by
      obtain ⟨hja,hjb⟩ := mem_Ico.mp hj
      have hj₀ := mem_Icc.mpr ⟨hja,hjb.le⟩
      have hj₁ := mem_Icc.mpr ⟨hja.trans (Nat.le_succ j),Nat.succ_le_of_lt hjb⟩
      have ht := hcontrol' (j+1) q.a (x (j+1)) (hx' _ hj₁).1
        (mem_Icc.mp hj₁).1 (mem_Icc.mp hj₁).2 le_rfl (hx' _ hj₁).2.1
      have hs := hcontrol' q.a j (y j) (hy' _ hj₀).1 le_rfl q.a_le_b hja (hy' _ hj₀).2.1
      have hlogs : log (colorFactor (y j).z.v) ≤ log (colorFactor (x (j+1)).z.v)+κ/16 := by
        have hh : |log (colorFactor (y j).z.v)-log (colorFactor (x (j+1)).z.v)| ≤ κ/16 := by
          have he := abs_sub_le (log (colorFactor (y j).z.v)) (log (colorFactor ref.v))
            (log (colorFactor (x (j+1)).z.v))
          rw [abs_sub_comm (log (colorFactor ref.v))] at he
          exact (he.trans (add_le_add hs.color_close ht.color_close)).trans_eq (by ring)
        linarith only [hh,le_abs_self (log (colorFactor (y j).z.v)-
          log (colorFactor (x (j+1)).z.v))]
      have hcolors : colorFactor (y j).z.v ≤ exp (κ/16)*colorFactor (x (j+1)).z.v := by
        have hh := exp_le_exp.mpr hlogs
        rw [exp_log (colorFactor_pos hs.colors),exp_add,exp_log (colorFactor_pos ht.colors)] at hh
        exact hh.trans_eq (mul_comm _ _)
      have hhead : ((j:ℝ)+1)*((y j).z.v 0-(x (j+1)).z.v 0) ≤ κ/16 := by
        have hjb' : (j:ℝ) ≤ q.b := Nat.cast_le.mpr hjb.le
        have he := abs_sub_le ((y j).z.v 0) (ref.v 0) ((x (j+1)).z.v 0)
        rw [abs_sub_comm (ref.v 0)] at he
        have hh := (le_abs_self ((y j).z.v 0-(x (j+1)).z.v 0)).trans he
        have hg := mul_le_mul_of_nonneg_left hh (show 0 ≤ (j:ℝ)+1 by positivity)
        have hsum := mul_le_mul_of_nonneg_right
          (show (j:ℝ)+1 ≤ (q.b:ℝ)+1 by linarith only [hjb'])
          (show 0 ≤ |(y j).z.v 0-ref.v 0|+|(x (j+1)).z.v 0-ref.v 0| by positivity)
        linarith only [hg,hsum,hs.head_close,ht.head_close]
      have hp' := ht.proxy (hx' _ hj₁).1.degree
      rw [Nat.cast_add,Nat.cast_one] at hp'
      have hgain := bounded_adjacent_gain hja (hx' _ hj₀).1 (hy' _ hj₁).1 hp'
        hs.colors hhead hcolors (hs.shell_gap j hja)
      have hδ : δ ≤ 1-exp (x (j+1)).u := hpt (j+1) q.a (x (j+1)) (hx' _ hj₁).1
        (mem_Icc.mp hj₁).2 le_rfl
      exact (mul_le_mul_of_nonneg_left hδ hc.le).trans hgain
    have hh := bounded_path_gain q.a_le_b x y (fun j hj => (hx' j hj).1)
      (fun j hj => (hy' j hj).1) hstep
    have hxb : x q.b = Y t := by simp [x]
    rw [hxb] at hh
    rw [Nat.cast_sub q.a_le_b]
    exact (show c*((q.b:ℝ)-q.a)*δ = ((q.b:ℝ)-q.a)*(c*δ) by ring).trans_le hh

end
end Foulkes.FixedScale.Transition.ActiveGapReal
