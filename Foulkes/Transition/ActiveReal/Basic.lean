import Foulkes.FixedScale.Spatial.Regime
import Foulkes.FixedScale.ShiftSparse.Configuration
import Foulkes.Transition.PositiveCountGrid

namespace Foulkes.FixedScale.Transition.ActiveReal

open Finset Filter Topology Real Spatial Foulkes.Finite

noncomputable section

variable {r : ℕ}

def indices (q : Configuration r) : Fin (r+2) → ℕ :=
  youngShifted (fun i => q.rows i.succ)

def loads (q : Configuration r) : Fin (r+2) → ℝ :=
  fun i => (indices q i : ℝ)+1

structure Centered (q : Configuration r) (n d : ℕ) (x : Sample r) : Prop where
  degree : x.d = d
  index : x.L = indices q
  count : x.n = n
  mean : x.z.countMean = n

def positiveParts (r d : ℕ) : Finset (Atom (r+2) d) :=
  (parts (r+2) d 2).filter fun α => ∃ i : Fin (r+1), 0 < part α i.succ

def positiveMean (d : ℕ) (u : ℝ) (v : Fin (r+2) → ℝ) : ℝ :=
  mean (positiveParts r d) u v

abbrev Reference (q : Configuration r) := Saddle q.a (loads q) 0

def referenceMean (q : Configuration r) (z : Reference q) : ℝ :=
  positiveMean q.a 0 z.v

theorem loads_eq (q : Configuration r) : loads q = fun i => (indices q i : ℝ)+1 := by
  rfl

theorem loads_pos (q : Configuration r) (i : Fin (r+2)) : 1 ≤ loads q i :=
  le_add_of_nonneg_left (Nat.cast_nonneg _)

theorem indices_strict (q : Configuration r) : StrictAnti (indices q) :=
  youngShifted_strictAnti _ (fun _ _ h => q.sorted (Fin.succ_le_succ_iff.mpr h))

theorem loads_strict (q : Configuration r) : StrictAnti (loads q) := by
  intro i j hij
  have h : (indices q j : ℝ) < indices q i := by exact_mod_cast indices_strict q hij
  change (indices q j : ℝ)+1 < (indices q i : ℝ)+1
  linarith

theorem loads_bounds (q : Configuration r) (i : Fin (r+2)) :
    (q.rows i.succ : ℝ) ≤ loads q i ∧ loads q i ≤ (q.rows i.succ : ℝ)+(r+2) := by
  rw [loads_eq]
  have h : weightStaircase (r+2) i+1 ≤ r+2 := by
    have := i.isLt
    unfold weightStaircase
    omega
  simp only [indices, youngShifted, Nat.cast_add]
  have h' : (weightStaircase (r+2) i : ℝ)+1 ≤ r+2 := by exact_mod_cast h
  constructor
  · have hz : (0:ℝ) ≤ weightStaircase (r+2) i := Nat.cast_nonneg _
    linarith
  · linarith

theorem loads_head (q : Configuration r) : loads q 0 = q.m+(r+2) := by
  rw [loads_eq]
  simp [indices, youngShifted, weightStaircase, Configuration.m]
  ring

theorem loads_scale (q : Configuration r) :
    ∃ Q, Scale (loads q) Q ∧ q.scale ≤ Q ∧ Q ≤ (r+3:ℝ)*q.scale := by
  obtain ⟨Q,hQ⟩ := scale_exists (fun i => (zero_le_one.trans (loads_pos q i)))
  exact ⟨Q,hQ,(configuration_scale q).below hQ (fun i => (loads_bounds q i).1)
    (fun i => zero_le_one.trans (loads_pos q i)),
    ShiftSparse.shiftedLoads_le_scale q hQ (fun i => by simp [loads,indices,ShiftSparse.shiftedLoads])⟩

theorem Centered.loads {q : Configuration r} {n d : ℕ} {x : Sample r}
    (h : Centered q n d x) : x.w = ActiveReal.loads q := by
  rw [loads_eq,← h.index]
  rfl

theorem eventually_regular {s : CaseSequence r}
    (ha : Tendsto (fun t => (s t).a) atTop atTop) (hn : ∀ t, (s t).Normal)
    (hm : Tendsto (fun t => (s t).m / ((s t).a:ℝ)^2) atTop (𝓝 0))
    (M : ℝ) :
    ∀ᶠ t in atTop, ∀ d ≥ (s t).a, Regular d (loads (s t)) M := by
  have ha' : Tendsto (fun t => ((s t).a:ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R:=ℝ)).comp ha
  have hconst : Tendsto (fun t => (r+2:ℝ)/((s t).a:ℝ)^2) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero,Function.comp_apply,Pi.inv_apply] using
      (((tendsto_pow_atTop (α:=ℝ) (by decide : 2 ≠ 0)).comp ha').inv_tendsto_atTop).const_mul (r+2:ℝ)
  have hload : Tendsto (fun t => loads (s t) 0/((s t).a:ℝ)^2) atTop (𝓝 0) := by
    simpa only [loads_head,add_div,zero_add] using hm.add hconst
  filter_upwards [ha'.eventually_ge_atTop (2*buffer r),ha'.eventually_ge_atTop ((2:ℝ)^(r+3)),
    hload.eventually (gt_mem_nhds (endpoint_pos r M))] with t hb hl hu
  intro d hd
  have hd' : ((s t).a:ℝ) ≤ d := by exact_mod_cast hd
  refine ⟨hb.trans hd',loads_pos _,loads_strict _,?_,?_⟩
  · rw [loads_head]
    linarith only [hl,(hn t).1,Nat.cast_nonneg (α:=ℝ) r]
  · refine ((div_lt_iff₀ (sq_pos_of_pos (s t).a_pos)).mp hu).trans_le ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (s t).a_pos.le hd' 2) (endpoint_pos r M).le

theorem sample_of_crossing {q : Configuration r} {n d : ℕ} {M u : ℝ}
    (h : Regular d (loads q) M) (hu : u ∈ Set.Icc (-M) (0:ℝ))
    (hlo : ∀ z : Saddle d (loads q) (-M), z.countMean ≤ n)
    (hhi : ∀ z : Saddle d (loads q) u, (n:ℝ) ≤ z.countMean) :
    ∃ x : Sample r, Centered q n d x ∧ x.u ∈ Set.Icc (-M) u := by
  let lo : Set.Icc (-M) u := ⟨_,Set.left_mem_Icc.mpr hu.1⟩
  let hi : Set.Icc (-M) u := ⟨_,Set.right_mem_Icc.mpr hu.1⟩
  let : PreconnectedSpace (Set.Icc (-M) u) := Subtype.preconnectedSpace isPreconnected_Icc
  obtain ⟨t,z,hz⟩ := crossing (p:=fun _ => loads q) (a:=fun t : Set.Icc (-M) u => t.val)
    (f:=fun _ => (n:ℝ)) (lo:=lo) (hi:=hi) continuous_const continuous_subtype_val continuous_const
    (fun _ => h) (fun t => ⟨t.property.1,t.property.2.trans hu.2⟩) hlo hhi
  exact ⟨⟨d,indices q,t,n,z⟩,⟨rfl,rfl,rfl,hz⟩,t.property⟩

end
end Foulkes.FixedScale.Transition.ActiveReal
