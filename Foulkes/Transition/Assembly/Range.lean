import Foulkes.Transition.ActiveReal.Classification
import Foulkes.Transition.ActiveGapReal.Unbounded
import Foulkes.Transition.ActiveUpper.FarSequence

namespace Foulkes.FixedScale.Transition.Assembly
open Finset Filter Topology Real Spatial ActiveReal ActiveGapReal
noncomputable section
variable {r : ℕ} {q : CaseSequence r} {n : ℕ → ℕ} {s : ℕ → Sample r} {M : ℝ}

structure RangeData (q : CaseSequence r) : Prop where
  large : Tendsto (fun t => (q t).a) atTop atTop
  normal : ∀ t, (q t).Normal
  small : Tendsto (fun t => (q t).m/((q t).a:ℝ)^2) atTop (𝓝 0)
  colors : UpperBound (fun t => (q t).scale) (fun t => (q t).k)
  scale : UpperBound (fun t => (q t).scale) (fun t => (q t).a)
  horizon : UpperBound (fun t => (q t).hScale) (fun t => log (q t).a)

def Active (q : CaseSequence r) :=
  Tendsto (fun t => (q t).hScale/log (q t).a) atTop (𝓝 0) ∨
    (UpperBound (fun t => log (q t).a) (fun t => (q t).hScale) ∧ ReferenceActive q)

def Empty (q : CaseSequence r) :=
  ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ δ ≤ 1/8 ∧
    ∀ᶠ t in atTop, c*log (q t).a ≤ (q t).hScale ∧
      ∀ z : Reference (q t), referenceMean (q t) z ≤ (1-4*δ)*(q t).a

def Near (q : Configuration r) := ((q.b-q.a:ℕ):ℝ) ≤ (q.a:ℝ)^(1/16:ℝ)

def Strict (q : CaseSequence r) :=
  ∀ᶠ t in atTop, (q t).sourceMultiplicity < (q t).targetMultiplicity

variable {φ : ℕ → ℕ}

theorem RangeData.comp (h : RangeData q) (hφ : Tendsto φ atTop atTop) : RangeData (q ∘ φ) :=
  ⟨h.large.comp hφ,fun _ => h.normal _,h.small.comp hφ,h.colors.comp hφ,h.scale.comp hφ,
    h.horizon.comp hφ⟩

theorem Active.comp (h : Active q) (hφ : Tendsto φ atTop atTop) : Active (q ∘ φ) :=
  h.imp (fun hh => hh.comp hφ) fun hh =>
    ⟨hh.1.comp hφ,fun _ hp => hφ.eventually (hh.2 _ hp)⟩

theorem Empty.comp (h : Empty q) (hφ : Tendsto φ atTop atTop) : Empty (q ∘ φ) := by
  obtain ⟨c,δ,hc,hδ,hh,he⟩ := h
  exact ⟨c,δ,hc,hδ,hh,hφ.eventually he⟩

theorem RangeData.a_large (h : RangeData q) :
    Tendsto (fun t => ((q t).a:ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp h.large

theorem RangeData.A_lower (h : RangeData q) :
    ∀ᶠ t in atTop, ((q t).a:ℝ)^(1/2:ℝ) ≤ (q t).aScale := by
  filter_upwards [eventually_pow_le_aScale q h.large h.normal h.horizon
    (by norm_num : (0:ℝ)<1/2)] with t ht
  norm_num at ht;exact ht.1

theorem RangeData.A_large (h : RangeData q) :
    Tendsto (fun t => (q t).aScale) atTop atTop :=
  tendsto_atTop_mono' atTop h.A_lower
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/2)).comp h.a_large)

theorem RangeData.H_large (h : RangeData q) :
    Tendsto (fun t => (q t).hScale) atTop atTop :=
  Transition.hScale_tendsto_atTop q h.normal h.small

theorem RangeData.a_scale_pos (h : RangeData q) (t) : 0 < (q t).aScale :=
  div_pos ((q t).a_pos.trans (h.normal t).1) (q t).scale_pos

theorem RangeData.B_log (h : RangeData q) :
    UpperBound (fun t => colorScale (q t)) (fun t => log (q t).a) := by
  obtain ⟨C,hC,hc⟩ := h.scale
  obtain ⟨K,hK,hk⟩ := h.horizon
  refine ⟨C*K,by positivity,?_⟩
  filter_upwards [hc,hk] with t hc hk
  rw [mul_assoc]
  exact (colorScale_le_of_scale_le (h.normal t) hc).trans (mul_le_mul_of_nonneg_left hk hC.le)

theorem RangeData.split (h : RangeData q) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ (Active (q ∘ φ) ∨ Empty (q ∘ φ)) := by
  rcases tendsto_zero_or_subseq_boundedBelow (fun t => (q t).hScale/log (q t).a)
      (fun t => div_nonneg (div_pos (q t).a_pos (h.a_scale_pos t)).le (q t).log_a_pos.le)
    with hs|⟨φ,hφ,c,hc,hl⟩
  · exact ⟨id,strictMono_id,Or.inl (Or.inl hs)⟩
  rcases reference_active_or_empty_subseq (q ∘ φ) with hr|⟨τ,hτ,ψ,hψ,ht⟩
  · refine ⟨φ,hφ,Or.inl (Or.inr ⟨⟨c⁻¹,inv_pos.mpr hc,Eventually.of_forall fun t => ?_⟩,hr⟩)⟩
    exact (le_inv_mul_iff₀ hc).mpr ((le_div_iff₀ (q (φ t)).log_a_pos).mp (hl _))
  refine ⟨φ ∘ ψ,hφ.comp hψ,Or.inr ⟨c,min (τ/4) (1/8),hc,lt_min (by positivity)
    (by norm_num),min_le_right _ _,Eventually.of_forall fun t =>
    ⟨(le_div_iff₀ (q (φ (ψ t))).log_a_pos).mp (hl _), fun z => ?_⟩⟩⟩
  exact (ht t z).trans (mul_le_mul_of_nonneg_right
    (by linarith only [min_le_left (τ/4) (1/8:ℝ)]) (Nat.cast_nonneg _))

/-- A target saddle on the active side. -/
structure Target (q : CaseSequence r) (n : ℕ → ℕ) (s : ℕ → Sample r) (M : ℝ) : Prop where
  pos : 1 ≤ M
  hits : ∀ᶠ t in atTop, Centered (q t) (n t) (q t).a (s t)
  tilt : ∀ᶠ t in atTop, -M ≤ (s t).u ∧ (s t).u < 0
  pole : ∀ ε > (0:ℝ), ∀ᶠ t in atTop, ((q t).a:ℝ)^(-ε) ≤ 1-exp (s t).u
  size : ∀ᶠ t in atTop, (q t).a ≤ n t ∧ n t ≤ (q t).b

theorem Target.comp (h : Target q n s M) (hφ : Tendsto φ atTop atTop) :
    Target (q ∘ φ) (n ∘ φ) (s ∘ φ) M :=
  ⟨h.pos,hφ.eventually h.hits,hφ.eventually h.tilt,fun ε he => hφ.eventually (h.pole ε he),
    hφ.eventually h.size⟩

theorem select_target (h : RangeData q) (ht : UpperTests q n)
    (hs : ∀ᶠ t in atTop, (q t).a ≤ n t ∧ n t ≤ (q t).b) :
    ∃ M s, Target q n s M := by
  obtain ⟨M,hM,he,hp⟩ := exists_eventually_centered q n h.large h.normal h.small h.scale ht
  have hh : ∀ᶠ t in atTop, ∃ x, Centered (q t) (n t) (q t).a x ∧ -M ≤ x.u ∧ x.u < 0 :=
    (he.and hs).mono fun _ h => h.1 _ _ h.2.1 le_rfl le_rfl
  obtain ⟨_,x,_⟩ := hh.exists
  let : Nonempty (Sample r) := ⟨x⟩
  let P (t : ℕ) (y : Sample r) := Centered (q t) (n t) (q t).a y ∧ -M ≤ y.u ∧ y.u < 0
  let s (t : ℕ) := Classical.epsilon (P t)
  have hc : ∀ᶠ t in atTop, P t (s t) := hh.mono fun _ ht => Classical.epsilon_spec ht
  exact ⟨M,s,hM,hc.mono fun _ h => h.1,hc.mono fun _ h => h.2,fun ε hε =>
    ((hp ε hε).and hc).mono fun _ h => h.1 _ h.2.1 le_rfl le_rfl,hs⟩
end
end Foulkes.FixedScale.Transition.Assembly
