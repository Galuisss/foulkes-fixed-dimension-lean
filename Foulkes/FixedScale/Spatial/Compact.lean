import Foulkes.FixedScale.Spatial.Energy
import Mathlib.Topology.Maps.Proper.Basic

namespace Foulkes.FixedScale.Spatial
open Finset Real Filter Topology
noncomputable section
variable {r d : ℕ} {w : Fin (r+2) → ℝ} {u : ℝ}

def saddleBox (r d : ℕ) : Set (Fin (r+2) → ℝ) :=
  Set.Icc (fun _ => log (1/(2*((d:ℝ)+1)*((d:ℝ)+1)^(r+2))))
    (fun _ => -(1/((d:ℝ)+1)))

theorem box_neg {v : Fin (r+2) → ℝ} (h : v ∈ saddleBox r d) (i) : v i < 0 :=
  (h.2 i).trans_lt (neg_neg_of_pos (by positivity))

theorem Saddle.width_le (z : Saddle d w u) (i) : width z.v i ≤ (d:ℝ)+1 := by
  have he : steps z.v i ≤ d := by
    have hl := single_le_sum (f:=steps z.v) (fun _ _ => Nat.zero_le _) (mem_univ i)
    have ht := z.fits
    unfold Fits at ht
    omega
  exact (Nat.lt_floor_add_one (width z.v i)).le.trans (add_le_add (Nat.cast_le.mpr he) le_rfl)

theorem Saddle.mem_box (z : Saddle d w u) (hw : ∀ i, 1 ≤ w i) :
    z.v ∈ saddleBox r d := by
  have ht : volume z.v ≤ ((d:ℝ)+1)^(r+2) := by
    simpa only [volume,prod_const,card_univ,Fintype.card_fin] using
      prod_le_prod₀ (s:=univ) (fun i _ => zero_le_one.trans (width_ge z.neg i))
        (fun i _ => z.width_le i)
  constructor
  · intro i
    apply (log_le_iff_le_exp (by positivity)).mpr
    rw [div_le_iff₀ (by positivity)]
    have hl := load_upper (parts (r+2) d 2) z.count z.neg i
    rw [z.eqs] at hl
    refine ((hw i).trans hl).trans ?_
    have hh := mul_le_mul (z.width_le i) ht (zero_le_one.trans (volume_ge z.neg)) (by positivity)
    linarith only [mul_le_mul_of_nonneg_left hh (exp_pos (z.v i)).le]
  intro i
  change z.v i ≤ -(1/((d:ℝ)+1))
  rw [le_neg,div_le_iff₀ (by positivity)]
  exact (width_lower z.neg i).trans (mul_le_mul_of_nonneg_left (z.width_le i)
    (neg_nonneg.mpr (z.neg _).le))

theorem continuous_mean_load {X : Type*} [TopologicalSpace X] {v : X → Fin (r+2) → ℝ}
    {u : X → ℝ} (d : ℕ) (hu : Continuous u) (hv : Continuous v)
    (hu' : ∀ x, u x ≤ 0) (hv' : ∀ x i, v x i < 0) :
    Continuous (fun x => mean (parts (r+2) d 2) (u x) (v x)) ∧
    Continuous (fun x => load (parts (r+2) d 2) (u x) (v x)) := by
  have he (α) (hα : α ∈ parts (r+2) d 2) :
      Continuous (fun x => binaryDensity (logAt α (u x) (v x))) := by
    have hl : Continuous (fun x => logAt α (u x) (v x)) :=
      hu.add (continuous_finsetSum _ fun i _ =>
        continuous_const.mul ((continuous_apply i).comp hv))
    apply continuous_iff_continuousAt.mpr
    intro x
    exact (hasDerivAt_binaryDensity
      (logAt_neg (hu' x) (hv' x) (nonsingleton _ _ α hα))).continuousAt.comp (f:=fun y => logAt α (u y) (v y)) hl.continuousAt
  exact ⟨continuous_finsetSum _ he,continuous_pi fun i =>
    continuous_finsetSum _ fun α hα => continuous_const.mul (he α hα)⟩

theorem continuous_saddle {X : Type*} [TopologicalSpace X] {w : X → Fin (r+2) → ℝ}
    {u : X → ℝ} (z : ∀ x, Saddle d (w x) (u x)) (hd : 2 ≤ d)
    (hu : Continuous u) (hw : Continuous w) (hl : ∀ x i, 1 ≤ w x i) :
    Continuous (fun x => (z x).v) := by
  let K := saddleBox r d
  have : CompactSpace K := isCompact_iff_compactSpace.mp (show IsCompact K from isCompact_Icc)
  let p := fun x => (⟨(z x).v,(z x).mem_box (hl x)⟩ : K)
  suffices Continuous p from continuous_subtype_val.comp this
  have he : p.graph = {a : X × K | load (parts (r+2) d 2) (u a.1) a.2.val = w a.1} := by
    ext ⟨x,y⟩
    have hh : load (parts (r+2) d 2) (u x) (z x).v = w x := funext (z x).eqs
    change p x = y ↔ load (parts (r+2) d 2) (u x) y.val = w x
    constructor
    · rintro rfl;exact hh
    intro he
    exact Subtype.ext (load_injective hd (z x).count (z x).neg (box_neg y.property) (hh.trans he.symm))
  apply continuous_iff_isClosed_graph.mpr
  rw [he]
  exact isClosed_eq (continuous_mean_load d (hu.comp continuous_fst)
    (continuous_subtype_val.comp continuous_snd) (fun a => (z a.1).count)
    (fun a => box_neg a.2.property)).2 (hw.comp continuous_fst)

end
end Foulkes.FixedScale.Spatial
