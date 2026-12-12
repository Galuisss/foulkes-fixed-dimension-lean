import Foulkes.FixedScale.Spatial.SmallTilt
import Mathlib.Topology.Order.IntermediateValue

namespace Foulkes.FixedScale.Spatial
open Finset Real Filter Topology
noncomputable section
variable {r d : ℕ} {w : Fin (r+2) → ℝ} {u M R ε : ℝ}

/-- A family of spatial targets on which the finite cutoff is inactive. -/
structure Regular (d : ℕ) (w : Fin (r+2) → ℝ) (M : ℝ) : Prop where
  size : 2*buffer r ≤ (d:ℝ)
  positive : ∀ i, 1 ≤ w i
  strict : StrictAnti w
  lower : 2^(r+3) < w 0
  upper : w 0 < endpointConstant r M*d^2

theorem Regular.two (h : Regular d w M) : 2 ≤ d := by
  have he := h.size
  unfold buffer at he
  exact_mod_cast (show (2:ℝ) ≤ d by linarith [Nat.cast_nonneg (α:=ℝ) r])

def Regular.solve (h : Regular d w M) (hu : u ∈ Set.Icc (-M) (0:ℝ)) : Saddle d w u :=
  (exists_saddle h.size hu.2 hu.1 (fun i => zero_lt_one.trans_le (h.positive i)) h.strict h.upper).some

theorem Saddle.eq (x y : Saddle d w u) (hd : 2 ≤ d) : x = y := by
  have he := load_injective hd x.count x.neg y.neg (funext fun i => (x.eqs i).trans (y.eqs i).symm)
  cases x;cases y;congr

theorem crossing {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {p : X → Fin (r+2) → ℝ} {a f : X → ℝ}
    {lo hi : X} (hp : Continuous p) (ha : Continuous a) (hf : Continuous f)
    (hr : ∀ x, Regular d (p x) M) (hu : ∀ x, a x ∈ Set.Icc (-M) (0:ℝ))
    (hl : ∀ z : Saddle d (p lo) (a lo), z.countMean ≤ f lo)
    (hh : ∀ z : Saddle d (p hi) (a hi), f hi ≤ z.countMean) :
    ∃ x, ∃ z : Saddle d (p x) (a x), z.countMean = f x := by
  let z := fun x => (hr x).solve (hu x)
  have hv := continuous_saddle z (hr lo).two ha hp (fun x => (hr x).positive)
  have hg : Continuous (fun x => (z x).countMean) :=
    (continuous_mean_load d ha hv (fun x => (z x).count) (fun x => (z x).neg)).1
  obtain ⟨x,hx⟩ := intermediate_value_univ₂ hg hf (hl (z lo)) (hh (z hi))
  exact ⟨x,z x,hx⟩

/-- Increasing the count cost while retaining the spatial load. -/
theorem tilt_to_count (h : Regular d w M) (hs : Scale w R) (hε : 0 < ε)
    (hsmall : exp (-M)*(1+Saddle.lowerConstant r 0/ε)^(r+2) ≤ ε)
    (z : Saddle d w u) (hu : -M ≤ u) {n : ℝ}
    (hl : (r+2:ℝ)*(1+Saddle.lowerConstant r 0*2^(r+2)*w 0/R)*log (2*((d:ℝ)+1)) +
      2^(r+2)*(ε*R)*2 ≤ n) (hh : n ≤ z.countMean) :
    ∃ t ∈ Set.Icc (-M) u, ∃ y : Saddle d w t, y.countMean = n := by
  let lo : Set.Icc (-M) u := ⟨_,Set.left_mem_Icc.mpr hu⟩
  let hi : Set.Icc (-M) u := ⟨_,Set.right_mem_Icc.mpr hu⟩
  let : PreconnectedSpace (Set.Icc (-M) u) := Subtype.preconnectedSpace isPreconnected_Icc
  obtain ⟨t,y,he⟩ := crossing (p:=fun _ => w) (a:=fun t : Set.Icc (-M) u => t.val)
    (f:=fun _ => n) (lo:=lo) (hi:=hi) continuous_const continuous_subtype_val continuous_const
    (fun _ => h) (fun t => ⟨t.property.1,t.property.2.trans z.count⟩)
    (fun y => (y.mean_small h.lower hs hε hsmall).trans hl)
    (fun y => by change Saddle d w u at y;rw [y.eq z h.two];exact hh)
  exact ⟨t,t.property,y,he⟩

def lift (w : Fin (r+2) → ℝ) (i : Fin (r+2)) (t : ℝ) := fun j => w j+if j=i then t else 0

/-- Solve for the varying row and the mean simultaneously before rounding. -/
theorem lift_to_count (i : Fin (r+2)) {l m R₀ R₁ : ℝ} (hlm : l ≤ m)
    (hu : u ∈ Set.Icc (-M) (0:ℝ))
    (hr : ∀ t ∈ Set.Icc l m, Regular d (lift w i t) M)
    (hs₀ : Scale (lift w i l) R₀) (hs₁ : Scale (lift w i m) R₁)
    (hl : l ≤ Saddle.floorConstant r M * R₀)
    (hm : (r+2:ℝ)*(1+Saddle.lowerConstant r M*2^(r+2)*lift w i m 0/R₁) * log (2*((d:ℝ)+1)) +
      2^(r+2)*Saddle.volumeConstant r M*R₁*2 ≤ m) :
    ∃ t ∈ Set.Icc l m, ∃ y : Saddle d (lift w i t) u, y.countMean = t := by
  let lo : Set.Icc l m := ⟨_,Set.left_mem_Icc.mpr hlm⟩
  let hi : Set.Icc l m := ⟨_,Set.right_mem_Icc.mpr hlm⟩
  have hp : Continuous (fun t : Set.Icc l m => lift w i t) := by
    apply continuous_pi
    intro j
    unfold lift; split_ifs <;> fun_prop
  let : PreconnectedSpace (Set.Icc l m) := Subtype.preconnectedSpace isPreconnected_Icc
  obtain ⟨t,y,he⟩ := crossing (p:=fun t : Set.Icc l m => lift w i t.val) (a:=fun _ => u)
    (f:=fun t : Set.Icc l m => t.val) (lo:=hi) (hi:=lo) hp continuous_const continuous_subtype_val
    (fun t => hr t t.property) (fun _ => hu)
    (fun y => (y.count_upper_log (hr _ hi.property).lower hu.1 hs₁).trans hm)
    (fun y => hl.trans (y.count_lower (hr _ lo.property).lower hu.1 hs₀))
  exact ⟨t,t.property,y,he⟩

end
end Foulkes.FixedScale.Spatial
