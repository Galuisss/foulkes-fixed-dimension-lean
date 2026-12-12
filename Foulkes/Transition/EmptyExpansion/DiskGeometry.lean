import Foulkes.Transition.EmptyReferenceSample
import Foulkes.Transition.EmptyOrder.Geometry
import Foulkes.Transition.EmptyMoments.ShellWindow
import Foulkes.Transition.EmptyTaylor.Actual

namespace Foulkes.FixedScale.Transition.EmptyExpansion

open Real Filter Topology Spatial
open scoped BigOperators
noncomputable section

/-- Reference bounds used by both count disks and the shell estimates. -/
structure ReferenceGeometry {r : ℕ} (x : Configuration r) (ref : Sample r) (C : ℝ) : Prop where
  reference : EmptyReferenceSample x ref
  large : 2^(r+3) < ref.w 0
  load : x.m ≤ ref.w 0
  volumeScale : volume ref.z.v ≤ C*x.scale
  volumeDegree : volume ref.z.v ≤ C*x.a
  widthLower : x.aScale ≤ C*(width ref.z.v 0-1)
  widthUpper : width ref.z.v 0 ≤ C*x.aScale

/-- The zero-tilt reference geometry is uniform on the transition sequence. -/
theorem eventually_referenceGeometry {r : ℕ} (q : CaseSequence r) (ref : ℕ → Sample r)
    (h : Assembly.RangeData q) (href : ∀ᶠ n in atTop, EmptyReferenceSample (q n) (ref n)) :
    ∃ C ≥ (1:ℝ), ∀ᶠ n in atTop, ReferenceGeometry (q n) (ref n) C := by
  obtain ⟨K,hK,hk⟩ := h.colors
  obtain ⟨J,hJ,hj⟩ := h.scale
  obtain ⟨C,hC,hg⟩ := ActiveReal.saddle_geometry r 0 hK
  let C' := 1+2*C+C*J
  have hC₁ : C ≤ C' := by unfold C'; linarith only [hC,mul_pos hC hJ]
  have hC₂ : C*J ≤ C' := by unfold C'; linarith only [hC]
  have hC₃ : 1 ≤ C' := by unfold C'; linarith only [hC,mul_pos hC hJ]
  refine ⟨C',hC₃,?_⟩
  filter_upwards [href,hk,hj,ActiveReal.eventually_regular h.large h.normal h.small 0] with n hz hk hj hr
  let x := q n
  have hL := (hr x.a le_rfl).lower
  have hgeo := hg x hz.ref (h.normal n) hk hL (by norm_num : -(0:ℝ) ≤ 0)
  rw [← hz.loads] at hL
  refine ⟨hz,hL,?_,?_,?_,?_,?_⟩
  · rw [hz.loads]
    exact (ActiveReal.loads_bounds x 0).1
  · exact hgeo.2.1.trans (mul_le_mul_of_nonneg_right hC₁ x.scale_pos.le)
  · exact (hgeo.2.1.trans (mul_le_mul_of_nonneg_left hj hC.le)).trans
      ((by ring : C*(J*(x.a:ℝ)) = (C*J)*x.a).le.trans
        (mul_le_mul_of_nonneg_right hC₂ x.a_pos.le))
  · exact hgeo.2.2.1.trans (mul_le_mul_of_nonneg_right hC₁ (sub_nonneg.mpr (width_ge (ref n).z.neg 0)))
  · have hA := h.a_scale_pos n
    exact hgeo.2.2.2.1.trans (mul_le_mul_of_nonneg_right hC₁ hA.le)

namespace ReferenceGeometry

variable {r : ℕ} {q : Configuration r} {ref : Sample r} {C : ℝ}

/-- The reference widths supply the head requirements of the Taylor disk. -/
theorem taylor_head (h : ReferenceGeometry q ref C) : q.m ≤ ref.w 0 ∧
    q.aScale ≤ C*width ref.z.v 0 ∧ width ref.z.v 0 ≤ C*q.aScale := by
  have hc : 0 ≤ C := by
    have hp : 0 < volume ref.z.v := ref.z.volume_pos
    by_contra! hn
    exact (mul_neg_of_neg_of_pos hn q.scale_pos).not_ge (hp.le.trans h.volumeScale)
  exact ⟨h.load,h.widthLower.trans (mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) hc),h.widthUpper⟩

/-- A width-scaled displacement preserves both bounds on the real
long-axis logarithm. -/
theorem actualHead (h : ReferenceGeometry q ref C) (hC : 0 < C) (hA : 0 < q.aScale)
    (ν : Fin (r+2) → ℝ) (hν : |ν 0-ref.z.v 0| ≤ slack ref.z.v 0/4) :
    1/((2*C)*q.aScale) ≤ -ν 0 ∧ -ν 0 ≤ (2*C)/q.aScale := by
  have hneg := ref.z.neg 0
  have he := (le_abs_self _).trans hν
  have he' := (neg_le_abs _).trans hν
  have hsl := slack_le ref.z.v 0
  have hνlo : -ref.z.v 0 ≤ 2*(-ν 0) := by linarith only [hneg,he,hsl]
  have hνhi : -ν 0 ≤ 2*(-ref.z.v 0) := by linarith only [hneg,he',hsl]
  have h₀ : 1 ≤ (-ref.z.v 0)*(C*q.aScale) := (width_lower ref.z.neg 0).trans
    (mul_le_mul_of_nonneg_left h.widthUpper (neg_pos.mpr hneg).le)
  have h₁ : (-ref.z.v 0)*q.aScale ≤ C := by
    have h₂ := mul_le_mul_of_nonneg_left h.widthLower (neg_pos.mpr hneg).le
    exact h₂.trans ((by ring : (-ref.z.v 0)*(C*(width ref.z.v 0-1)) =
      C*((-ref.z.v 0)*(width ref.z.v 0-1))).le.trans
      ((mul_le_mul_of_nonneg_left (width_upper ref.z.neg 0) hC.le).trans_eq (mul_one _)))
  constructor
  · rw [div_le_iff₀ (mul_pos (mul_pos (by norm_num) hC) hA)]
    exact h₀.trans ((mul_le_mul_of_nonneg_right hνlo (mul_nonneg hC.le hA.le)).trans_eq (by ring))
  · rw [le_div_iff₀ hA]
    exact (mul_le_mul_of_nonneg_right hνhi hA.le).trans
      ((by ring : 2*(-ref.z.v 0)*q.aScale = 2*((-ref.z.v 0)*q.aScale)).le.trans
        (mul_le_mul_of_nonneg_left h₁ (by norm_num)))

end ReferenceGeometry

/-- The actual complex disk retains the separation needed to sum
finite degree shells in the colored directions. -/
theorem actualDisk_half_separation {r : ℕ} (ref : Sample r) (ν : Fin (r+2) → ℝ)
    (hNear : ∀ i, |ν i-ref.z.v i| ≤ slack ref.z.v i/4)
    (hsep : ∀ i ≠ (0:Fin (r+2)), ref.z.v i/6 ≤ ref.z.v 0)
    {ρ : ℝ} (hρ : ρ ≤ 1/8) {p : Fin (r+2) → ℂ}
    (hp : p ∈ EmptyComplex.actualDisk ref.z.v ν ρ) :
    (∀ i, (p i).re ≤ inflate ref.z.v i) ∧
      (∀ i : Fin (r+1), (p i.succ).re/2 ≤ (p 0).re) := by
  have hc := EmptyComplex.actualDisk_subset_closedDisk ref.z.neg hρ hp
  have hrad (i : Fin (r+2)) : |(p i).re-ref.z.v i| ≤ 3*slack ref.z.v i/8 := by
    have h := Complex.abs_re_le_norm (p i-(ν i:ℂ))
    rw [Complex.sub_re,Complex.ofReal_re] at h
    have hp' := h.trans (hc i)
    change |(p i).re-ν i| ≤ 1/8*slack ref.z.v i at hp'
    have hab := abs_sub_le ((p i).re) (ν i) (ref.z.v i)
    linarith only [hp',hNear i,hab]
  have hsp (i : Fin (r+2)) : (p i).re ≤ inflate ref.z.v i := by
    have h := (le_abs_self _).trans (hrad i)
    have hs := slack_pos ref.z.neg i
    unfold inflate
    linarith only [h,hs]
  refine ⟨hsp,fun i => ?_⟩
  have hi := (le_abs_self _).trans (hrad i.succ)
  have h₀ := (neg_le_abs _).trans (hrad 0)
  have hb := hsep i.succ (Fin.succ_ne_zero i)
  have hl := slack_le ref.z.v 0
  have hr := slack_le ref.z.v i.succ
  linarith only [hi,h₀,hb,hl,hr,ref.z.neg 0]

end
end Foulkes.FixedScale.Transition.EmptyExpansion
