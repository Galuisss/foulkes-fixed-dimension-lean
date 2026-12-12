import Foulkes.FixedScale.LargeBox.Rows
import Foulkes.FixedScale.Color.Transfer

namespace Foulkes.FixedScale.LargeBox
open Finset Real Filter Topology MeasureTheory
noncomputable section
variable {r : ℕ} {s : CaseSequence r} {N D : ℕ → ℕ} {Z : ∀ t, Saddle (s t) (N t) (D t)}
  {A C ε : ℝ}

private def constantRemainder {u : ℕ → ℝ} {c : ℝ} (hu : Tendsto u atTop (𝓝 c)) :
    WallRemainder (l:=0) ∅ 0 0 where
  f n _ := u n-c
  M n := |u n-c|
  walls := by simp
  smooth := by simp
  bound := by simp [along]
  small := by simpa using (hu.sub_const c).abs

/-- Specialization of the alternating-error transfer after division by
the actual row gaps. -/
def directExpansion {f g u v w : ℕ → ℝ} {c d : ℝ} (hc : 0 < c) (hd : 0 < d)
    (hu : Tendsto u atTop (𝓝 c)) (hv : Tendsto v atTop (𝓝 d))
    (he : ∀ᶠ n in atTop, 0 < w n ∧ f n = w n*u n ∧ g n = w n*v n) :
    AbsoluteExpansion f g 0 0 where
  l := 0
  P := ∅
  x := 0
  width := 0
  width_nonneg := le_rfl
  gaps := by simp
  left := constantRemainder hu
  right := constantRemainder hv
  common := w
  c := c
  d := d
  hc := hc
  hd := hd
  coeff := by simpa [gapProduct,constantRemainder] using he

def ratio (x : Configuration r) := (tgt x).prefactor/(src x).prefactor

theorem ratio_interval (hC : 1 < C) {x : Configuration r} (hb : (x.b:ℝ) ≤ C*x.a)
    (h : (src x).Regular A ∧ (tgt x).Regular A) :
    ratio x ∈ Set.Icc (Saddle.factorBound r A C)⁻¹ (Saddle.factorBound r A C) := by
  have ht : (src x).Comparable (tgt x) C := ⟨hC.le,
    (show (x.a:ℝ) ≤ x.b by exact_mod_cast x.a_le_b).trans
      (le_mul_of_one_le_left (by positivity) hC.le), hb⟩
  have hh := Saddle.factorBound_pos (r:=r) h.1.one hC.le
  have hs := (src x).prefactor_pos h.1
  refine ⟨?_, (div_le_iff₀ hs).mpr ((tgt x).compare_prefactor (src x)
    ((src x).comparable_symm _ ht) h.2 h.1)⟩
  rw [ratio,le_div_iff₀ hs,inv_mul_le_iff₀ hh]
  exact (src x).compare_prefactor (tgt x) ht h.1 h.2

theorem combine (hC : 1 < C) (hb : ∀ᶠ t in atTop, ((s t).b:ℝ) ≤ C*(s t).a)
    (h : ∀ᶠ t in atTop, (src (s t)).Regular A ∧ (tgt (s t)).Regular A)
    {c d : ℝ} (hc : 0 < c) (hd : 0 < d)
    (hl : Tendsto (fun t => (src (s t)).fullMass.re) atTop (𝓝 c))
    (hr : Tendsto (fun t => (tgt (s t)).fullMass.re) atTop (𝓝 d)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Nonempty (AbsoluteExpansion
      (fun t => (src (s (φ t))).mass) (fun t => (tgt (s (φ t))).mass) 0 0) := by
  have ht := (hb.and h).mono fun n hn => ratio_interval hC hn.1 hn.2
  obtain ⟨m,hm,φ,hφ,hlim⟩ := isCompact_Icc.tendsto_subseq' ht.frequently
  have hp : 0 < m := (inv_pos.mpr (Saddle.factorBound_pos h.exists.choose_spec.1.one hC.le)).trans_le hm.1
  have hu := hφ.tendsto_atTop
  refine ⟨φ,hφ,⟨directExpansion (w:=fun t => (src (s (φ t))).prefactor)
    hc (mul_pos hp hd) (hl.comp hu) (hlim.mul (hr.comp hu)) ?_⟩⟩
  filter_upwards [hu.eventually h] with t hreg
  have hs := (src _).prefactor_pos hreg.1
  refine ⟨hs,(src _).mass_split hreg.1,?_⟩
  simp only [Function.comp_apply,ratio,(tgt _).mass_split hreg.2]
  rw [← mul_assoc,mul_div_cancel₀ _ hs.ne']

theorem own_limit (h : ∀ᶠ t in atTop, (Z t).Regular A) (hg : Growing Z)
    (hs : Separated Z) (hN : Tendsto N atTop atTop) (hC : 1 ≤ C)
    (hd : ∀ᶠ t in atTop, (D t:ℝ) ≤ C*N t) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ c : ℝ, 0 < c ∧
      Tendsto (fun t => (Z (φ t)).fullMass.re) atTop (𝓝 c) := by
  obtain ⟨φ,hφ,B,hpos,hq⟩ := form_subsequence Z h
  let Y : ∀ t, Saddle (s (φ t)) (N (φ t)) (D (φ t)) := fun t => Z (φ t)
  have ht := hφ.tendsto_atTop
  have hy : Growing Y := fun i => (hg i).comp ht
  have hw : Separated Y := fun i j hij => (hs i j hij).comp ht
  have hl := full_limit (ht.eventually h) hy hw (hN.comp ht) hC (ht.eventually hd) hq
  refine ⟨φ,hφ,∫ v, exp (-B v v),realGaussian_positive volume B hpos,?_⟩
  exact Complex.continuous_re.continuousAt.tendsto.comp hl

end
end Foulkes.FixedScale.LargeBox
