import Foulkes.Transition.EmptyRealSequence
import Foulkes.Transition.Assembly.Range

namespace Foulkes.FixedScale.Transition

open Real Filter Topology Spatial
noncomputable section

/-- The non-singleton spatial reference used by the empty branch. -/
structure EmptyReferenceSample {r : ℕ} (x : Configuration r) (z : Sample r) : Prop where
  degree : z.d = x.a
  tilt : z.u = 0
  index : z.L = ActiveReal.indices x

namespace EmptyReferenceSample

variable {r : ℕ} {x : Configuration r} {z : Sample r}

theorem loads (h : EmptyReferenceSample x z) : z.w = ActiveReal.loads x := by
  funext i
  simp only [Sample.w,ActiveReal.loads,h.index]

/-- Read the same finite saddle as an active-classification reference. -/
def ref (h : EmptyReferenceSample x z) : ActiveReal.Reference x :=
  ⟨z.z.v,le_rfl,z.z.neg,z.z.strict,h.degree ▸ z.z.fits,fun i => by
    rw [← h.degree,← h.tilt,← h.loads]
    exact z.z.eqs i⟩

@[simp] theorem ref_v (h : EmptyReferenceSample x z) : h.ref.v = z.z.v := rfl

/-- Read a zero-tilt reference as the spatial Fourier sample. -/
def toSample (z : ActiveReal.Reference x) : Sample r := ⟨x.a,ActiveReal.indices x,0,0,z⟩

theorem toSample_spec (z : ActiveReal.Reference x) : EmptyReferenceSample x (toSample z) :=
  ⟨rfl,rfl,rfl⟩

@[simp] theorem toSample_v (z : ActiveReal.Reference x) : (toSample z).z.v = z.v := rfl

end EmptyReferenceSample

/-- The stationary construction can use the reference Sample already
selected for the spatial phase and frozen-coordinate profile. -/
theorem eventually_emptyCountStationary_of_samples {r : ℕ} (q : CaseSequence r)
    (h : Assembly.RangeData q) (he : Assembly.Empty q) (ref : ℕ → Sample r)
    (href : ∀ᶠ n in atTop, EmptyReferenceSample (q n) (ref n)) :
    ∃ δ ε : ℝ, 0 < δ ∧ δ ≤ 1/8 ∧ 0 < ε ∧ ∀ᶠ n in atTop,
      let J := (1-2*δ)*(q n).a
      let ρ := ((q n).a:ℝ)^(-ε)
      let U := referenceChart (ref n).z.v (fun _ => ρ)
      (∀ i, U i < 0) ∧
        ∀ t ∈ Set.Icc (0:ℝ) 1,
          interpolatedCountMean (q n).a (q n).b (fun k => exp (U k)) t 0 < J ∧
          ∃ y : EmptyCountStationary (q n) t J (ActiveReal.loads (q n)),
            (∀ i, y.w i ≤ U i ∧ |(y.w i-(ref n).z.v i)*width (ref n).z.v i| < ρ) ∧
            y.xi ≤ 0 ∧ |y.xi| ≤ 4*ρ^2 := by
  obtain ⟨c,δ,hc,hδ,hδ₀,hstat⟩ := he
  have hH' : UpperBound (fun n => log (q n).a) (fun n => (q n).hScale) :=
    ⟨c⁻¹,inv_pos.mpr hc,hstat.mono fun n hn => (le_inv_mul_iff₀ hc).mpr hn.1⟩
  have hδ' : 0 < 2*δ := by positivity
  obtain ⟨ε,hε,hs⟩ := eventually_emptyCountStationary q h.large h.normal h.small h.colors h.scale h.horizon hH'
    hδ' (by linarith only [hδ₀]) hδ' (hstat.mono fun n hn z => by
      convert hn.2 z using 2; ring)
  exact ⟨δ,ε,hδ,hδ₀,hε,(hs.and href).mono fun n hn => hn.1 hn.2.ref⟩

/-- All samples agree with the canonical reference on an eventual tail. -/
theorem exists_emptyReferenceSamples_tail {r : ℕ} (q : CaseSequence r) (h : Assembly.RangeData q) :
    ∃ N : ℕ, ∃ ref : ℕ → Sample r, ∀ n, EmptyReferenceSample (q (n+N)) (ref n) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ActiveReal.eventually_reference h.large h.normal h.small)
  let ref (n : ℕ) := EmptyReferenceSample.toSample ((hN (n+N) (Nat.le_add_left N n)).some)
  exact ⟨N,ref,fun n => EmptyReferenceSample.toSample_spec _⟩

/-- Width-normalized real displacement bounds its ordinary logarithmic
coordinate displacement by the corresponding slack. -/
theorem abs_sub_le_slack_of_width {k : ℕ} (b ν : Fin k → ℝ) (hb : ∀ i, b i < 0)
    {ρ : ℝ} (h : ∀ i, |(ν i-b i)*width b i| ≤ ρ) (i : Fin k) :
    |ν i-b i| ≤ ρ*slack b i := by
  have he := h i
  rw [abs_mul,abs_of_nonneg (zero_le_one.trans (width_ge hb i)),width,← div_eq_mul_inv] at he
  exact (div_le_iff₀ (slack_pos hb i)).mp he

/-- A genuine stationary point in the reference chart has a count
comparable to the reference volume. -/
theorem EmptyCountStationary.countLower_of_reference {r : ℕ} {x : Configuration r} {t J : ℝ}
    (z : ActiveReal.Reference x) (y : EmptyCountStationary x t J (ActiveReal.loads x))
    (ht : t ∈ Set.Icc (0:ℝ) 1) (hJ : J ≤ x.a)
    (hNear : ∀ i, |(y.w i-z.v i)*width z.v i| ≤ 1/2) :
    exp (y.xi+y.w (Fin.succ 0)-3*((r:ℝ)+2)/2)*volume z.v/2^(r+2) ≤ y.s := by
  have hv (i : Fin (r+2)) : 3*z.v i/2 ≤ y.w i := by
    have ha := abs_sub_le_slack_of_width z.v y.w z.neg hNear i
    have he := (neg_le_abs (y.w i-z.v i)).trans ha
    linarith only [he,slack_le z.v i]
  have h := interpolatedCountMean_ge_referenceVolume x.a_le_b z.v y.w z.neg y.neg z.fits
    (y.xi_nonpos ht hJ) hv ht
  exact h.trans_eq y.count_eq.symm

end
end Foulkes.FixedScale.Transition
