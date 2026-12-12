import Foulkes.FixedScale.Poisson.Full
import Foulkes.FixedScale.Diagonal.Poisson
import Foulkes.FixedScale.LargeBox.Boundary

namespace Foulkes.FixedScale.LargeBox
open Finset Real Filter Topology Saddle MeasureTheory Diagonal
open scoped Classical
noncomputable section
variable {r : ℕ} {s : CaseSequence r} {B : Finset (Fin (r+3))} {L : Fin (r+3) → ℕ}
    {N D : ℕ → ℕ} {Z : ∀ t, Saddle (s t) (N t) (D t)} {A C : ℝ}

theorem TailProfile.positive (h : TailProfile s B L) {q : Phases r → ℝ}
    (hi : Integrable (poissonProduct B L q)) : 0 < (∫ v,poissonProduct B L q v).re := by
  have he : poissonProduct B L q = (fun v => gaussianPart B q v*poissonWeyl B L v) := h.tensor q
  rw [he] at hi ⊢
  have hk (v : Phases r) : gaussianPart B q (poissonBlank B v) = gaussianPart B q v := by
    have hh : blank B (poissonBlank B v) = blank B v := by
      funext i;by_cases ht : i ∈ B <;> simp [blank,poissonBlank,ht]
    rw [gaussianPart,gaussianPart,hh]
  exact (poissonWeyl_integral_pos B L (fun _ hi _ hj hij => h.strict hi hj hij)
    (gaussianPart B q) (fun _ => ⟨exp_pos _,rfl⟩) hk hi).1

theorem TailProfile.real_limit (h : TailProfile s B L)
    (ha : Tendsto (fun t => (s t).a) atTop atTop)
    (hC : 1 ≤ C) (hb : ∀ᶠ t in atTop, ((s t).b:ℝ) ≤ C*(s t).a)
    (hz : ∀ᶠ t in atTop, (Z t).Regular A) (hr : RowLimits s)
    {q : Phases r → ℝ} (hq : ∀ v, Tendsto (fun t => (Z t).halfForm v) atTop (𝓝 (q v))) :
    0 < (∫ v,poissonProduct B L q v).re ∧
      Tendsto (fun t => (Z t).fullMass.re) atTop (𝓝 (∫ v,poissonProduct B L q v).re) := by
  obtain ⟨hi,ht⟩ := h.full_limit ha hC hb hz hr hq
  exact ⟨h.positive hi,(Complex.continuous_re.tendsto _).comp ht⟩

theorem positive_subsequence (ha : Tendsto (fun t => (s t).a) atTop atTop)
    (hC : 1 ≤ C) (hb : ∀ᶠ t in atTop, ((s t).b:ℝ) ≤ C*(s t).a)
    (hz : ∀ᶠ t in atTop, (Z t).Regular A) : PositiveSubsequence Z := by
  obtain ⟨φ,hφ,hr,B,L,hp,q,hq⟩ := profile_form_subsequence Z hz
  have ht := hφ.tendsto_atTop
  exact ⟨φ,hφ,_,hp.real_limit (Z:=fun t => Z (φ t)) (ha.comp ht) hC
    (ht.eventually hb) (ht.eventually hz) hr hq⟩

theorem bounded_limit (r : ℕ) : BoundaryLimit r :=
  fun _ _ hC _ _ _ _ ha hb hz _ => positive_subsequence ha hC.le hb hz

end
end Foulkes.FixedScale.LargeBox
