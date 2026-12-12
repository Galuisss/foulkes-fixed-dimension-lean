import Foulkes.Transition.EmptyExpansion.Normalization
import Foulkes.Transition.EmptyExpansion.Measurable
import Foulkes.Transition.EmptyExpansion.Symmetry
import Foulkes.Transition.EmptyCenter.Envelope

namespace Foulkes.FixedScale.Transition.EmptyExpansion

open Finset Real Spatial EmptyCenter EmptySign EmptyComplex
open LargeBox (Phases)
open LargeBox.Saddle (chord)
noncomputable section

variable {r : ℕ}

/-- The primary spatial amplitude including the padding coordinate. -/
def primary (x : Sample r) (q : Configuration r) (t s ξ : ℝ)
    (V : Phases r) (p : Fin (r+2) → ℂ) : ℂ :=
  carrier x q t (s:ℂ) (ξ:ℂ) p V * EmptyLocal.padding (V 0)

/-- The normalized correction using the continued count and tilt. -/
def secondary (x : Sample r) (q : Configuration r) (t : ℝ) (S X : (Fin (r+2) → ℂ) → ℂ)
    (k : ℕ) (ω : ℝ) (V : Phases r) (p : Fin (r+2) → ℂ) : ℂ :=
  correctionTerm x q t (S p) (X p) p V k ω * EmptyLocal.padding (V 0)

private theorem axisAdmissible_real_count (q : Configuration r) {p : ℂ} {s : ℝ}
    (hp : p.re < 0) (hs : s < (q.a:ℝ)+1) : AxisAdmissible q p (s:ℂ) := by
  apply AxisAdmissible.of_first hp
  have h : (p*((q.a:ℂ)+1-(s:ℂ))).re = p.re*((q.a:ℝ)+1-s) := by
    simp [Complex.mul_re]
  rw [h]
  exact mul_neg_of_neg_of_pos hp (sub_pos.mpr hs)

theorem analyticAt_primary (x : Sample r) (q : Configuration r) (t s ξ : ℝ)
    (V : Phases r) {p : Fin (r+2) → ℂ} (hp : (p 0).re < 0) (hs : s < (q.a:ℝ)+1)
    (hColor : ColorAdmissible q p (ξ:ℂ)) : AnalyticAt ℂ (primary x q t s ξ V) p := by
  let φ := x.phi false V
  have hp' : (move p φ 0).re < 0 := by simpa [move,phase,Complex.mul_re] using hp
  have h := analyticAt_mixedCenter q t φ analyticAt_id
    (analyticAt_const (v:=(s:ℂ))) (analyticAt_const (v:=(ξ:ℂ)))
    (axisAdmissible_real_count q hp hs) (axisAdmissible_real_count q hp' hs) hColor
  exact ((analyticAt_cexp.comp h).mul analyticAt_const).mul analyticAt_const

private theorem analyticAt_insertion {p : Fin (r+2) → ℂ} {P : (Fin (r+2) → ℂ) → Fin (r+2) → ℂ}
    {S X : (Fin (r+2) → ℂ) → ℂ} (q : Configuration r) (hP : AnalyticAt ℂ P p)
    (hS : AnalyticAt ℂ S p) (hX : AnalyticAt ℂ X p)
    (hA : AxisAdmissible q (P p 0) (S p)) (hC : ColorAdmissible q (P p) (X p)) :
    AnalyticAt ℂ (fun z => complexInsertion q.a q.b (P z) (S z) (X z)) p :=
  analyticAt_complexInsertion hP hS hX q.a_le_b hA.axis_neg
    (fun i hi => hA.numerator_b i (mem_range.mpr ((mem_range.mp hi).trans_le (Nat.sub_le _ _))))
    hC.color_a hC.color_b

theorem analyticAt_secondary (x : Sample r) (q : Configuration r) (t : ℝ)
    {S X : (Fin (r+2) → ℂ) → ℂ} (k : ℕ) (ω : ℝ) (V : Phases r) {p : Fin (r+2) → ℂ}
    (hS : AnalyticAt ℂ S p) (hX : AnalyticAt ℂ X p) (hAxis : AxisAdmissible q (p 0) (S p))
    (hMove : AxisAdmissible q (move p (x.phi false V) 0) (S p)) (hColor : ColorAdmissible q p (X p)) :
    AnalyticAt ℂ (secondary x q t S X k ω V) p := by
  let φ := x.phi false V
  have hφ : AnalyticAt ℂ (fun z => move z φ) p := analyticAt_move analyticAt_id φ
  have hC := (colorAdmissible_move_iff φ).mpr hColor
  have hCarrier := (analyticAt_cexp.comp (analyticAt_mixedCenter q t φ analyticAt_id hS hX hAxis hMove hColor)).mul
    (analyticAt_const (v:=chord (x.inversionPhase false V)))
  have hMoveIns := analyticAt_insertion q hφ hS hX hMove hC
  have hBaseIns := analyticAt_insertion q analyticAt_id hS hX hAxis hColor
  have hCorr := analyticAt_correction q t k hφ hS hX hMove hC
  exact (hCarrier.mul (((hMoveIns.add hCorr).sub hBaseIns).div_const)).mul analyticAt_const

theorem analyticAt_secondary_glob (x : Sample r) {q : Configuration r} {t : ℝ}
    {w ν : Fin (r+2) → ℝ} {ρ s₀ D T : ℝ} (C : Center q.a q.b t w ν ρ s₀ D T)
    (k : ℕ) (ω : ℝ) (V : Phases r) {p : Fin (r+2) → ℂ} (hp : p ∈ orbitDisk w ν ρ)
    (hAxis : AxisAdmissible q (p 0) (C.Sglob p))
    (hMove : AxisAdmissible q (move p (x.phi false V) 0) (C.Sglob p))
    (hColor : ColorAdmissible q p (C.Xiglob p)) :
    AnalyticAt ℂ (secondary x q t C.Sglob C.Xiglob k ω V) p :=
  analyticAt_secondary x q t k ω V (C.analytic_Sglob p hp) (C.analytic_Xiglob p hp) hAxis hMove hColor

private theorem carrier_relabel (x : Sample r) (q : Configuration r) (t : ℝ) (s ξ : ℂ)
    (σ : Equiv.Perm (Fin (r+2))) (hσ : σ 0 = 0) (V : Phases r) (p : Fin (r+2) → ℂ) :
    carrier x q t s ξ (p ∘ σ) V = carrier x q t s ξ p (x.orbit false σ V) := by
  have h := mixedCenter_orbit x q t s ξ σ hσ (p ∘ σ) V
  have hP : (p ∘ σ) ∘ σ.symm = p := by funext i; simp
  rw [hP] at h
  simp only [carrier,h,x.orbit_phase]

theorem primary_relabel (x : Sample r) (q : Configuration r) (t s ξ : ℝ)
    (σ : Equiv.Perm (Fin (r+2))) (hσ : σ 0 = 0) (V : Phases r) (p : Fin (r+2) → ℂ) :
    primary x q t s ξ V (p ∘ σ) = primary x q t s ξ (x.orbit false σ V) p := by
  simp only [primary,carrier_relabel x q t (s:ℂ) (ξ:ℂ) σ hσ V p,x.orbit_count]

private theorem correctionTerm_relabel (x : Sample r) (q : Configuration r) (t : ℝ) (s ξ : ℂ)
    (k : ℕ) (ω : ℝ) (σ : Equiv.Perm (Fin (r+2))) (hσ : σ 0 = 0)
    (V : Phases r) (p : Fin (r+2) → ℂ) :
    correctionTerm x q t s ξ (p ∘ σ) V k ω = correctionTerm x q t s ξ p (x.orbit false σ V) k ω := by
  have hMove : move (p ∘ σ) (x.phi false V) = move p (x.phi false (x.orbit false σ V)) ∘ σ := by
    rw [x.orbit_phi]
    funext i
    simp [move,phase]
  simp only [correctionTerm,change,carrier_relabel x q t s ξ σ hσ V p,hMove,
    inserted_perm q t s ξ σ hσ,complexInsertion_perm q.a q.b σ hσ p s ξ]

theorem secondary_relabel (x : Sample r) (q : Configuration r) (t : ℝ)
    {S X : (Fin (r+2) → ℂ) → ℂ} (k : ℕ) (ω : ℝ)
    (σ : Equiv.Perm (Fin (r+2))) (hσ : σ 0 = 0) (V : Phases r) (p : Fin (r+2) → ℂ)
    (hS : S (p ∘ σ) = S p) (hX : X (p ∘ σ) = X p) :
    secondary x q t S X k ω V (p ∘ σ) = secondary x q t S X k ω (x.orbit false σ V) p := by
  simp only [secondary,hS,hX,correctionTerm_relabel x q t (S p) (X p) k ω σ hσ V p,x.orbit_count]

theorem secondary_glob_relabel (x : Sample r) {q : Configuration r} {t : ℝ}
    {w ν : Fin (r+2) → ℝ} {ρ s₀ D T : ℝ} (C : Center q.a q.b t w ν ρ s₀ D T)
    (k : ℕ) (ω : ℝ) (σ : Equiv.Perm (Fin (r+2))) (hσ : σ 0 = 0) (V : Phases r)
    {p : Fin (r+2) → ℂ} (hp : p ∈ orbitDisk w ν ρ) :
    secondary x q t C.Sglob C.Xiglob k ω V (p ∘ σ) =
      secondary x q t C.Sglob C.Xiglob k ω (x.orbit false σ V) p :=
  secondary_relabel x q t k ω σ hσ V p (C.glob_relabel σ hσ hp).1 (C.glob_relabel σ hσ hp).2

theorem primary_apply_base (x : Sample r) (q : Configuration r) (t s ξ : ℝ)
    (ν : Fin (r+2) → ℝ) (V : Phases r) :
    primary x q t s ξ V (base ν) = carrier x q t (s:ℂ) (ξ:ℂ) (base ν) V * EmptyLocal.padding (V 0) := rfl

theorem secondary_apply_base (x : Sample r) (q : Configuration r) (t s ξ : ℝ)
    {S X : (Fin (r+2) → ℂ) → ℂ} (k : ℕ) (ω : ℝ) (ν : Fin (r+2) → ℝ)
    (hS : S (base ν) = (s:ℂ)) (hX : X (base ν) = (ξ:ℂ)) (V : Phases r) :
    secondary x q t S X k ω V (base ν) =
      correctionTerm x q t (s:ℂ) (ξ:ℂ) (base ν) V k ω * EmptyLocal.padding (V 0) := by
  rw [secondary,hS,hX]

section RealChart

private theorem glob_base_values {q : Configuration r} {t : ℝ} {w ν : Fin (r+2) → ℝ} {ρ s₀ D T : ℝ}
    (C : Center q.a q.b t w ν ρ s₀ D T) (hw : ∀ i, w i < 0) (hρ : 0 < ρ) (hD : 0 ≤ D)
    (hs : interpolatedCountMean q.a q.b (fun i => exp (ν i)) t
      (interpolatedCountTilt q.a q.b (ν 0) t s₀) = s₀) :
    C.Sglob (base ν) = s₀ ∧ C.Xiglob (base ν) = (interpolatedCountTilt q.a q.b (ν 0) t s₀:ℂ) :=
  C.glob_atReal (Equiv.refl _) rfl hw hρ hD hs

theorem secondary_glob_apply_base (x : Sample r) {q : Configuration r} {t : ℝ}
    {w ν : Fin (r+2) → ℝ} {ρ s₀ D T : ℝ} (C : Center q.a q.b t w ν ρ s₀ D T)
    (hw : ∀ i, w i < 0) (hρ : 0 < ρ) (hD : 0 ≤ D)
    (hs : interpolatedCountMean q.a q.b (fun i => exp (ν i)) t
      (interpolatedCountTilt q.a q.b (ν 0) t s₀) = s₀) (k : ℕ) (ω : ℝ) (V : Phases r) :
    secondary x q t C.Sglob C.Xiglob k ω V (base ν) =
      correctionTerm x q t (s₀:ℂ) (interpolatedCountTilt q.a q.b (ν 0) t s₀:ℂ) (base ν) V k ω *
        EmptyLocal.padding (V 0) :=
  secondary_apply_base x q t _ _ k ω ν (glob_base_values C hw hρ hD hs).1 (glob_base_values C hw hρ hD hs).2 V

theorem measurable_carrier (x : Sample r) (q : Configuration r) (t : ℝ) (s ξ : ℂ)
    (p : Fin (r+2) → ℂ) : Measurable (fun V => carrier x q t s ξ p V) := by
  have hφ := (x.phi_continuous false).measurable
  have hψ := (x.psi_continuous false).measurable
  simp only [carrier,mixedCenter,endpointCenter,axisSum,centered,potential,density,spatialLog,phase,
    chord,Sample.inversionPhase]
  fun_prop

theorem measurable_primary (x : Sample r) (q : Configuration r) (t s ξ : ℝ)
    (p : Fin (r+2) → ℂ) : Measurable (fun V => primary x q t s ξ V p) := by
  apply (measurable_carrier x q t (s:ℂ) (ξ:ℂ) p).mul
  unfold EmptyLocal.padding
  fun_prop

private theorem measurable_insertion_move (x : Sample r) (q : Configuration r)
    (ν : Fin (r+2) → ℝ) (s ξ : ℂ) :
    Measurable (fun V : Phases r => complexInsertion q.a q.b (move (base ν) (x.phi false V)) s ξ) := by
  have hφ := (x.phi_continuous false).measurable
  simp only [complexInsertion,complexCountInsertion,axisLogComplex,axisNumeratorAt,
    complexPositiveCountPressure,positiveWeight,move,phase]
  fun_prop

theorem measurable_secondary (x : Sample r) (q : Configuration r) (t s ξ : ℝ)
    {S X : (Fin (r+2) → ℂ) → ℂ} (k : ℕ) (ω : ℝ) (ν : Fin (r+2) → ℝ)
    (hS : S (base ν) = (s:ℂ)) (hX : X (base ν) = (ξ:ℂ)) (hν : ∀ i, ν i < 0)
    (hs : s < (q.a:ℝ)+1) (hξ : ξ ≤ 0) : Measurable (fun V => secondary x q t S X k ω V (base ν)) := by
  simp only [secondary_apply_base x q t s ξ k ω ν hS hX,correctionTerm,change,inserted]
  have hc := measurable_carrier x q t (s:ℂ) (ξ:ℂ) (base ν)
  have hi := measurable_insertion_move x q ν (s:ℂ) (ξ:ℂ)
  have hr := measurable_correction q x t s ξ ν hν hs hξ k
  refine (hc.mul (((hi.add hr).sub measurable_const).div_const (ω:ℂ))).mul ?_
  unfold EmptyLocal.padding
  fun_prop

theorem measurable_secondary_glob (x : Sample r) {q : Configuration r} {t : ℝ}
    {w ν : Fin (r+2) → ℝ} {ρ s₀ D T : ℝ} (C : Center q.a q.b t w ν ρ s₀ D T)
    (hw : ∀ i, w i < 0) (hρ : 0 < ρ) (hD : 0 ≤ D)
    (hs : interpolatedCountMean q.a q.b (fun i => exp (ν i)) t
      (interpolatedCountTilt q.a q.b (ν 0) t s₀) = s₀) (k : ℕ) (ω : ℝ)
    (hν : ∀ i, ν i < 0) (hs₀ : s₀ < (q.a:ℝ)+1) (ht : t ∈ Set.Icc 0 1) :
    Measurable (fun V => secondary x q t C.Sglob C.Xiglob k ω V (base ν)) := by
  have hξ := interpolatedCountTilt_nonpos (hν 0) ht hs₀
    (hs₀.trans_le (add_le_add (Nat.cast_le.mpr q.a_le_b) le_rfl))
  exact measurable_secondary x q t _ _ k ω ν
    (glob_base_values C hw hρ hD hs).1 (glob_base_values C hw hρ hD hs).2 hν hs₀ hξ

end RealChart
end
end Foulkes.FixedScale.Transition.EmptyExpansion
