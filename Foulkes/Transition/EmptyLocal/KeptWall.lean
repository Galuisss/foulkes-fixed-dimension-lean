import Foulkes.Transition.EmptyLocal.PhaseWeyl
import Foulkes.Transition.EmptyLocal.Comparison

namespace Foulkes.FixedScale.Transition.EmptyLocal

open Finset Real Equiv Spatial Spatial.Sample Walls
open LargeBox (Phases)
open LargeBox.Saddle (chord)
open scoped Classical
noncomputable section

variable {r : ℕ}

def keptError (x : Sample r) (ν : Fin (r+2) → ℝ) (B : Finset (Fin (r+2)))
    (F : ChamberAmplitude r) : Phases r → ℂ :=
  (x.inversionDomain false).indicator fun v => chamberError x B F F v (base ν)/(weylAt ν:ℂ)

def keptErrorSize (x : Sample r) (B : Finset (Fin (r+2))) (C : ℝ) : ℝ :=
  C*(wallDegree r:ℝ)*x.stepsize B*phaseCost^wallDegree r

/-- The fixed-disk control for the main term's Weyl-angle replacement. -/
def kept_wallControl (x : Sample r) (ν : Fin (r+2) → ℝ) (B : Finset (Fin (r+2)))
    (G : Subgroup (Perm (Fin (r+2)))) (F : ChamberAmplitude r) (δ C : ℝ) (hC : 0 ≤ C)
    (hν : StrictAnti ν) (hn : ∀ i, ν i < 0) (hSlack : ∀ i, slack ν i ≤ 2*slack x.z.v i)
    (hFix : ∀ σ : G, ∀ i ∈ B, σ.val i = i)
    (hNear : ∀ i j, i < j → dividedGap ν (slack x.z.v) (i,j) ≤ δ → swap i j ∈ G)
    (hF : ∀ v ∈ x.inversionDomain false, ∀ σ : G,
      F v (base ν ∘ σ.val) = F (x.orbit false σ.val v) (base ν))
    (hi : ∀ v, x.Inside (1+‖v‖^2) (x.phi false v))
    (hSubset : ∀ v : Phases r, ∀ σ : G,
      Walls.disk (ν ∘ σ.val) (slack x.z.v ∘ σ.val) (δ/(1+‖v‖^2)) ⊆
        Walls.disk ν (slack x.z.v) 1)
    (hDisk : ∀ v ∈ x.inversionDomain false, ∀ σ : G,
      ∀ p ∈ Walls.disk (ν ∘ σ.val) (slack x.z.v ∘ σ.val) (δ/(1+‖v‖^2)),
        DifferentiableAt ℂ (F v) p ∧ ‖F v p‖ ≤ C/(1+‖v‖^2)^((r+3)+2*wallDegree r)) :
    WallControlAt x ν (keptError x ν B F) δ (keptErrorSize x B C) := by
  refine ⟨G,chamberError x B F F,?_,?_,hNear,?_⟩
  · intro v hv
    rw [keptError,Set.indicator_of_notMem hv]
  · apply chamberError_orbit x ν B G F F _ hFix hF hF
    intro v hv
    rw [keptError,Set.indicator_of_mem hv]
  · intro v hv σ p hp
    obtain ⟨hF',hBound⟩ := hDisk v hv σ p hp
    have hDiff (φ : Fin (r+2) → ℝ) :
        DifferentiableAt ℂ (fun p => inversionWeyl true (leg φ p)) p := by
      simp_rw [← edges_prod]
      unfold leg chord
      fun_prop
    have he := norm_weyl_kept_error_le x hν hn hSlack B v (hi v) (hSubset v σ hp)
    have hH : 0 < 1+‖v‖^2 := by positivity
    let H := 1+‖v‖^2
    let J := wallDegree r
    refine ⟨(hF'.mul (hDiff _)).sub (hF'.mul (hDiff _)),?_⟩
    rw [chamberError,← mul_sub,norm_mul]
    refine (mul_le_mul hBound he (norm_nonneg _) (div_nonneg hC (pow_nonneg hH.le _))).trans_eq ?_
    change C/H^((r+3)+2*J)*((J:ℝ)*x.stepsize B*(phaseCost*H)^J*spanAt ν (slack x.z.v)) =
      C*(J:ℝ)*x.stepsize B*phaseCost^J/H^((r+3)+J)*spanAt ν (slack x.z.v)
    have hN : H ≠ 0 := hH.ne'
    rw [show (r+3)+2*J = ((r+3)+J)+J by omega,pow_add H ((r+3)+J) J,mul_pow]
    field_simp [pow_ne_zero _ hN]

/-- The primary amplitude with all physical Weyl angles still present. -/
def fullPrimaryKernelAt (x : Sample r) (ν : Fin (r+2) → ℝ)
    (A : Phases r → ℂ) : Phases r → ℂ :=
  (x.inversionDomain false).indicator fun v =>
    A v * (inversionWeyl true (mixedPoint ν (x.phi false v))/(weylAt ν:ℂ)) *
      singletonRatioAt ν (x.phi false v) * (Sample.padding false v:ℂ)

theorem keptError_eq_sub (x : Sample r) (ν : Fin (r+2) → ℝ) (B : Finset (Fin (r+2)))
    (F : ChamberAmplitude r) (A : Phases r → ℂ)
    (hF : ∀ v ∈ x.inversionDomain false, F v (base ν) =
      A v * singletonRatioAt ν (x.phi false v) * (Sample.padding false v:ℂ)) :
    keptError x ν B F =
      fullPrimaryKernelAt x ν A - principalKernelAt x ν B A := by
  funext v
  unfold keptError fullPrimaryKernelAt principalKernelAt
  by_cases hv : v ∈ x.inversionDomain false
  · simp only [Set.indicator_of_mem hv,Pi.sub_apply,chamberError,hF v hv,keptWeylRatio]
    have he (φ : Fin (r+2) → ℝ) : leg φ (base ν) = mixedPoint ν φ := by
      funext i
      simp only [leg,base,LargeBox.Saddle.chord,mixedPoint,Complex.ofReal_exp]
    rw [he,he]
    ring
  · simp [hv]

end
end Foulkes.FixedScale.Transition.EmptyLocal
