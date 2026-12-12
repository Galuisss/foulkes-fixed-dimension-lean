import Foulkes.Transition.EmptyLocal.TaylorWall
import Foulkes.Transition.EmptyLocal.KeptCut

namespace Foulkes.FixedScale.Transition.EmptyLocal

open Finset Real Equiv Spatial Spatial.Sample Walls
open LargeBox (Phases)
open LargeBox.Saddle (chord)
open scoped Classical
noncomputable section

variable {r : ℕ}

/-- The fixed-disk primary error from changing only the growing Weyl angles.
The analytic input includes Gaussian padding and has no singleton factors. -/
def primary_wallControl (x : Sample r) (ν : Fin (r+2) → ℝ) (B : Finset (Fin (r+2)))
    (G : Subgroup (Perm (Fin (r+2)))) (R : ℝ) (P : ChamberAmplitude r) (A : Phases r → ℂ)
    (δ C : ℝ) (hC : 0 ≤ C) (hν : StrictAnti ν) (hn : ∀ i, ν i < 0)
    (hSlack : ∀ i, slack ν i ≤ 2*slack x.z.v i)
    (hSlack' : ∀ i, slack x.z.v i ≤ 2*slack ν i)
    (hFix : ∀ σ : G, ∀ i ∈ B, σ.val i = i)
    (hNear : ∀ i j, i < j → dividedGap ν (slack x.z.v) (i,j) ≤ δ → swap i j ∈ G)
    (hBase : ∀ v ∈ x.inversionDomain false ∩ centralDomain x G R,
      P v (base ν) = A v*padding (v 0))
    (hP : ∀ v ∈ x.inversionDomain false ∩ centralDomain x G R, ∀ σ : G,
      P v (base ν ∘ σ.val) = P (x.orbit false σ.val v) (base ν))
    (hi : ∀ v, x.Inside (1+‖v‖^2) (x.phi false v))
    (hSubset : ∀ v : Phases r, ∀ σ : G,
      disk (ν ∘ σ.val) (slack x.z.v ∘ σ.val) (δ/(1+‖v‖^2)) ⊆ disk ν (slack x.z.v) 1)
    (hDisk : ∀ v ∈ x.inversionDomain false ∩ centralDomain x G R, ∀ σ : G,
      ∀ p ∈ disk (ν ∘ σ.val) (slack x.z.v ∘ σ.val) (δ/(1+‖v‖^2)),
        DifferentiableAt ℂ (P v) p ∧
          ‖P v p‖ ≤ C/(1+‖v‖^2)^((r+3)+2*wallDegree r+(r+2))) :
    WallControlAt x ν (fullPrimaryKernelAt x ν ((centralDomain x G R).indicator A) -
      principalKernelAt x ν B ((centralDomain x G R).indicator A)) δ
      (keptErrorSize x B (C*singletonCost^(r+2))) := by
  let F : ChamberAmplitude r := fun v p => P v p * chamberSingletonRatio ν (x.phi false v) p
  have hF : ∀ v ∈ x.inversionDomain false ∩ centralDomain x G R, ∀ σ : G,
      F v (base ν ∘ σ.val) = F (x.orbit false σ.val v) (base ν) := by
    intro v hv σ
    simp only [F,hP v hv σ,chamberSingletonRatio_relabel]
  have hF₀ : ∀ v ∈ x.inversionDomain false,
      centralAmplitudeCut x G R F v (base ν) =
        (centralDomain x G R).indicator A v*singletonRatioAt ν (x.phi false v)*
          (Sample.padding false v:ℂ) := by
    intro v hv
    by_cases hU : v ∈ centralDomain x G R
    · rw [centralAmplitudeCut,ite_eq_left hU,Set.indicator_of_mem hU]
      have he : leg (x.phi false v) (base ν) = mixedPoint ν (x.phi false v) := by
        funext i
        simp only [leg,base,mixedPoint,chord,Complex.ofReal_exp]
      simp only [F,hBase v ⟨hv,hU⟩,chamberSingletonRatio,he,singletonRatioAt,padding,Sample.padding,
        Bool.false_eq_true,ite_false]
      ring
    · rw [centralAmplitudeCut,ite_eq_right hU,Set.indicator_of_notMem hU]
      simp
  rw [← keptError_eq_sub x ν B (centralAmplitudeCut x G R F)
    ((centralDomain x G R).indicator A) hF₀]
  have hCost : 0 < singletonCost := by unfold singletonCost; positivity
  refine kept_wallControl_central x ν B G R F δ _ (mul_nonneg hC (pow_nonneg hCost.le _))
    hν hn hSlack hFix hNear hF hi hSubset ?_
  intro v hv σ p hp
  obtain ⟨hD,hB⟩ := hDisk v hv σ p hp
  have hS : DifferentiableAt ℂ (chamberSingletonRatio ν (x.phi false v)) p := by
    unfold chamberSingletonRatio
    simp only [inversionSingletons,ite_true,leg,chord]
    fun_prop
  refine ⟨hD.mul hS,?_⟩
  let H := 1+‖v‖^2
  have hH : 0 < H := by unfold H; positivity
  have he := norm_chamberSingletonRatio_le hn (slack_pos x.z.neg)
    (fun i => sub_le_self _ (exp_pos _).le) hSlack' (hSubset v σ hp)
    (le_add_of_nonneg_right (sq_nonneg _)) (hi v)
  simp only [F,norm_mul]
  refine (mul_le_mul hB he (norm_nonneg _) (div_nonneg hC (pow_nonneg hH.le _))).trans_eq ?_
  change C/H^((r+3)+2*wallDegree r+(r+2))*(singletonCost*H)^(r+2) =
    C*singletonCost^(r+2)/H^((r+3)+2*wallDegree r)
  have hH' : H ≠ 0 := hH.ne'
  rw [pow_add H ((r+3)+2*wallDegree r) (r+2),mul_pow]
  field_simp [pow_ne_zero _ hH']

end
end Foulkes.FixedScale.Transition.EmptyLocal
