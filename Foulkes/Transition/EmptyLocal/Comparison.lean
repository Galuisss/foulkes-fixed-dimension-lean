import Foulkes.Transition.EmptyLocal.PrincipalAt
import Foulkes.Transition.EmptyLocal.MixedWeyl
import Foulkes.Transition.EmptyLocal.Actual
import Foulkes.Transition.EmptyCountCertificate

namespace Foulkes.FixedScale.Transition.EmptyLocal

open Finset Foulkes.Finite Real MeasureTheory Filter Topology Spatial Spatial.Sample Walls Equiv
open LargeBox (Phases window atomPhase)
open scoped Classical
noncomputable section

variable {r : ℕ}

/-- The error after the physical central cut and before Weyl division. -/
structure WallControlAt (x : Sample r) (ν : Fin (r+2) → ℝ) (K : Phases r → ℂ) (δ ε : ℝ) where
  group : Subgroup (Perm (Fin (r+2)))
  analytic : Phases r → (Fin (r+2) → ℂ) → ℂ
  outside : ∀ v ∉ x.inversionDomain false, K v = 0
  orbit : WallOrbitWith x ν (weylAt ν) group analytic K
  close : ∀ i j, i < j → dividedGap ν (slack x.z.v) (i,j) ≤ δ → swap i j ∈ group
  disk : ∀ v ∈ x.inversionDomain false, ∀ σ : group,
    ∀ p ∈ Walls.disk (ν ∘ σ.val) (slack x.z.v ∘ σ.val) (δ/(1+‖v‖^2)),
      DifferentiableAt ℂ (analytic v) p ∧
        ‖analytic v p‖ ≤ (ε/(1+‖v‖^2)^((r+3)+wallDegree r))*spanAt ν (slack x.z.v)

theorem WallControlAt.integral_le {x : Sample r} {ν : Fin (r+2) → ℝ} {K : Phases r → ℂ} {δ ε : ℝ}
    (h : WallControlAt x ν K δ ε) (hν : StrictAnti ν) (hK : Integrable K) (hδ : 0 < δ) (hδ' : δ ≤ 1) (hε : 0 ≤ ε) :
    ‖∫ v, K v‖ ≤ ε*wallCost r δ :=
  norm_integral_wallErrorAt_le x ν hν h.group h.analytic K h.orbit h.outside hK hδ hδ' hε h.close h.disk

/-- A dominated Gaussian–Poisson central approximation and a vanishing outer
integral give a strictly positive limit for the normalized actual spatial integral. -/
theorem integral_limit_of_centralAt {s : ℕ → Sample r} {ν : ℕ → Fin (r+2) → ℝ} {B : Finset (Fin (r+2))}
    {L : Fin (r+2) → ℕ} {M : ℝ} (h : Profile s B L) (hr : Regime s M)
    (hNear : ∀ i, Tendsto (fun t => exp (ν t i-(s t).z.v i)) atTop (𝓝 1))
    (hν : ∀ᶠ t in atTop, StrictAnti (ν t) ∧ ∀ i, ν t i < 0)
    (hSlack : ∀ᶠ t in atTop, ∀ i, slack (s t).z.v i ≤ 2*slack (ν t) i)
    (A center full : ℕ → Phases r → ℂ) (q : Phases r → ℝ)
    (hm : ∀ t, Measurable (A t)) (hc : ∀ᶠ t in atTop, Integrable (center t)) (hf : ∀ᶠ t in atTop, Integrable (full t))
    (hA : ∀ᵐ v, v ∈ window (offset B) (labels L) →
      Tendsto (fun t => A t v) atTop
        (𝓝 ((exp (-q (cut B v)):ℂ)* ∏ i ∈ offset B, Complex.exp (atomPhase (labels L) v i))))
    (hEnvelope : ∃ D ≥ 0, ∀ᶠ t in atTop, ∀ v ∈ (s t).inversionDomain false,
      ‖A t v‖ * Sample.padding false v ≤ D/(1+‖v‖^2)^((r+3)+(r+2)))
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0))
    (hWalls : ∀ᶠ t in atTop, 0 ≤ ε t ∧
      Nonempty (WallControlAt (s t) (ν t) (center t - principalKernelAt (s t) (ν t) B (A t)) δ (ε t)))
    (hOuter : Tendsto (fun t => ∫ v, full t v - center t v) atTop (𝓝 0)) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun t => ∫ v, full t v) atTop (𝓝 (c:ℂ)) := by
  obtain ⟨hi,c,hc₀,ht⟩ := integral_principalAt_limit h hr hNear hν hSlack A q hm hA hEnvelope
  have hWallLimit : Tendsto (fun t => ∫ v, center t v - principalKernelAt (s t) (ν t) B (A t) v)
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa only [zero_mul] using hε.mul_const (wallCost r δ))
    filter_upwards [hc,hi,hWalls,hν] with t hc hi ht hν
    obtain ⟨hε₀,⟨W⟩⟩ := ht
    exact W.integral_le hν.1 (hc.sub hi) hδ hδ' hε₀
  refine ⟨c,hc₀,?_⟩
  have hT := hOuter.add (hWallLimit.add ht)
  simp only [zero_add] at hT
  refine hT.congr' ?_
  filter_upwards [hc,hf,hi] with t hc hf hi
  rw [integral_sub hf hc,integral_sub hc hi,sub_add_cancel,sub_add_cancel]

/-- A relative spatial integral estimate supplies the empty-count certificate
for the actual interpolation curve. -/
theorem emptyCount_of_spatialIntegralsAt (q : Configuration r) (J : ℕ) (hJ : J ≤ q.a)
    (x : ℝ → Sample r) (ν : ℝ → Fin (r+2) → ℝ) (S A B c : ℝ → ℝ) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hν : ∀ t ∈ Set.Icc (0:ℝ) 1, StrictAnti (ν t) ∧ ∀ i, ν t i < 0)
    (hL : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ i, (x t).L i = q.rows i.succ + weightStaircase (r+2) i)
    (hω : ∀ t ∈ Set.Icc (0:ℝ) 1, B t+δ ≤ A t)
    (hP : ∀ t ∈ Set.Icc (0:ℝ) 1, 2*δ ≤ spatialPrefactorAt (x t) (ν t)*c t)
    (hS : ∀ t ∈ Set.Icc (0:ℝ) 1, HasDerivAt S (-(A t-B t)) t)
    (hIntegral : ∀ t ∈ Set.Icc (0:ℝ) 1,
      ‖(∫ v, actualKernelAt (x t) (ν t) q J t (S t) (A t-B t) v) - (c t:ℂ)‖ ≤ c t/2)
    (hleft : |CountCurve.remainder q q.b q.a J| ≤ δ^2/8*exp (S 0))
    (hright : |CountCurve.remainder q q.a q.b J| ≤ δ^2/8*exp (S 1)) :
    Nonempty (EmptyCount q) := by
  refine emptyCount_of_relative_derivative q J hJ S A B (fun t => spatialPrefactorAt (x t) (ν t)*c t)
    hδ hδ' hω hP hS ?_ hleft hright
  intro t ht
  have hω₀ : 0 < A t-B t := by linarith only [hω t ht,hδ]
  obtain ⟨hν₁,hν₂⟩ := hν t ht
  have hF := neg_deriv_eq_actualKernelAt (x t) (ν t) (hν₂ 0) (leadingAt_pos hν₁ hν₂).ne'
    q J t (S t) (A t-B t) (hL t ht) hω₀.ne'
  let I := ∫ v, actualKernelAt (x t) (ν t) q J t (S t) (A t-B t) v
  let D := spatialPrefactorAt (x t) (ν t)*exp (S t)*(A t-B t)
  have hD : 0 ≤ D :=
    (mul_pos (mul_pos (spatialPrefactorAt_pos _ hν₁ hν₂) (exp_pos _)) hω₀).le
  have hI : |c t-I.re| ≤ c t/2 := by
    rw [abs_sub_comm]
    have hh : |I.re-c t| ≤ ‖I-(c t:ℂ)‖ := by
      simpa only [Complex.sub_re,Complex.ofReal_re] using Complex.abs_re_le_norm (I-(c t:ℂ))
    exact hh.trans (hIntegral t ht)
  have he : deriv (CountCurve.curve q J) t +
      spatialPrefactorAt (x t) (ν t)*c t*exp (S t)*(A t-B t) = D*(c t-I.re) := by
    change -deriv (CountCurve.curve q J) t = D*I.re at hF
    rw [show deriv (CountCurve.curve q J) t = -(D*I.re) by linarith only [hF]]
    unfold D
    ring
  rw [he,abs_mul,abs_of_nonneg hD]
  exact (mul_le_mul_of_nonneg_left hI hD).trans_eq (by unfold D; ring)

/-- A uniform positive lower bound on the exact normalized integral suffices
for the comparison certificate. -/
theorem emptyCount_of_positive_spatialIntegralsAt (q : Configuration r) (J : ℕ) (hJ : J ≤ q.a)
    (x : ℝ → Sample r) (ν : ℝ → Fin (r+2) → ℝ) (S A B : ℝ → ℝ) {δ : ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hν : ∀ t ∈ Set.Icc (0:ℝ) 1, StrictAnti (ν t) ∧ ∀ i, ν t i < 0)
    (hL : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ i, (x t).L i = q.rows i.succ + weightStaircase (r+2) i)
    (hω : ∀ t ∈ Set.Icc (0:ℝ) 1, B t+δ ≤ A t)
    (hP : ∀ t ∈ Set.Icc (0:ℝ) 1,
      2*δ ≤ spatialPrefactorAt (x t) (ν t)*
        (∫ v, actualKernelAt (x t) (ν t) q J t (S t) (A t-B t) v).re)
    (hS : ∀ t ∈ Set.Icc (0:ℝ) 1, HasDerivAt S (-(A t-B t)) t)
    (hleft : |CountCurve.remainder q q.b q.a J| ≤ δ^2/8*exp (S 0))
    (hright : |CountCurve.remainder q q.a q.b J| ≤ δ^2/8*exp (S 1)) :
    Nonempty (EmptyCount q) := by
  let I (t : ℝ) := (∫ v, actualKernelAt (x t) (ν t) q J t (S t) (A t-B t) v).re
  let P (t : ℝ) := spatialPrefactorAt (x t) (ν t)*I t
  refine emptyCount_of_relative_derivative q J hJ S A B P hδ hδ' hω hP hS ?_ hleft hright
  intro t ht
  have hω₀ : 0 < A t-B t := by linarith only [hω t ht,hδ]
  obtain ⟨hν₁,hν₂⟩ := hν t ht
  have h := neg_deriv_eq_actualKernelAt (x t) (ν t) (hν₂ 0) (leadingAt_pos hν₁ hν₂).ne'
    q J t (S t) (A t-B t) (hL t ht) hω₀.ne'
  have hEq : deriv (CountCurve.curve q J) t + P t*exp (S t)*(A t-B t) = 0 := by
    change -deriv (CountCurve.curve q J) t = spatialPrefactorAt (x t) (ν t)*exp (S t)*(A t-B t)*I t at h
    unfold P
    linarith only [h]
  rw [hEq,abs_zero]
  exact div_nonneg (mul_nonneg (mul_nonneg ((mul_pos (by norm_num : (0:ℝ) < 2) hδ).le.trans (hP t ht))
    (exp_pos _).le) hω₀.le) (by norm_num)

end
end Foulkes.FixedScale.Transition.EmptyLocal
