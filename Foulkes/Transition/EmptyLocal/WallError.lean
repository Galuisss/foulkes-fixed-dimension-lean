import Foulkes.FixedScale.Spatial.Domination

namespace Foulkes.FixedScale.Transition.EmptyLocal

open Finset Real Filter Topology MeasureTheory Spatial Spatial.Sample Walls Equiv
open LargeBox (Phases)
open scoped Classical
noncomputable section

variable {r : ℕ}

/-- The average over spatial phase permutations uses the full Weyl normalization. -/
def wallErrorWith (x : Sample r) (ν : Fin (r+2) → ℝ) (W : ℝ) (G : Subgroup (Perm (Fin (r+2))))
    (E : Phases r → (Fin (r+2) → ℂ) → ℂ) : Phases r → ℂ :=
  (x.inversionDomain false).indicator fun v =>
    alternating G (E v) (base ν) /
      ((Fintype.card G:ℂ)*(W:ℂ))

/-- On the unscaled angles the Weyl numerator transforms alternatingly.
This is the normalized change-of-variables identity for the analytic error. -/
def WallOrbitWith (x : Sample r) (ν : Fin (r+2) → ℝ) (W : ℝ) (G : Subgroup (Perm (Fin (r+2))))
    (E : Phases r → (Fin (r+2) → ℂ) → ℂ) (K : Phases r → ℂ) : Prop :=
  ∀ v ∈ x.inversionDomain false, ∀ σ : G,
    ((σ.val.sign:ℤ):ℂ) * E v (base ν ∘ σ.val) /
      (W:ℂ) = K (x.orbit false σ.val v)

theorem integral_wallErrorWith (x : Sample r) (ν : Fin (r+2) → ℝ) (W : ℝ) (G : Subgroup (Perm (Fin (r+2))))
    (E : Phases r → (Fin (r+2) → ℂ) → ℂ) (K : Phases r → ℂ)
    (hE : WallOrbitWith x ν W G E K)
    (hOutside : ∀ v ∉ x.inversionDomain false, K v = 0) (hK : Integrable K) :
    Integrable (wallErrorWith x ν W G E) ∧ (∫ v, wallErrorWith x ν W G E v) = ∫ v, K v := by
  have he (v : Phases r) : wallErrorWith x ν W G E v =
      (∑ σ : G, K (x.orbit false σ.val v)) / (Fintype.card G:ℂ) := by
    by_cases hv : v ∈ x.inversionDomain false
    · rw [wallErrorWith,Set.indicator_of_mem hv,alternating,mul_comm (Fintype.card G:ℂ),← div_div,sum_div]
      exact congrArg (· / (Fintype.card G:ℂ)) (sum_congr rfl (fun σ _ => hE v hv σ))
    · rw [wallErrorWith,Set.indicator_of_notMem hv]
      simp_rw [fun σ : G => hOutside _ (fun h => hv ((x.orbit_mem false σ.val v).mp h)),sum_const_zero,zero_div]
  have hm (σ : G) (_ : σ ∈ univ) : Integrable (fun v => K (x.orbit false σ.val v)) :=
    (x.orbit_preserving false σ.val).integrable_comp_of_integrable hK
  rw [show wallErrorWith x ν W G E = fun v => (∑ σ : G, K (x.orbit false σ.val v))/(Fintype.card G:ℂ)
    from funext he]
  refine ⟨(integrable_finsetSum _ hm).div_const _,?_⟩
  rw [integral_div,integral_finsetSum _ hm]
  simp_rw [x.orbit_integral false]
  rw [sum_const,card_univ,nsmul_eq_mul,mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

abbrev wallError (x : Sample r) := wallErrorWith x x.z.v (inversionWeyl true x.inversionRadius)

abbrev WallOrbit (x : Sample r) := WallOrbitWith x x.z.v (inversionWeyl true x.inversionRadius)

theorem integral_wallError (x : Sample r) (G : Subgroup (Perm (Fin (r+2))))
    (E : Phases r → (Fin (r+2) → ℂ) → ℂ) (K : Phases r → ℂ)
    (hE : WallOrbit x G E K)
    (hOutside : ∀ v ∉ x.inversionDomain false, K v = 0) (hK : Integrable K) :
    Integrable (wallError x G E) ∧ (∫ v, wallError x G E v) = ∫ v, K v :=
  integral_wallErrorWith x x.z.v (inversionWeyl true x.inversionRadius) G E K hE hOutside hK

def wallDegree (r : ℕ) : ℕ := (edges r true).card

def wallCost (r : ℕ) (δ : ℝ) : ℝ :=
  (2/radius r δ)^wallDegree r * (∫ v : Phases r, 1/(1+‖v‖^2)^(r+3))

theorem wallCost_nonneg {δ : ℝ} (hδ : 0 < δ) : 0 ≤ wallCost r δ := by
  have hr := radius_pos r hδ
  unfold wallCost
  exact mul_nonneg (by positivity) (integral_nonneg fun _ => by positivity)

/-- A decaying chamberwise error on shrinking disks gives an integrable error
after cancellation at every close Weyl wall. -/
theorem norm_integral_wallError_le (x : Sample r) (G : Subgroup (Perm (Fin (r+2))))
    (E : Phases r → (Fin (r+2) → ℂ) → ℂ) (K : Phases r → ℂ)
    (hOrbit : WallOrbit x G E K)
    (hOutside : ∀ v ∉ x.inversionDomain false, K v = 0) (hK : Integrable K)
    {δ ε : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) (hε : 0 ≤ ε)
    (hs : ∀ i j, i < j →
      dividedGap x.z.v (slack x.z.v) (i,j) ≤ δ → swap i j ∈ G)
    (hDisk : ∀ v ∈ x.inversionDomain false, ∀ σ : G,
      ∀ p ∈ disk (x.z.v ∘ σ.val) (slack x.z.v ∘ σ.val) (δ/(1+‖v‖^2)),
        DifferentiableAt ℂ (E v) p ∧
          ‖E v p‖ ≤ (ε/(1+‖v‖^2)^((r+3)+wallDegree r))*x.reference true) :
    ‖∫ v, K v‖ ≤ ε*wallCost r δ := by
  let C := ε*(2/radius r δ)^wallDegree r
  have hrad := radius_pos r hδ
  have hC : 0 ≤ C := by unfold C; positivity
  have hb (v : Phases r) : ‖wallError x G E v‖ ≤ C/(1+‖v‖^2)^(r+3) := by
    let H := 1+‖v‖^2
    have hH : 0 < H := by unfold H; positivity
    have hH₁ : 1 ≤ H := le_add_of_nonneg_right (sq_nonneg _)
    have hR := div_pos hδ hH
    have hR' := div_le_self hδ.le hH₁
    by_cases hv : v ∈ x.inversionDomain false
    · rw [wallError,wallErrorWith,Set.indicator_of_mem hv]
      refine (x.wall_division (joint:=true) G hR (hR'.trans hδ')
        (fun i j hij _ hh => hs i j hij (hh.trans hR')) (E v) (A:=ε/H^((r+3)+wallDegree r))
        (by positivity) (fun σ p hp => (hDisk v hv σ p hp).1)
        (fun σ p hp => (hDisk v hv σ p hp).2)).trans_eq ?_
      have he : 2/radius r (δ/H) = (2/radius r δ)*H := by
        unfold radius
        field_simp [hH.ne',hδ.ne']
      rw [he]
      unfold C
      change ε / H^((r+3)+wallDegree r) * ((2/radius r δ)*H)^wallDegree r =
        ε * (2/radius r δ)^wallDegree r / H^(r+3)
      rw [mul_pow,pow_add]
      field_simp [hH.ne',hrad.ne']
    rw [wallError,wallErrorWith,Set.indicator_of_notMem hv,norm_zero]
    exact div_nonneg hC (pow_nonneg hH.le _)
  rw [← (integral_wallError x G E K hOrbit hOutside hK).2]
  refine (norm_integral_le_of_norm_le (integrable_weight (r:=r) C (N:=r+3) (by omega))
    (ae_of_all _ hb)).trans_eq ?_
  simp_rw [div_eq_mul_inv]
  rw [integral_const_mul]
  unfold C wallCost
  simp_rw [div_eq_mul_inv,one_mul]
  ring

end
end Foulkes.FixedScale.Transition.EmptyLocal
