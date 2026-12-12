import Foulkes.FixedScale.Walls.Weyl

namespace Foulkes.FixedScale.LargeBox.Saddle
open Finset Real Walls
noncomputable section
variable {r n d : ℕ} {x : Configuration r} (z : Saddle x n d) {A δ ε : ℝ}
    {p : Fin (r+3) → ℂ} {φ χ : Phases r}

def reference := ∏ e ∈ pairs (r+3), z.pairScale e.1 e.2

theorem reference_pos (h : z.Regular A) : 0 < z.reference :=
  prod_pos fun _ he => z.pairScale_pos h (mem_pairs.mp he)

def weylPoly (φ : Phases r) (p : Fin (r+3) → ℂ) := vandermondeFactor (leg φ p)

theorem weylPoly_base (φ : Phases r) : weylPoly φ z.basePoint = z.weyl φ := by
  simp only [weylPoly,weyl,Complex.ofReal_exp]
  rfl

theorem weylPoly_holo (φ : Phases r) :
    DifferentiableAt ℂ (weylPoly φ) p := by
  unfold weylPoly vandermondeFactor leg; fun_prop

theorem prod_unitPair (φ : Phases r) (p : Fin (r+3) → ℂ) :
    (∏ e ∈ pairs (r+3), z.unitPair φ p e) = weylPoly φ p / z.reference := by
  simp only [unitPair,prod_div_distrib,weylPoly,vandermondeFactor,reference,Complex.ofReal_prod]
  rw [prod_pairs (fun i j => leg φ p i-leg φ p j)]

def pairCost (r : ℕ) := ((pairs (r+3)).card:ℝ) * pairConstant^(pairs (r+3)).card

theorem pairCost_nonneg : 0 ≤ pairCost r := by unfold pairCost pairConstant; positivity

theorem product_error (h : z.Regular A) (hδ : Small r A δ)
    (hp : p ∈ disk z.v z.inverseLength δ) (hε : 0 ≤ ε)
    (hφ : z.inside φ) (hχ : z.inside χ)
    (hc : ∀ i, |φ i-χ i| ≤ ε*z.inverseLength i) :
    ‖weylPoly φ p - weylPoly χ p‖ ≤ pairCost r * ε * z.reference := by
  have H := prod_error (pairs (r+3)) (z.unitPair φ p) (z.unitPair χ p)
    (by unfold pairConstant; positivity) hε
    (z.unitPair_bound h hδ hp hφ) (z.unitPair_bound h hδ hp hχ) (z.unitPair_move h hδ hp hε hc)
  rw [prod_unitPair,prod_unitPair,← sub_div,norm_div,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (z.reference_pos h),div_le_iff₀ (z.reference_pos h)] at H
  exact H.trans_eq (by unfold pairCost; ring)

def difference (v χ : Phases r) (p : Fin (r+3) → ℂ) :=
  z.analyticKernel v p * (weylPoly (spatialPhase v) p - weylPoly χ p)

theorem difference_holo (h : z.Regular A) (hδ : Small r A δ)
    (v χ : Phases r) (hp : p ∈ disk z.v z.inverseLength δ) :
    DifferentiableAt ℂ (z.difference v χ) p :=
  (z.analyticKernel_holo h hδ hp v).mul ((weylPoly_holo _).sub (weylPoly_holo _))

def errorEnvelope (A : ℝ) (v : Phases r) :=
  exp (adjustmentConstant r A) * exp (-(damping r A/2 * ‖v‖^2)) * pairCost r

theorem errorEnvelope_nonneg (v : Phases r) : 0 ≤ errorEnvelope A v :=
  mul_nonneg (by positivity) pairCost_nonneg

theorem difference_bound (h : z.Regular A) (hδ : Admissible r A δ)
    (hp : p ∈ disk z.v z.inverseLength δ) (v : Phases r) (hv : z.scale v ∈ z.domain)
    (hε : 0 ≤ ε) (hχ : z.inside χ)
    (hc : ∀ i, |spatialPhase (z.scale v) i-χ i| ≤ ε*z.inverseLength i) :
    ‖z.difference (z.scale v) χ p‖ ≤ errorEnvelope A v * ε * z.reference := by
  rw [difference,norm_mul]
  exact (mul_le_mul (z.analyticKernel_bound h hδ hp v hv)
    (z.product_error h hδ.toSmall hp hε (z.central_inside hv.2 rfl) hχ hc) (norm_nonneg _)
    (by positivity)).trans_eq (by unfold errorEnvelope; ring)

end
end Foulkes.FixedScale.LargeBox.Saddle
