import Foulkes.Transition.EmptyLocal.Prefactor
import Foulkes.Transition.EmptyOrder.Geometry

namespace Foulkes.FixedScale.Transition.EmptyLocal

open Finset Real Spatial Spatial.Sample
open scoped Classical
noncomputable section

variable {r : ℕ}

def actualPrefactorPower (r : ℕ) : ℕ :=
  2*((2*r+8)*(r+2)+((3*r+15)*(r+2)*(r+2)+(r+2))+prefactorDegree r)

/-- Multiplying the actual radius and Weyl bounds by the reference spatial
Jacobian gives the fixed-power prefactor required by the empty-count certificate. -/
theorem actualSpatialPrefactor_polynomial (q : Configuration r) (x : Sample r) (ν : Fin (r+2) → ℝ)
    (hd : x.d = q.a) (hab : q.a ≤ q.b)
    (hbase : 2*((q.b:ℝ)+2) ≤ (q.a:ℝ)^2)
    (hNear : ∀ i, |ν i-x.z.v i| ≤ slack x.z.v i/2)
    (hgap : ∀ i j, i < j → 1/(2*((q.b:ℝ)+2))^(3*r+15) ≤ exp (ν i)-exp (ν j))
    (hL : StrictAnti x.L) (hw : x.w 0 ≤ (x.d:ℝ)^2) (hvar : 1 ≤ x.z.variance) :
    exp (-(actualPrefactorPower r:ℝ)*log q.a) ≤ spatialPrefactorAt x ν := by
  let d := 2*((q.b:ℝ)+2)
  let K := 2*r+8
  let J := (3*r+15)*(r+2)*(r+2)+(r+2)
  have hd₀ : 0 < d := by unfold d; positivity
  have hdb : 2*((x.d:ℝ)+1) ≤ d := by
    rw [hd]
    have hr : (q.a:ℝ) ≤ q.b := by exact_mod_cast hab
    unfold d
    linarith only [hr]
  have hR (i : Fin (r+2)) : exp (-2*(K:ℝ)*log q.a) ≤ exp (ν i) := by
    have hh := EmptyOrder.near_radius_polynomial x ν hNear hdb i
    change 1/d^K ≤ _ at hh
    have he : exp (-2*(K:ℝ)*log q.a) = (((q.a:ℝ)^2)⁻¹)^K := by
      rw [show -2*(K:ℝ)*log q.a = -(K:ℝ)*log ((q.a:ℝ)^2) by rw [log_pow]; push_cast; ring,
        neg_mul,exp_neg,exp_nat_mul,exp_log (sq_pos_of_pos q.a_pos),inv_pow]
    rw [he]
    rw [one_div,← inv_pow] at hh
    exact (pow_le_pow_left₀ (inv_nonneg.mpr (sq_nonneg (q.a:ℝ))) (inv_anti₀ hd₀ hbase) K).trans hh
  have hRprod : exp (-2*(K:ℝ)*(r+2)*log q.a) ≤ exp (∑ i, ν i) := by
    rw [exp_sum]
    have h := prod_le_prod₀ (s:=univ) (fun _ _ => (exp_pos (-2*(K:ℝ)*log q.a)).le)
      (fun i _ => hR i)
    refine le_trans (le_of_eq ?_) h
    rw [prod_const,card_univ,Fintype.card_fin,← exp_nat_mul]
    congr 1
    push_cast
    ring
  have hP (i : Fin (r+2)) : 1/d ≤ 1-exp (ν i) :=
    EmptyOrder.near_pole_polynomial x ν hNear hdb i
  have hW : exp (-2*(J:ℝ)*log q.a) ≤ leadingAt ν :=
    EmptyOrder.real_weyl_a_polynomial q ν hbase hgap hP
  have hJac := spatialJacobian_polynomial x hL hw hvar
  have hLog : log (x.d:ℝ) = log (q.a:ℝ) := congrArg (fun n : ℕ => log (n:ℝ)) hd
  rw [hLog] at hJac
  have hW₀ := (exp_pos _).le.trans hW
  calc
    _ = exp (-2*(K:ℝ)*(r+2)*log q.a)*exp (-2*(J:ℝ)*log q.a)*
        exp (-2*(prefactorDegree r:ℝ)*log q.a) := by
      rw [← exp_add,← exp_add]
      congr 1
      unfold actualPrefactorPower K J
      push_cast
      ring
    _ ≤ exp (∑ i, ν i) * leadingAt ν *
        ((x.z.scale false).det / inversionNormalization (r:=r) false) :=
      mul_le_mul (mul_le_mul hRprod hW (exp_pos _).le (exp_pos _).le)
        hJac (exp_pos _).le (mul_nonneg (exp_pos _).le hW₀)
    _ = _ := by
      unfold spatialPrefactorAt
      ring

end
end Foulkes.FixedScale.Transition.EmptyLocal
