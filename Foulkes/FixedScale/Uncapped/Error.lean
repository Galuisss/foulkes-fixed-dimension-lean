import Foulkes.FixedScale.Uncapped.Cutoff

open scoped BigOperators Classical
open Finset MvPolynomial Foulkes.Finite

namespace Foulkes.FixedScale.Uncapped

open Parts

noncomputable section

/-- The two errors are the omitted sizes after removing the count
cap and the omitted counts with the original size cap in force. -/
theorem uncapped_sub_target_eq {r : ℕ} (x : Configuration r) (j : ℕ) (hj : x.a ≤ j)
    (hj' : j < x.second) (hA : 0 < x.a) :
    let B := x.tailSize
    let N := B+x.tail
    let e := shiftedReadExponent (j+1) (fun i ↦ x.rows i.succ)
    uncappedTerm x j-targetLayers x j =
      ((shiftedWeyl (r+1)*(sizeLoss (r+1) hA B N+countLoss (r+1) hA (j+1) N)).coeff e : ℤ) := by
  intro B N e
  let t := r+1
  let μ : Fin (t+1) → ℕ := fun i ↦ x.rows i.succ
  have hs : B = x.second+x.tail := by
    unfold B
    rw [Configuration.tailSize,Fin.sum_univ_succ,Configuration.tail]
  have hB : 0 < B := by omega
  have hab : x.a ≤ B := by omega
  have hN : j+1 ≤ N := by unfold N; omega
  have hdeg : ((∑ i, μ i)-(j+1))+(∑ i : Fin t, μ i.succ) ≤ N := by
    change B-(j+1)+x.tail ≤ N
    unfold N
    omega
  rw [uncappedTerm_eq_shiftedGeom x j hj hj',targetLayers_eq_shiftedPrefix x j hj' hA,← Int.cast_sub]
  apply congrArg (fun z : ℤ ↦ (z : ℝ))
  change (shiftedWeyl t*shiftedGeom t hB N).coeff e-(shiftedWeyl t*shiftedPrefix t hA (j+1)).coeff e = _
  have hg := shiftedPrefix_eq_shiftedGeom_coeff hA μ hdeg
  change (shiftedWeyl t*shiftedPrefix t hA N).coeff e = _ at hg
  rw [← shiftedGeom_sub_eq_sizeLoss t hA hB hab N,← shiftedPrefix_sub_eq_countLoss t hA hN,mul_add,mul_sub,mul_sub]
  change _ = ((shiftedWeyl t*shiftedGeom t hB N).coeff e-(shiftedWeyl t*shiftedGeom t hA N).coeff e)+
    ((shiftedWeyl t*shiftedPrefix t hA N).coeff e-(shiftedWeyl t*shiftedPrefix t hA (j+1)).coeff e)
  rw [hg]
  ring

private theorem evaluation_nonneg {σ : Type*} [Fintype σ] {p : MvPolynomial σ ℤ}
    (h : AbsDominated p p) {v : σ → ℝ} (hv : ∀ i, 0 ≤ v i) :
    0 ≤ p.eval₂ (Int.castRingHom ℝ) v :=
  (mul_nonneg (abs_nonneg _) (Finset.prod_nonneg (fun i _ ↦ pow_nonneg (hv i) _))).trans
    (h.coeff_mul_weight_le_eval hv 0)

def countNormalizer (t a : ℕ) (v : Fin (t+1) → ℝ) (z : ℝ) : ℝ :=
  ∏ m : NonconstantIndex t a, (1-z*shiftedValue v m.val.val)⁻¹

def oversizedSum (t a B : ℕ) (v : Fin (t+1) → ℝ) : ℝ :=
  ∑ m : OversizedParts t a B, shiftedValue v m.val.val.val

/-- Absolute cutoff error at the actual coefficient. The two
positive evaluations retain the count and size savings separately. -/
theorem uncapped_sub_target_weighted_abs_le {r : ℕ} (x : Configuration r) (j : ℕ) (hj : x.a ≤ j)
    (hj' : j < x.second) {v : Fin (r+2) → ℝ} (hv : ∀ i, 0 ≤ v i) (hv₁ : ∀ i, v i ≤ 1)
    {z : ℝ} (hz : 1 ≤ z)
    (hcap : ∀ m : NonconstantIndex (r+1) x.a, z*shiftedValue v m.val.val < 1)
    (hfull : ∀ m : NonconstantIndex (r+1) x.tailSize, shiftedValue v m.val.val < 1) :
    let t := r+1
    let B := x.tailSize
    let N := B+x.tail
    let e := shiftedReadExponent (j+1) (fun i ↦ x.rows i.succ)
    |uncappedTerm x j-targetLayers x j| * (∏ i, v i^e i) ≤
      (2 : ℝ)^(2*t+1)*t.factorial *
        (countNormalizer t B v 1*oversizedSum t x.a B v +
          ((N-(j+1) : ℕ) : ℝ)/z^(j+2)*countNormalizer t x.a v z) := by
  intro t B N e
  have hA : 0 < x.a := by have := x.a_ge_two; omega
  have hs : B = x.second+x.tail := by
    unfold B
    rw [Configuration.tailSize,Fin.sum_univ_succ,Configuration.tail]
  have hB : 0 < B := by omega
  have hab : x.a ≤ B := by omega
  let S := sizeLoss t hA B N
  let C := countLoss t hA (j+1) N
  let ev := MvPolynomial.eval₂Hom (Int.castRingHom ℝ) v
  have hS := sizeLoss_nonneg t hA B N
  have hC := countLoss_nonneg t hA (j+1) N
  have hW := shiftedWeyl_majorized t
  have herr := (hW.mul (hS.add hC)).coeff_mul_weight_le_eval hv e
  rw [uncapped_sub_target_eq x j hj hj' hA]
  refine herr.trans ?_
  change ev (weylMajorant t*(S+C)) ≤ _
  rw [map_mul,map_add]
  have hw := weylMajorant_eval_le t hv hv₁
  have hs' : ev S ≤ countNormalizer t B v 1*oversizedSum t x.a B v := by
    change (sizeLoss t hA B N).eval₂ (Int.castRingHom ℝ) v ≤ _
    simpa only [countNormalizer,oversizedSum,one_mul] using sizeLoss_eval_le t hA hB hab N hv hfull
  have hc' : ev C ≤ ((N-(j+1) : ℕ) : ℝ)/z^(j+2)*countNormalizer t x.a v z :=
    countLoss_eval_le t hA (n := j+1) (N := N) hv hz hcap
  exact mul_le_mul hw (add_le_add hs' hc')
    (add_nonneg (evaluation_nonneg hS hv) (evaluation_nonneg hC hv)) (by positivity)

end
end Foulkes.FixedScale.Uncapped
