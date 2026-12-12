import Foulkes.Transition.ReferenceSecantLower
import Foulkes.Transition.JacobianInverseBound

namespace Foulkes.FixedScale.Transition

open Finset Real Matrix Spatial
open scoped BigOperators Classical Matrix
noncomputable section

/-- A uniform factor bounding the normalized reference displacement by
its normalized real spatial load residual. -/
def referenceSecantInverseCost (r : ℕ) : ℝ :=
  (r+2:ℝ)*((r+2).factorial *
    (max 1 (4*(momentCost (r+2))^2*Spatial.Saddle.lowerConstant r 0))^(r+2)/
      referenceSecantLower r^(r+2))

theorem referenceSecantInverseCost_pos (r : ℕ) : 0 < referenceSecantInverseCost r := by
  have h := referenceSecantLower_pos r
  have hm := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1)
    (le_max_left 1 (4*(momentCost (r+2))^2*Spatial.Saddle.lowerConstant r 0))
  unfold referenceSecantInverseCost
  positivity

private theorem dotProduct_of_gram {ι α : Type*} [Fintype ι] (S : Finset α)
    (c : α → ℝ) (a : α → ι → ℝ) (v : ι → ℝ) :
    v ⬝ᵥ (Matrix.of (fun i j => ∑ β ∈ S, c β*a β i*a β j) *ᵥ v) =
      ∑ β ∈ S, c β*(∑ i, a β i*v i)^2 := by
  simp only [Matrix.mulVec,dotProduct,Matrix.of_apply,sum_mul,mul_sum]
  conv_lhs => enter [2,i]; rw [sum_comm (s:=(univ : Finset ι)) (t:=S)]
  rw [sum_comm (s:=(univ : Finset ι)) (t:=S)]
  apply sum_congr rfl
  intro β _
  simp only [pow_two,mul_sum,sum_mul]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

set_option maxHeartbeats 500000 in
/-- For the actual non-singleton reference pressure, any point in the
normalized reference chart has a row-normalized residual bounded
below by its normalized displacement with a dimension-only constant. -/
theorem norm_le_referenceLoadResidual {r d : ℕ} {W : Fin (r+2) → ℝ}
    (z : Spatial.Saddle d W 0) (hW : 2^(r+3) < W 0)
    (v : Fin (r+2) → ℝ) (hv : ‖v‖ ≤ 1/2) :
    let w := fun i => z.v i+slack z.v i*v i
    ‖v‖ ≤ referenceSecantInverseCost r*
      ‖fun i => (load (parts (r+2) d 2) 0 w i-W i)/W i‖ := by
  let w (i : Fin (r+2)) := z.v i+slack z.v i*v i
  let S := parts (r+2) d 2
  have hVi (i : Fin (r+2)) : |v i| ≤ 1/2 := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm v i).trans hv
  have hchart (i : Fin (r+2)) : lowerReferenceLog z.v i ≤ w i ∧ w i ≤ inflate z.v i := by
    have hi := hVi i
    have h₀ := mul_le_mul_of_nonneg_left (le_of_abs_le hi) (slack_pos z.neg i).le
    have h₁ := mul_le_mul_of_nonneg_left (neg_le_of_abs_le hi) (slack_pos z.neg i).le
    exact ⟨by unfold lowerReferenceLog w; linarith only [h₁],by unfold inflate w; linarith only [h₀]⟩
  have hw (i : Fin (r+2)) : w i < 0 := (hchart i).2.trans_lt (inflate_neg z.neg i)
  have hlog {a b : Fin (r+2) → ℝ} (h : ∀ i, a i ≤ b i) (α : Spatial.Atom (r+2) d) :
      logAt α 0 a ≤ logAt α 0 b := add_le_add le_rfl (sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (h i) (Nat.cast_nonneg _))
  have hChoose (α : Spatial.Atom (r+2) d) : ∃ c : ℝ, α ∈ S →
      binaryCurvature (logAt α 0 (lowerReferenceLog z.v)) ≤ c ∧
      c ≤ binaryCurvature (logAt α 0 (inflate z.v)) ∧
      binaryDensity (logAt α 0 w)-binaryDensity (logAt α 0 z.v) = c*(logAt α 0 w-logAt α 0 z.v) := by
    by_cases hα : α ∈ S
    · have hN := nonsingleton _ _ α hα
      obtain ⟨q,hq₀,hq₁,hq⟩ := exists_binaryCurvature_secant
        (logAt_neg le_rfl z.neg hN) (logAt_neg le_rfl hw hN)
      have hlo := hlog (fun j => (hchart j).1) α
      have hlo' := hlog (a:=lowerReferenceLog z.v) (b:=z.v) (fun j => sub_le_self _ (div_nonneg (slack_pos z.neg j).le (by norm_num))) α
      have hhi := hlog (fun j => (hchart j).2) α
      have hhi' := hlog (a:=z.v) (b:=inflate z.v) (fun j => le_add_of_nonneg_right (div_nonneg (slack_pos z.neg j).le (by norm_num))) α
      have hp := logAt_neg le_rfl (inflate_neg z.neg) hN
      exact ⟨binaryCurvature q,fun _ => ⟨binaryCurvature_mono ((le_min hlo' hlo).trans hq₀)
        (hq₁.trans_lt (max_lt (logAt_neg le_rfl z.neg hN) (logAt_neg le_rfl hw hN))),
        binaryCurvature_mono (hq₁.trans (max_le hhi' hhi)) hp,hq⟩⟩
    · exact ⟨0,fun h => (hα h).elim⟩
  choose c hc using hChoose
  let m (i : Fin (r+2)) := √(z.mass i)
  have hm (i : Fin (r+2)) : 0 < m i := sqrt_pos.mpr (z.mass_pos i)
  have hm₂ (i : Fin (r+2)) : m i^2 = z.mass i := sq_sqrt (z.mass_pos i).le
  let f (α : Spatial.Atom (r+2) d) (i : Fin (r+2)) := coordinate z.v α i/m i
  let A : Matrix (Fin (r+2)) (Fin (r+2)) ℝ := Matrix.of fun i j => ∑ α ∈ S, c α*f α i*f α j
  let J := diagonal (fun i => (m i)⁻¹)*A*diagonal m
  have hJ (i j : Fin (r+2)) : J i j = (∑ α ∈ S, c α*coordinate z.v α i*coordinate z.v α j)/z.mass i := by
    simp only [J,Matrix.mul_diagonal,Matrix.diagonal_mul,A,Matrix.of_apply,f]
    simp only [div_eq_mul_inv,mul_sum,sum_mul]
    apply sum_congr rfl
    intro α _
    rw [← hm₂ i]
    field_simp [(hm i).ne',(hm j).ne']
  have hA : A.IsHermitian := by
    apply Matrix.ext
    intro i j
    simp only [Matrix.conjTranspose_apply,star_trivial,A,Matrix.of_apply]
    exact sum_congr rfl fun _ _ => by ring
  have hQ (u : Fin (r+2) → ℝ) : referenceSecantLower r*(∑ i, (u i)^2) ≤ u ⬝ᵥ (A *ᵥ u) := by
    rw [show u ⬝ᵥ (A *ᵥ u) = ∑ α ∈ S, c α*(∑ i, f α i*u i)^2 from dotProduct_of_gram S c f u]
    have hh := referenceSecant_quadratic_lower z hW c (fun α ha => (hc α ha).1) (fun i => u i/m i)
    have ha (i : Fin (r+2)) : z.mass i*(u i/m i)^2 = (u i)^2 := by
      rw [div_pow,hm₂]
      field_simp [(z.mass_pos i).ne']
    simp_rw [ha] at hh
    refine hh.trans_eq ?_
    apply sum_congr rfl
    intro α _
    apply congrArg (fun q : ℝ => c α*q^2)
    apply sum_congr rfl
    intro i _
    unfold f
    ring
  let M : ℝ := max 1 (4*(momentCost (r+2))^2*Spatial.Saddle.lowerConstant r 0)
  have hM : 1 ≤ M := le_max_left _ _
  have hCross (i j : Fin (r+2)) : |J i j| ≤ M := by
    rw [hJ,abs_of_nonneg]
    · rw [div_le_iff₀ (z.mass_pos i)]
      refine (coordinate_crossCovariance (nonsingleton _ _) le_rfl z.neg i j (fun α ha => (hc α ha).2.1)).trans ?_
      have hb := mul_le_mul_of_nonneg_left (z.amount_le hW (M:=0) (by norm_num) i) (show 0 ≤ 4*(momentCost (r+2))^2 by positivity)
      have hMx : 4*(momentCost (r+2))^2*Spatial.Saddle.lowerConstant r 0 ≤ M := le_max_right _ _
      rw [← mul_assoc]
      exact (hb.trans_eq (by ring)).trans (mul_le_mul_of_nonneg_right hMx (z.mass_pos i).le)
    · exact div_nonneg (sum_nonneg fun α ha => mul_nonneg
        (mul_nonneg ((by unfold binaryCurvature; positivity : 0 ≤ binaryCurvature (logAt α 0 (lowerReferenceLog z.v))).trans
          (hc α ha).1) (coordinate_pos z.neg α i)) (coordinate_pos z.neg α j)) (z.mass_pos i).le
  have he (α : Spatial.Atom (r+2) d) : logAt α 0 w-logAt α 0 z.v = ∑ j, coordinate z.v α j*v j := by
    simp only [logAt,w,coordinate,zero_add,mul_add,sum_add_distrib,mul_assoc]
    ring
  have hload : J *ᵥ v = fun i => (load S 0 w i-W i)/W i := by
    funext i
    calc
      _ = ∑ α ∈ S, c α*coordinate z.v α i*(∑ j, coordinate z.v α j*v j)/z.mass i := by
        simp only [Matrix.mulVec,dotProduct,hJ,div_eq_mul_inv,sum_mul,mul_sum]
        rw [sum_comm (s:=univ) (t:=S)]
        apply sum_congr rfl
        intro α _
        apply sum_congr rfl
        intro j _
        ring
      _ = ∑ α ∈ S, (part α i:ℝ)*(binaryDensity (logAt α 0 w)-binaryDensity (logAt α 0 z.v))/W i := by
        apply sum_congr rfl
        intro α ha
        rw [(hc α ha).2.2,he α]
        have hslack : slack z.v i*width z.v i = 1 := mul_inv_cancel₀ (slack_pos z.neg i).ne'
        rw [coordinate,Spatial.Saddle.mass,div_div_eq_mul_div]
        calc
          _ = ((part α i:ℝ)*(c α*(∑ j, coordinate z.v α j*v j))*(slack z.v i*width z.v i))/W i := by ring
          _ = _ := by rw [hslack,mul_one]
      _ = _ := by
        rw [← sum_div]
        congr 1
        simp only [mul_sub,sum_sub_distrib]
        change load S 0 w i-load S 0 z.v i = _
        rw [z.eqs i]
  obtain ⟨hdet,hI⟩ := rowNormalizedJacobian_inverse_entry_le A m hm hA (referenceSecantLower_pos r) hM hQ
    (by simpa only [J] using hCross)
  change 0 < J.det at hdet
  change ∀ i j, |J⁻¹ i j| ≤ _ at hI
  have hcost : 0 ≤ (Fintype.card (Fin (r+2))).factorial*M^(Fintype.card (Fin (r+2)))/
      referenceSecantLower r^(Fintype.card (Fin (r+2))) :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (zero_le_one.trans hM) _))
      (pow_nonneg (referenceSecantLower_pos r).le _)
  have hb := norm_le_mul_norm_mulVec J hcost hdet hI v
  rw [hload] at hb
  simpa only [Fintype.card_fin,Nat.cast_add,Nat.cast_ofNat,referenceSecantInverseCost,M] using hb

end
end Foulkes.FixedScale.Transition
