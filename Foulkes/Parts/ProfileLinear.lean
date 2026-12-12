import Foulkes.Parts.ProfileWords
import Foulkes.Parts.WordAdjoint

namespace Foulkes.FixedScale.Parts

open scoped BigOperators Classical
open Finset MvPolynomial OAI.Problem346.FiniteCharacter

noncomputable section

variable {J : Type} [Fintype J] {t : ℕ} {a b : J → ℕ}

/-- The linear tagged-monomial map from profiled tensor words. -/
def profileLinear : WordEuclidean (ProfileSlots a b) t →ₗ[ℂ] ProfilePolynomial t b where
  toFun v := ∑ w, v w • profileMonomial w
  map_add' v w := by
    change (∑ u, (v u + w u) • profileMonomial u) = _
    simp only [add_smul, sum_add_distrib]
  map_smul' c v := by
    change (∑ u, (c * v u) • profileMonomial u) = c • ∑ u, v u • profileMonomial u
    simp only [mul_smul, smul_sum]

theorem profileLinear_apply (v : WordEuclidean (ProfileSlots a b) t) :
    profileLinear v = ∑ u, v u • profileMonomial u := rfl

theorem profileLinear_equivariant (A : Matrix (Fin t) (Fin t) ℂ)
    (v : WordEuclidean (ProfileSlots a b) t) :
    profileLinear (wordEuclideanAction A v) = profileCoordinateAction b A (profileLinear v) := by
  rw [profileLinear_apply, profileLinear_apply, map_sum]
  simp_rw [wordEuclideanAction_apply, sum_smul, map_smul, profileCoordinateAction_monomial, smul_sum,
    C_mul', mul_smul]
  rw [sum_comm]

theorem profileLinear_invariant (g : profilePositionGroup a b)
    (v : WordEuclidean (ProfileSlots a b) t) :
    profileLinear (wordEuclideanPerm g.val v) = profileLinear v := by
  rw [profileLinear_apply, profileLinear_apply]
  simp_rw [wordEuclideanPerm_apply]
  let σ : Equiv.Perm (PositionColourings (ProfileSlots a b) (Fin t)) := MulAction.toPerm g.val
  rw [← Equiv.sum_comp σ (fun u => v (g.val⁻¹ • u) • profileMonomial u)]
  apply sum_congr rfl
  intro u _
  change v (g.val⁻¹ • (g.val • u)) • profileMonomial (g.val • u) = _
  rw [inv_smul_smul, profileMonomial_invariant g u]

end
end Foulkes.FixedScale.Parts
