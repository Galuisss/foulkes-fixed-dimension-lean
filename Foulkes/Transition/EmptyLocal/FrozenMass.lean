import Foulkes.FixedScale.Spatial.EndTensor

namespace Foulkes.FixedScale.Transition.EmptyLocal

open Finset Real MeasureTheory Spatial Diagonal
open LargeBox (Phases)
open scoped Classical
noncomputable section

variable {r : ℕ}

abbrev RetainedPhases (B : Finset (Fin (r+2))) :=
  {i : Fin (r+3) // i ∉ offset B} → ℝ

private def splitFrozen (B : Finset (Fin (r+2))) :
    Phases r ≃ᵐ ((↥(offset B) → ℝ) × RetainedPhases B) :=
  MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin (r+3) => ℝ) (fun i => i ∈ offset B)

private theorem splitFrozen_preserving (B : Finset (Fin (r+2))) :
    MeasurePreserving (splitFrozen B) volume volume := by
  have hI : (Subtype.fintype (fun i => i ∈ offset B) : Fintype ↥(offset B)) =
      Finset.Subtype.fintype (offset B) := Subsingleton.elim _ _
  have hh := volume_preserving_piEquivPiSubtypeProd (fun _ : Fin (r+3) => ℝ) (fun i => i ∈ offset B)
  rw [hI] at hh
  exact hh

/-- The Gaussian in the retained coordinates, including the auxiliary spatial padding. -/
def retainedGaussian (B : Finset (Fin (r+2))) (q : Phases r → ℝ)
    (v : RetainedPhases B) : ℂ :=
  limitKernel false B q ((splitFrozen B).symm (0,v))

def frozenMass (B : Finset (Fin (r+2))) (L : Fin (r+2) → ℕ) : ℝ :=
  ∏ i ∈ B, poissonRowMass (L i)

theorem frozenMass_pos (B : Finset (Fin (r+2))) (L : Fin (r+2) → ℕ) :
    0 < frozenMass B L := prod_pos fun i _ => poissonRowMass_pos (L i)

/-- The normalized full frozen Weyl integral is a product of one-row Poisson masses.
The retained Gaussian integrates independently. -/
theorem integral_model_eq_frozenMass (B : Finset (Fin (r+2))) (L : Fin (r+2) → ℕ)
    (hL : StrictAntiOn L (↑B)) (q : Phases r → ℝ) :
    (∫ v, model false B L q v) =
      (frozenMass B L:ℂ) * ∫ u, retainedGaussian B q u := by
  let e := splitFrozen B
  let w := poissonTensor (fun i : offset B => labels L i)
  let k := retainedGaussian B q
  have he (v : Phases r) : e.symm (0,(e v).2) = poissonBlank (offset B) v := by
    funext i
    change (if h : i ∈ offset B then (0 : ↥(offset B) → ℝ) ⟨i,h⟩ else v i) = _
    by_cases hi : i ∈ offset B
    · simp [poissonBlank,hi]
    · simp [poissonBlank,hi]
  have hk (v : Phases r) : limitKernel false B q (poissonBlank (offset B) v) =
      limitKernel false B q v := by
    have ht : cut B (poissonBlank (offset B) v) = cut B v := by
      funext i
      cases i using Fin.cases with
      | zero => simp [cut,poissonBlank]
      | succ i => by_cases hi : i ∈ B <;> simp [cut,poissonBlank,blank,Spatial.Saddle.angle,hi]
    simp [limitKernel,ht,Spatial.Sample.padding,poissonBlank]
  have hf (v : Phases r) : model false B L q v = w (e v).1 * k (e v).2 := by
    change limitKernel false B q v * poissonWeyl (offset B) (labels L) v =
      poissonWeyl (offset B) (labels L) v * limitKernel false B q (e.symm (0,(e v).2))
    rw [he,hk,mul_comm]
  have hw : (∫ u, w u) = (frozenMass B L:ℂ) := by
    have hstrict : StrictAnti (fun i : offset B => labels L i) :=
      fun i j hij => offset_strict hL i i.2 j j.2 hij
    unfold w frozenMass
    rw [integral_poissonTensor _ hstrict,Complex.ofReal_prod,
      prod_coe_sort (offset B) (fun i => (poissonRowMass (labels L i):ℂ)),offset,prod_map]
    simp only [emb_succ,label_succ]
  simp_rw [hf]
  let F (u : (↥(offset B) → ℝ) × RetainedPhases B) : ℂ := w u.1*k u.2
  calc
    _ = ∫ u, F u := (splitFrozen_preserving B).integral_comp' F
    _ = (∫ u, w u)*(∫ u, k u) := integral_prod_mul w k
    _ = _ := by rw [hw]

/-- A finite bound on the frozen row labels gives a uniform positive mass. -/
theorem frozenMass_uniform_lower (K : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (B : Finset (Fin (r+2))) (L : Fin (r+2) → ℕ),
      (∀ i ∈ B, L i ≤ K) → ε ≤ frozenMass B L := by
  let S := (range (K+1)).image poissonRowMass
  let m := min 1 (S.min' (by simp [S]))
  have hm : 0 < m := by
    apply lt_min zero_lt_one
    obtain ⟨n,_,he⟩ := mem_image.mp (S.min'_mem (by simp [S]))
    rw [← he]
    exact poissonRowMass_pos _
  have hm₁ : m ≤ 1 := min_le_left _ _
  refine ⟨m^(r+2),pow_pos hm _,fun B L hL => ?_⟩
  have hcard : B.card ≤ r+2 := by simpa using card_le_univ B
  calc
    _ ≤ m^B.card := pow_le_pow_of_le_one hm.le hm₁ hcard
    _ = ∏ _ ∈ B, m := (prod_const _).symm
    _ ≤ _ := prod_le_prod₀ (fun _ _ => hm.le) fun i hi =>
      (min_le_right _ _).trans (S.min'_le _ (mem_image.mpr ⟨L i,mem_range.mpr (Nat.lt_succ_of_le (hL i hi)),rfl⟩))

end
end Foulkes.FixedScale.Transition.EmptyLocal
