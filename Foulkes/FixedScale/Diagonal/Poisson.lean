import Foulkes.FixedScale.Diagonal.PoissonDet

namespace Foulkes.FixedScale.Diagonal
open Finset Real Filter Topology MeasureTheory LargeBox
noncomputable section

variable {r : ℕ}

def poissonWeyl (B : Finset (Fin (r+3))) (L : Fin (r+3) → ℕ) (U : Phases r) : ℂ :=
  poissonTensor (fun i : B => L i) (fun i : B => U i)

def poissonBlank (B : Finset (Fin (r+3))) (U : Phases r) : Phases r :=
  fun i => if i ∈ B then 0 else U i

theorem poissonWeyl_integral_real (B : Finset (Fin (r+3))) (L : Fin (r+3) → ℕ)
    (hL : ∀ i ∈ B, ∀ j ∈ B, i < j → L j < L i)
    (K : Phases r → ℂ) (hKpos : ∀ U, 0 < (K U).re ∧ (K U).im = 0)
    (hKrestrict : ∀ U, K (poissonBlank B U) = K U)
    (hIntegrable : Integrable (fun U => K U * poissonWeyl B L U)) :
    ∃ c : ℝ, 0 < c ∧ (∫ U, K U * poissonWeyl B L U) = (c:ℂ) := by
  let X := {i : Fin (r+3) // i ∈ B} → ℝ
  let Y := {i : Fin (r+3) // i ∉ B} → ℝ
  let e : Phases r ≃ᵐ X × Y := MeasurableEquiv.piEquivPiSubtypeProd
    (fun _ : Fin (r+3) => ℝ) (fun i => i ∈ B)
  have hpres : MeasurePreserving e volume volume := by
    have hI : (Subtype.fintype (fun i => i ∈ B) : Fintype ↥B) = Finset.Subtype.fintype B :=
      Subsingleton.elim _ _
    have hh := volume_preserving_piEquivPiSubtypeProd (fun _ : Fin (r+3) => ℝ) (fun i => i ∈ B)
    rw [hI] at hh
    exact hh
  let w (u : X) := poissonTensor (fun i : B => L i) u
  let k (u : Y) := K (e.symm (0,u))
  let F (u : X × Y) := w u.1 * k u.2
  let c := ∏ i : B, poissonRowMass (L i)
  have hc : 0 < c := prod_pos fun _ _ => poissonRowMass_pos _
  have hL' : StrictAnti (fun i : B => L i) := fun i j h => hL i i.2 j j.2 h
  have hw : (∫ u : X, w u) = (c:ℂ) := by
    simpa only [c,w,Complex.ofReal_prod] using integral_poissonTensor _ hL'
  have he (U : Phases r) : e.symm (0,(e U).2) = poissonBlank B U := by
    funext i
    change (if h : i ∈ B then (0 : X) ⟨i,h⟩ else U i) = _
    by_cases hi : i ∈ B
    · simp [poissonBlank,hi]
      rfl
    · simp [poissonBlank,hi]
  have hcomp (U : Phases r) : K U * poissonWeyl B L U = F (e U) := by
    unfold F k
    rw [he,hKrestrict U]
    exact mul_comm _ _
  have hprod : Integrable F :=
    (hpres.integrable_comp_emb e.measurableEmbedding).mp
      (hIntegrable.congr (Eventually.of_forall hcomp))
  have hInt (v : Y) : (∫ u : X, F (u,v)) = (c:ℂ)*k v := by
    simp only [F,integral_mul_const,hw]
  have hk := hprod.integral_prod_right
  simp_rw [hInt] at hk
  have hc' : (c:ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have hk' : Integrable k := by
    simpa only [← mul_assoc,inv_mul_cancel₀ hc',one_mul] using hk.const_mul ((c:ℂ)⁻¹)
  have hkpos (v : Y) : 0 < (k v).re := (hKpos _).1
  have hkim (v : Y) : (k v).im = 0 := (hKpos _).2
  have hsupp : Function.support (fun v : Y => (k v).re) = Set.univ :=
    Set.eq_univ_of_forall fun v => (hkpos v).ne'
  have hki : 0 < ∫ v : Y, (k v).re := by
    refine (integral_pos_iff_support_of_nonneg (fun v => (hkpos v).le) hk'.re).mpr ?_
    rw [hsupp]
    exact Measure.measure_univ_pos.mpr (NeZero.ne (volume : Measure Y))
  have hreal : (∫ v : Y, k v) = Complex.ofReal (∫ v : Y, (k v).re) := by
    apply Complex.ext
    · rw [Complex.ofReal_re]
      exact (integral_re hk').symm
    · rw [Complex.ofReal_im]
      have hh := integral_im hk'
      change (∫ v : Y, (k v).im) = (∫ v : Y, k v).im at hh
      rw [← hh]
      simp only [hkim,integral_zero]
  refine ⟨c*(∫ v : Y, (k v).re),mul_pos hc hki,?_⟩
  simp_rw [hcomp]
  rw [hpres.integral_comp',show (∫ u : X × Y, F u) =
    (∫ u : X, w u)*(∫ v : Y, k v) by exact integral_prod_mul w k,hw,hreal,Complex.ofReal_mul]

theorem poissonWeyl_integral_pos (B : Finset (Fin (r+3))) (L : Fin (r+3) → ℕ)
    (hL : ∀ i ∈ B, ∀ j ∈ B, i < j → L j < L i)
    (K : Phases r → ℂ) (hKpos : ∀ U, 0 < (K U).re ∧ (K U).im = 0)
    (hKrestrict : ∀ U, K (poissonBlank B U) = K U)
    (hIntegrable : Integrable (fun U => K U * poissonWeyl B L U)) :
    0 < (∫ U, K U * poissonWeyl B L U).re ∧
      (∫ U, K U * poissonWeyl B L U).im = 0 := by
  obtain ⟨c,hc,he⟩ := poissonWeyl_integral_real B L hL K hKpos hKrestrict hIntegrable
  simpa only [he,Complex.ofReal_re,Complex.ofReal_im] using And.intro hc (rfl : (0:ℝ)=0)

end
end Foulkes.FixedScale.Diagonal
