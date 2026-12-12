import Foulkes.FixedScale.Spatial.Clusters

namespace Foulkes.FixedScale.Spatial
open Finset Real Filter Topology Saddle Transition
open LargeBox (Phases jump)
open LargeBox.Saddle (chord chord_zero norm_chord chord_bound)
open scoped Classical
noncomputable section
variable {r : ℕ} {s : ℕ → Sample r} {B : Finset (Fin (r+2))} {L : Fin (r+2) → ℕ}
    {i j : Fin (r+2)} {M : ℝ} {joint : Bool}
open Equiv Walls
namespace Sample
variable (x : Sample r) (joint : Bool) (σ : Perm (Fin (r+2))) (v : Phases r)

def orbit (j : Fin (r+3)) :=
  x.z.sizes joint j * x.z.scale joint v ((extend σ).symm j)

@[simp] theorem orbit_count : x.orbit joint σ v 0 = v 0 := by
  have hh : (extend σ).symm 0 = 0 := by simp [extend]
  rw [orbit,hh,scale_eval,mul_div_cancel₀ _ (x.z.sizes_pos _ _).ne']

@[simp] theorem orbit_scale :
    x.z.scale joint (x.orbit joint σ v) = (x.z.scale joint v) ∘ (extend σ).symm := by
  funext i;rw [scale_eval,orbit,mul_div_cancel_left₀ _ (x.z.sizes_pos _ _).ne'];rfl

@[simp] theorem orbit_psi : x.psi joint (x.orbit joint σ v) = x.psi joint v := by
  simp only [psi,countPhase,scale_eval,orbit_count]

@[simp] theorem orbit_phi : x.phi joint (x.orbit joint σ v) = x.phi joint v ∘ σ.symm := by
  funext i;simp [phi,angle,extend]

@[simp] theorem orbit_phase :
    x.inversionPhase joint (x.orbit joint σ v) = x.inversionPhase joint v := by
  simp only [inversionPhase,orbit_psi,orbit_phi,Function.comp_apply,Equiv.sum_comp]

@[simp] theorem orbit_mem :
    x.orbit joint σ v ∈ x.inversionDomain joint ↔ v ∈ x.inversionDomain joint := by
  simp only [inversionDomain,Set.mem_ofPred_eq,orbit_psi,orbit_phi,LargeBox.cube,Set.mem_pi,
    Set.mem_univ,forall_true_left,Function.comp_apply]
  exact and_congr_right fun _ => (σ.symm.surjective.forall (p:=fun i => x.phi joint v i ∈ Set.Ioc (-π) π)).symm

@[simp] theorem orbit_cancel : x.orbit joint σ.symm (x.orbit joint σ v) = v := by
  have he : extend σ.symm = (extend σ).symm := by
    ext i;cases i using Fin.cases <;> simp [extend]
  funext i
  rw [orbit,he,Equiv.symm_symm,orbit_scale,Function.comp_apply,Equiv.symm_apply_apply,
    scale_eval,mul_div_cancel₀ _ (x.z.sizes_pos _ _).ne']

open MeasureTheory in
theorem orbit_preserving :
    MeasurePreserving (x.orbit joint σ) MeasureTheory.volume MeasureTheory.volume := by
  let e := extend σ
  let a := x.z.sizes joint
  let D := (Matrix.diagonal (fun i => a (e i)/a i)).toLin'
  have hd : D.det = 1 := by
    unfold D
    rw [LinearMap.det_toLin',Matrix.det_diagonal,prod_div_distrib,
      Equiv.prod_comp,div_self (prod_pos fun i _ => x.z.sizes_pos _ _).ne']
  have hm : MeasurePreserving D MeasureTheory.volume MeasureTheory.volume := by
    refine ⟨D.continuous_of_finiteDimensional.measurable,?_⟩
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar _ (ne_zero_of_eq_one hd),hd]
    simp
  have he := (volume_measurePreserving_piCongrLeft (fun _ : Fin (r+3) => ℝ) e).comp hm
  convert he using 1
  funext y i
  obtain ⟨i,rfl⟩ := e.surjective i
  rw [Function.comp_apply,MeasurableEquiv.piCongrLeft_apply_apply]
  change a (e i) * x.z.scale joint y (e.symm (e i)) = (D y) i
  rw [Equiv.symm_apply_apply,scale_eval]
  simp only [D,Matrix.toLin'_apply,Matrix.mulVec_diagonal,a]
  ring

theorem orbit_continuous : Continuous (x.orbit joint σ) := by
  unfold orbit
  exact continuous_pi fun i => continuous_const.mul
    ((continuous_apply _).comp (x.z.scale joint).continuous_of_finiteDimensional)

theorem orbit_injective : Function.Injective (x.orbit joint σ) :=
  Function.LeftInverse.injective (x.orbit_cancel joint σ)

theorem orbit_integral (f : Phases r → ℂ) :
    (∫ v,f (x.orbit joint σ v)) = ∫ v,f v := by
  exact (x.orbit_preserving joint σ).integral_comp
    ((x.orbit_continuous joint σ).measurableEmbedding (x.orbit_injective joint σ)) f

end Sample

def orbitBound (r : ℕ) (M : ℝ) := 1 + 2*√(8*lowerConstant r M)

theorem orbitBound_ge (r : ℕ) (M : ℝ) : 1 ≤ orbitBound r M :=
  le_add_of_nonneg_right (by positivity)

theorem Aligned.length_le (h : Aligned s i j) (hr : Regime s M) :
    ∀ᶠ t in atTop, (s t).z.lengths j ≤ orbitBound r M*(s t).z.lengths i := by
  filter_upwards [hr.regular,h.compare,h.symm.compare] with t ht hu hv
  let z := (s t).z
  have hw : width z.v j ≤ 2*width z.v i := by
    change (slack z.v j)⁻¹ ≤ 2*(slack z.v i)⁻¹
    have hi := slack_pos z.neg i
    have hj := slack_pos z.neg j
    field_simp
    exact hv.1.trans_eq (mul_comm _ _)
  have hb : z.mass j ≤ 8*lowerConstant r M*z.mass i := by
    have hq : amount z.v j ≤ 4*amount z.v i := by
      unfold amount
      rw [← mul_assoc 4]
      exact mul_le_mul_of_nonneg_right hu.2 z.volume_pos.le
    linarith only [z.mass_le j,hq,z.amount_le ht.1 ht.2 i]
  have hm := sqrt_le_sqrt hb
  rw [sqrt_mul (mul_nonneg (by norm_num) (lowerConstant_pos _ _).le)] at hm
  refine (mul_le_mul hw hm (sqrt_nonneg _) (mul_nonneg (by norm_num) (z.width_pos i).le)).trans ?_
  change _ ≤ (1+2*√(8*lowerConstant r M))*(width z.v i*√(z.mass i))
  rw [add_mul,one_mul]
  exact le_add_of_nonneg_of_le (mul_nonneg (z.width_pos i).le (sqrt_nonneg _)) (by ring_nf;exact le_rfl)

theorem orbit_le (hr : Regime s M) (σ : cluster s joint) :
    ∀ᶠ t in atTop, ∀ v, ‖(s t).orbit joint σ.val v‖ ≤ orbitBound r M*‖v‖ := by
  have he := eventually_all.mpr fun i => (σ.property.2 i).length_le hr
  have hc := orbitBound_ge r M
  have hc' := zero_lt_one.trans_le hc
  filter_upwards [he] with t ht v
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hc'.le (norm_nonneg _))]
  intro a
  cases a using Fin.cases with
  | zero =>
    rw [Sample.orbit_count]
    exact (norm_le_pi_norm _ _).trans (le_mul_of_one_le_left (norm_nonneg _) hc)
  | succ i =>
    obtain ⟨i,rfl⟩ := σ.val.surjective i
    have hi : (extend σ.val).symm (σ.val i).succ = i.succ := by simp [extend]
    rw [Sample.orbit,hi,scale_eval,norm_mul,norm_div]
    simp only [sizes,Fin.cons_succ,Real.norm_eq_abs,abs_of_pos ((s t).z.lengths_pos _)]
    have hp := (s t).z.lengths_pos i
    rw [← mul_div_assoc,div_le_iff₀ hp]
    exact (mul_le_mul (ht i) (show |v i.succ| ≤ ‖v‖ by simpa only [Real.norm_eq_abs] using norm_le_pi_norm v i.succ)
      (abs_nonneg _) (mul_nonneg hc'.le hp.le)).trans_eq (by ring)

theorem orbit_both (hr : Regime s M) :
    ∀ᶠ t in atTop, ∀ σ : cluster s joint, ∀ v,
      ‖(s t).orbit joint σ.val v‖ ≤ orbitBound r M*‖v‖ ∧
      ‖v‖ ≤ orbitBound r M*‖(s t).orbit joint σ.val v‖ := by
  filter_upwards [eventually_all.mpr (orbit_le (joint:=joint) hr)] with t ht σ v
  refine ⟨ht _ _,?_⟩
  have hh := ht σ⁻¹ ((s t).orbit joint σ.val v)
  change ‖(s t).orbit joint σ.val.symm _‖ ≤ _ at hh
  rwa [Sample.orbit_cancel] at hh

end
end Foulkes.FixedScale.Spatial
