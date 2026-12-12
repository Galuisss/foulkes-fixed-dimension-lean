import Foulkes.Transition.EmptyReferencePerturbation
import Foulkes.Transition.EmptyReferenceExistence
import Foulkes.Transition.ActiveReal.Singletons

namespace Foulkes.FixedScale.Transition

open Finset Real Spatial
open scoped BigOperators
noncomputable section

/-- The common positive-color mean error on a width-normalized chart. -/
def emptyReferenceCountError {r : ℕ} (a : ℕ) (b : Fin (r+2) → ℝ) (ρ : ℝ) : ℝ :=
  let P := 1-exp (b (Fin.succ 0)/2)
  let S := exp ((b 0/4)*(a:ℝ))
  let F := (2:ℝ)^(r+2)
  (r+1:ℝ)*(width b (Fin.succ 0)-1)+
    ρ*(P^2)⁻¹*((r+2:ℝ)*(2*exp 1*F)*volume b)+2*S*F^2*volume b

/-- The full positive-color mean on the chart is uniformly below the
reference non-singleton mean plus its singleton and degree corrections. -/
theorem interpolatedCountMean_referenceChart_le {r : ℕ} (x : Configuration r)
    (z : ActiveReal.Reference x) {ρ t : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1/2)
    (ht : t ∈ Set.Icc 0 1) (v : Fin (r+2) → ℝ) (hv : ‖v‖ ≤ ρ)
    (hcapSmall : exp ((z.v 0/2)*(x.a:ℝ)) ≤ 1/2) :
    interpolatedCountMean x.a x.b (fun k => exp (referenceChart z.v v k)) t 0 ≤
      ActiveReal.referenceMean x z + emptyReferenceCountError x.a z.v ρ := by
  let b := z.v
  let w := referenceChart b v
  let P := 1-exp (b (Fin.succ 0)/2)
  let S := exp ((b 0/4)*(x.a:ℝ))
  let F := (2:ℝ)^(r+2)
  let c := b 0/2
  let w' (j : Fin (r+2)) := w j-c/2
  have hc : c < 0 := div_neg_of_neg_of_pos (z.neg 0) (by norm_num)
  have hn (j : Fin (r+2)) : |v j| ≤ 1/2 := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm v j).trans (hv.trans hρ')
  have hcap (j : Fin (r+2)) : w j ≤ c :=
    (referenceChart_width_comparable b v z.neg hn j).2.1.trans
      (div_le_div_of_nonneg_right (z.strict.antitone (Fin.zero_le j)) (by norm_num))
  have hV : volume w ≤ F*volume b := referenceChart_volume_le b v z.neg (hv.trans hρ')
  have hV' : volume w' ≤ F^2*volume b := by
    have he := (shifted_volume_le_of_cap w hc hcap).trans
      (mul_le_mul_of_nonneg_left hV (show 0 ≤ F by unfold F; positivity))
    exact he.trans_eq (by ring)
  have hShell := (positiveCountMean_degree_increment_le_of_cap x.a_le_b w hc hcap le_rfl hcapSmall).2
  change _ ≤ 2*exp (0+(b 0/2/2)*(x.a:ℝ))*volume w' at hShell
  rw [zero_add,show b 0/2/2=b 0/4 by ring] at hShell
  have he : positiveCountMean x.b (fun k => exp (w k)) 0-positiveCountMean x.a (fun k => exp (w k)) 0 ≤
      2*S*F^2*volume b := hShell.trans ((mul_le_mul_of_nonneg_left hV' (by positivity)).trans_eq (by ring))
  have hSh : interpolatedCountMean x.a x.b (fun k => exp (w k)) t 0-positiveCountMean x.a (fun k => exp (w k)) 0 ≤
      2*S*F^2*volume b := by
    unfold interpolatedCountMean
    have hp := mul_le_mul_of_nonneg_left he ht.1
    have hh := mul_le_of_le_one_left (show 0 ≤ 2*S*F^2*volume b from
      mul_nonneg (mul_nonneg (by unfold S; positivity) (sq_nonneg _)) z.volume_pos.le) ht.2
    linarith only [hp,hh]
  have hChart := (le_abs_self _).trans (abs_positiveCountMean_referenceChart_sub_le (d:=x.a) b v
    z.neg z.strict.antitone hρ hρ' hv)
  have hBase := ActiveReal.positiveCountMean_eq_positiveMean_add_singletons
    ((by decide : 1 ≤ 2).trans x.a_ge_two) 0 b
  have hSing := ActiveReal.singletonMean_le (u:=0) le_rfl z.neg z.strict.antitone
  change positiveCountMean x.a (fun k => exp (b k)) 0 = ActiveReal.referenceMean x z + _ at hBase
  change (∑ j : Fin (r+1), binaryDensity (0+b j.succ)) ≤ (r+1:ℝ)*(width b (Fin.succ 0)-1) at hSing
  change _ ≤ ActiveReal.referenceMean x z + ((r+1:ℝ)*(width b (Fin.succ 0)-1)+
    ρ*(P^2)⁻¹*((r+2:ℝ)*(2*exp 1*F)*volume b)+2*S*F^2*volume b)
  linarith only [hSh,hChart,hBase,hSing]

/-- Reference data in the empty-count window give a common strict
upper corner and an exact real saddle for every interpolation parameter. -/
theorem emptyCountStationary_on_referenceChart {r : ℕ} (x : Configuration r)
    (z : ActiveReal.Reference x) (hL : 2^(r+3) < ActiveReal.loads x 0)
    (hb₀ : -1/2 ≤ z.v 0) {ρ δ : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1/2) (hδ : δ ∈ Set.Icc 0 1)
    (hsmall : exp ((z.v 0/4)*(δ*x.a)) ≤ 1/2)
    (hcapSmall : exp ((z.v 0/2)*(x.a:ℝ)) ≤ 1/2)
    (herr : referenceSecantInverseCost r*((r+3:ℝ)*emptyReferenceLoadError x.a z.v δ) < ρ)
    (hmean : ActiveReal.referenceMean x z+emptyReferenceCountError x.a z.v ρ < (1-δ)*x.a) :
    let J := (1-δ)*x.a
    let U := referenceChart z.v (fun _ => ρ)
    (∀ i, U i < 0) ∧
      ∀ t ∈ Set.Icc (0:ℝ) 1,
        interpolatedCountMean x.a x.b (fun k => exp (U k)) t 0 < J ∧
        ∃ y : EmptyCountStationary x t J (ActiveReal.loads x),
          (∀ i, y.w i ≤ U i ∧ |(y.w i-z.v i)*width z.v i| < ρ) ∧
          y.xi ≤ 0 ∧ |y.xi| ≤ 4*exp ((z.v 0/4)*(δ*x.a)) := by
  let J := (1-δ)*x.a
  let U := referenceChart z.v (fun _ => ρ)
  have hJ : 0 ≤ J := mul_nonneg (sub_nonneg.mpr hδ.2) x.a_pos.le
  have hJa : J ≤ (x.a:ℝ) := mul_le_of_le_one_left x.a_pos.le (sub_le_self _ hδ.1)
  have hPosErr : 0 ≤ emptyReferenceLoadError x.a z.v δ := by
    have hK := Saddle.lowerConstant_pos r 0
    have hV := z.volume_pos
    unfold emptyReferenceLoadError
    positivity
  have hU (j : Fin (r+2)) : |(fun _ : Fin (r+2) => ρ) j| ≤ 1/2 := by simpa only [abs_of_pos hρ] using hρ'
  have hUn (j : Fin (r+2)) : U j < 0 :=
    (referenceChart_width_comparable z.v (fun _ => ρ) z.neg hU j).2.1.trans_lt
      (div_neg_of_neg_of_pos (z.neg j) (by norm_num))
  refine ⟨hUn,fun t ht => ?_⟩
  have hc (v : Fin (r+2) → ℝ) (hv : ‖v‖ ≤ ρ) :
      interpolatedCountMean x.a x.b (fun k => exp (referenceChart z.v v k)) t 0 < J :=
    (interpolatedCountMean_referenceChart_le x z hρ.le hρ' ht v hv hcapSmall).trans_lt hmean
  refine ⟨hc (fun _ => ρ) ((pi_norm_le_iff_of_nonneg hρ.le).mpr fun _ => by simp [Real.norm_eq_abs,abs_of_pos hρ]),?_⟩
  have hErr (v : Fin (r+2) → ℝ) (hv : ‖v‖ ≤ ρ) (i : Fin (r+2)) :
      |profiledSpatialLoad x t J (referenceChart z.v v) i-
        load (parts (r+2) x.a 2) 0 (referenceChart z.v v) i| ≤ emptyReferenceLoadError x.a z.v δ*ActiveReal.loads x i := by
    let w := referenceChart z.v v
    let s := countProfileCenter x.a x.b t J w
    have hAbs (k : Fin (r+2)) : |v k| ≤ 1/2 := by rw [← Real.norm_eq_abs]; exact (norm_le_pi_norm v k).trans (hv.trans hρ')
    have hw (k : Fin (r+2)) : w k < 0 := (referenceChart_width_comparable z.v v z.neg hAbs k).2.1.trans_lt
      (div_neg_of_neg_of_pos (z.neg k) (by norm_num))
    have hs : s ≤ J := (countProfileCenter_spec x.a_le_b ((by decide : 1 ≤ 2).trans x.a_ge_two) ht hJ
      (by linarith only [hJa]) w hw (hc v hv)).1.2.le
    exact referenceChart_mixedLoad_error x z hL hb₀ v (hv.trans hρ') ht hδ.1 hs hsmall hcapSmall i
  obtain ⟨y,hy⟩ := exists_emptyCountStationary_of_reference x z hL ht hJ hJa hρ hρ' hPosErr herr hc hErr
  let v (i : Fin (r+2)) := (y.w i-z.v i)*width z.v i
  have hv : ‖v‖ ≤ ρ := (pi_norm_le_iff_of_nonneg hρ.le).mpr fun i => by rw [Real.norm_eq_abs]; exact (hy i).le
  have he : referenceChart z.v v = y.w := by
    funext i
    have hp : slack z.v i*width z.v i=1 := mul_inv_cancel₀ (slack_pos z.neg i).ne'
    change z.v i+slack z.v i*((y.w i-z.v i)*width z.v i) = y.w i
    rw [mul_left_comm,hp,mul_one]
    ring
  refine ⟨y,fun i => ⟨?_,hy i⟩,y.xi_nonpos ht hJa,?_⟩
  · rw [← he]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left ((le_abs_self (v i)).trans (hy i).le)
      (slack_pos z.neg i).le)
  · rw [EmptyCountStationary.xi,← he]
    exact referenceChart_abs_tilt_le x z.v v z.neg hb₀ (hv.trans hρ') ht hδ.1 y.count_mem.2.le hsmall

end
end Foulkes.FixedScale.Transition
