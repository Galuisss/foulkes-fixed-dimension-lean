import Foulkes.Transition.EmptyOuter.ColorBox
import Foulkes.Transition.EmptyOuter.Insertion
import Foulkes.Transition.EmptyStationaryPoint
import Foulkes.Transition.EmptyEndpoints.Sequence

namespace Foulkes.FixedScale.Transition.EmptyOuter

open Finset Real Spatial Spatial.Sample EmptyLocal Foulkes.Finite CountCurve
open LargeBox (Phases)
open scoped Classical
noncomputable section

local instance : Fact (0 < (2:ℝ)*π) := ⟨mul_pos (by norm_num) pi_pos⟩

variable {r : ℕ}

def insertionMass (q : Configuration r) (J : ℕ) (P : ℝ) : ℝ :=
  (J+1:ℕ) * ((12*P)*((q.b:ℝ)+1)^(r+3))

theorem insertionMass_nonneg (q : Configuration r) (J : ℕ) {P : ℝ} (hP : 0 ≤ P) :
    0 ≤ insertionMass q J P := by unfold insertionMass; positivity

theorem norm_actualAmplitudeAt_le (q : Configuration r) (x : Sample r) {J : ℕ}
    (hJ : J ≤ q.a) (ha : x.d ≤ q.a) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (z : EmptyCountStationary q t (J:ℝ) x.w)
    (c : Fin (r+2) → ℝ) (hc : ∀ i, |c i| ≤ 1/2) (hz : z.w = referenceChart x.z.v c)
    {T κ P ω : ℝ} (hT : -T ≤ z.xi) (hκ : 0 < κ) (hAnchor : κ ≤ exp (-1/2)*exp (x.z.v 1))
    (hP : ∀ i, width z.w i ≤ P) (hω : 0 < ω) (V : Phases r) (hV : V ∈ x.inversionDomain false) :
    ‖actualAmplitudeAt x z.w q J t (EmptyEndpoints.action q x.w z.w z.s t) ω V‖ ≤
      (insertionMass q J P/ω) * exp (-(rate r T κ*spatialPenalty x (x.phi false V))) := by
  let φ := x.phi false V
  let M := (12*P)*((q.b:ℝ)+1)^(r+3)
  let D := rate r T κ*spatialPenalty x φ
  let F := mixedAxisPressure q (z.w 0) t z.s-z.s*z.xi+
    mixedColorPressure q t (fun i => exp (z.w i)) z.xi
  have hP₀ : 0 ≤ P := (zero_le_one.trans (width_ge z.neg 0)).trans (hP 0)
  have hM : 0 ≤ M := by unfold M; positivity
  have hξ := z.xi_nonpos ht (by exact_mod_cast hJ)
  have hs : z.s < (q.a:ℝ)+1 := by
    linarith only [z.count_mem.2,(show (J:ℝ) ≤ q.a from Nat.cast_le.mpr hJ)]
  have hs' : z.s < (q.b:ℝ)+1 := by
    linarith only [hs,(show (q.a:ℝ) ≤ q.b from Nat.cast_le.mpr q.a_le_b)]
  have hφ : ∀ i, |φ i| ≤ π := fun i =>
    abs_le.mpr ⟨(hV.2 i (Set.mem_univ _)).1.le,(hV.2 i (Set.mem_univ _)).2⟩
  have hS (j : ℕ) (hj : j ∈ range (J+1)) : j ≤ q.a ∧ j ≤ q.b ∧ (0:ℝ)*0 ≤ 0*j := by
    have hjA : j ≤ q.a := (Nat.lt_succ_iff.mp (mem_range.mp hj)).trans hJ
    exact ⟨hjA,hjA.trans q.a_le_b,by simp⟩
  have hcolor {d : ℕ} (hd : x.d ≤ d) (ψ : ℝ) (hψ : |ψ| ≤ π) :
      ‖Box.complexEuler (Box.positiveAtoms r d) z.xi (Saddle.pad z.w) ψ (Saddle.pad φ)‖ /
        Box.realEuler (Box.positiveAtoms r d) z.xi (Saddle.pad z.w) ≤ exp (-D) := by
    rw [hz]
    exact colorbox x hd c φ hc hT hξ hκ hAnchor hφ hψ
  have hb := norm_sum_mixedTermInsertions_colorbox_le q (Saddle.pad z.w) (Saddle.pad φ) rfl rfl
    (z.neg 0) (τ:=0) (m:=0) (M:=M) (D:=D) ht.1 ht.2 hs hs' (range (J+1)) hS hM
    (by
      simp only [add_zero]
      exact ⟨positive_atom_lt z.neg hξ,positive_atom_lt z.neg hξ,hcolor ha,hcolor (ha.trans q.a_le_b)⟩)
    (by
      dsimp only
      simp only [add_zero]
      intro j hj α
      apply insertion_bound q z.w φ z.neg _ hP (hS j hj).1
      rw [norm_mul,show ‖fourier 1 α‖ = 1 from Circle.norm_coe _,mul_one,
        Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
      exact exp_le_one_iff.mpr hξ)
  have hD : ‖negativeDerivativeKernel q J t (mixedPoint z.w φ)‖ ≤ insertionMass q J P*exp (F-D) := by
    have hy : (fun k : Fin (r+2) => (exp ((Saddle.pad z.w) k.succ):ℂ) *
        Complex.exp (Complex.I*((Saddle.pad φ) k.succ:ℂ))) = mixedPoint z.w φ := rfl
    simp only [hy,add_zero,zero_mul,sub_zero,card_range] at hb
    rw [negativeDerivativeKernel,norm_neg]
    exact hb
  have hEq : EmptyEndpoints.action q x.w z.w z.s t + ∑ i, x.w i*z.w i = F := by
    unfold EmptyEndpoints.action F EmptyCountStationary.xi
    ring
  unfold actualAmplitudeAt
  rw [norm_div,norm_mul,Complex.norm_exp]
  have hphase : (-(Complex.I * (↑(∑ i, (x.L i:ℝ)*x.phi false V i):ℂ))).re = 0 := by
    simp [Complex.mul_re]
  rw [hphase,exp_zero,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (mul_pos (exp_pos _) hω),hEq]
  refine (div_le_div_of_nonneg_right hD (by positivity)).trans_eq ?_
  rw [exp_sub,exp_neg]
  field_simp
  ring

end
end Foulkes.FixedScale.Transition.EmptyOuter
