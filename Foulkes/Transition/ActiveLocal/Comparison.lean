import Foulkes.Transition.ActiveLocal.Coefficient

namespace Foulkes.FixedScale.Transition.ActiveLocal

open Finset Real Spatial ActiveShell Foulkes.Finite
open scoped Classical
noncomputable section

variable {r : ℕ} (x : Sample r)

def shellPressure (b : ℕ) : ℝ :=
  ∑ α ∈ added (r+2) x.d b, binaryPotential (logAt α x.u x.z.v)

theorem fullPressure_increment (hu : x.u < 0) (hd : 1 ≤ x.d) (b : ℕ) (hb : x.d ≤ b) :
    fullPressure x b - fullPressure x x.d = shellPressure x b := by
  let f (a : Fin (r+2) → ℕ) := (1-exp (x.u+∑ i,(a i:ℝ)*x.z.v i))⁻¹
  have hempty : added (r+2) x.d x.d = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro α hα
    have h := (mem_added α).mp hα
    have htotal := part_total α
    unfold degree at h
    omega
  have he : fullEuler x b = fullEuler x x.d * exp (shellPressure x b) := by
    rw [fullEuler,fullEuler,shellPressure,exp_sum]
    change (∏ α : Atom (r+2) b, f (part α)) = (∏ α : Atom (r+2) x.d, f (part α)) * _
    rw [prod_split_atoms hd hb f,prod_split_atoms hd le_rfl f,hempty,prod_empty,mul_one]
    congr 1
    apply prod_congr rfl
    intro α _
    have hlog : logAt α x.u x.z.v < 0 := add_neg_of_neg_of_nonpos hu
      (sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (x.z.neg i).le)
    change (1-exp (logAt α x.u x.z.v))⁻¹ = exp (binaryPotential (logAt α x.u x.z.v))
    rw [binaryPotential,exp_neg,exp_log (sub_pos.mpr (exp_lt_one_iff.mpr hlog))]
  rw [fullEuler_eq_exp x hu,fullEuler_eq_exp x hu,← exp_add] at he
  linarith only [exp_injective he]

theorem shellPressure_eq_pressure_sub (hd : 1 ≤ x.d) {b : ℕ} (hb : x.d ≤ b) :
    shellPressure x b = pressure (parts (r+2) b 2) x.u x.z.v -
      pressure (parts (r+2) x.d 2) x.u x.z.v := by
  let f (β : Fin (r+2) → ℕ) := Multiplicative.ofAdd
    (binaryPotential (x.u+∑ i,(β i:ℝ)*x.z.v i))
  have he : (∏ α ∈ added (r+2) b b, f (part α)) = 1 := by
    apply prod_eq_one
    intro α hα
    have ha := (mem_added α).mp hα
    have ht := part_total α
    unfold degree at ha
    omega
  have h₁ := prod_split_atoms hd hb f
  rw [prod_split_atoms (hd.trans hb) le_rfl f,he,mul_one] at h₁
  have h₂ := congrArg Multiplicative.toAdd h₁
  simp only [toAdd_mul,toAdd_prod] at h₂
  change pressure (parts (r+2) b 2) x.u x.z.v+(f 0).toAdd+
    (∑ i, (f (Pi.single i 1)).toAdd) =
    pressure (parts (r+2) x.d 2) x.u x.z.v+(f 0).toAdd+
      (∑ i, (f (Pi.single i 1)).toAdd)+shellPressure x b at h₂
  linarith only [h₂]


theorem fullPrefactor_same_point (hu : x.u < 0) (hd : 1 ≤ x.d)
    {n b : ℕ} (hb : x.d ≤ b) :
    fullPrefactor x x.d b =
      fullPrefactor x n x.d * exp (shellPressure x b + ((n:ℝ)-(x.d:ℝ))*x.u) := by
  have hlog : logRadiusAt x n = logRadiusAt x x.d + ((n:ℝ)-(x.d:ℝ))*x.u := by
    unfold logRadiusAt
    ring
  rw [fullPrefactor,fullPrefactor,fullEuler_eq_exp x hu,fullEuler_eq_exp x hu,
    hlog,exp_add (logRadiusAt x x.d),← fullPressure_increment x hu hd b hb,
    exp_add (fullPressure x b - fullPressure x x.d)]
  have hP : exp (fullPressure x b - fullPressure x x.d) =
      exp (fullPressure x b)/exp (fullPressure x x.d) := exp_sub _ _
  rw [hP]
  have hn := (Sample.inversionNormalization_pos (r:=r) true).ne'
  field_simp

/-- At a common point the real Euler gap gives the full prefactor gain.
The normalized integrals can each be compared with the same baseline. -/
theorem strict_near_diagonal (q : Configuration r) (hq : q.Legal) (hu : x.u < 0)
    (hd : x.d = q.a) (hn : x.n = q.b)
    (hL : ∀ i, x.L i = q.rows i.succ+weightStaircase (r+2) i)
    {η ε : ℝ} (hη : 0 < η) (hε : 0 ≤ ε)
    (hgap : shellPressure x q.b + η ≤ ((q.b:ℝ)-(q.a:ℝ))*(-x.u))
    (htarget : ‖(∫ v, insertedKernel x (insertion x.d q.a x.u) v) -
      ∫ v, x.inversionKernel true v‖ ≤ ε)
    (hsource : ‖(∫ v, insertedKernel x (insertion x.d q.b x.u) v) -
      ∫ v, x.inversionKernel true v‖ ≤ ε)
    (hsmall : 2*ε < (1-exp (-η))*(∫ v, x.inversionKernel true v).re) :
    q.sourceMultiplicity < q.targetMultiplicity := by
  have hda : 1 ≤ x.d := by rw [hd]; have := q.a_ge_two; omega
  have hdb : x.d ≤ q.b := hd ▸ q.a_le_b
  rw [← q.M_source,← q.M_target,
    M_eq_shellInsertion x q hq hu le_rfl q.a_le_b hd (by rw [hn,hd,Nat.add_comm]) hL,
    M_eq_shellInsertion x q hq hu q.a_le_b le_rfl hd (by rw [hn,hd]) hL,
    ← hd,fullPrefactor_same_point x hu hda hdb]
  let c := (∫ v,x.inversionKernel true v).re
  let t := (∫ v,insertedKernel x (insertion x.d x.d x.u) v).re
  let y := (∫ v,insertedKernel x (insertion x.d q.b x.u) v).re
  have ht : c-ε ≤ t := by
    have hh := (Complex.abs_re_le_norm ((∫ v, insertedKernel x (insertion x.d q.a x.u) v) -
      ∫ v, x.inversionKernel true v)).trans htarget
    rw [Complex.sub_re,← hd,abs_le] at hh
    linarith only [hh.1]
  have hy : y ≤ c+ε := by
    have hh := (Complex.re_le_norm ((∫ v, insertedKernel x (insertion x.d q.b x.u) v) -
      ∫ v, x.inversionKernel true v)).trans hsource
    rw [Complex.sub_re] at hh
    linarith only [hh]
  have hg : exp (shellPressure x q.b + ((q.b:ℝ)-(x.d:ℝ))*x.u) ≤ exp (-η) := by
    apply exp_le_exp.mpr
    rw [hd]
    linarith only [hgap]
  have hη' := exp_lt_one_iff.mpr (neg_lt_zero.mpr hη)
  have hc : 0 < c := pos_of_mul_pos_right (lt_of_le_of_lt (by positivity) hsmall) (by linarith)
  have he : exp (shellPressure x q.b + ((q.b:ℝ)-(x.d:ℝ))*x.u)*y < t := calc
    _ ≤ exp (shellPressure x q.b + ((q.b:ℝ)-(x.d:ℝ))*x.u)*(c+ε) :=
      mul_le_mul_of_nonneg_left hy (exp_pos _).le
    _ ≤ exp (-η)*(c+ε) := mul_le_mul_of_nonneg_right hg (by positivity)
    _ < c-ε := by
      have h := mul_le_of_le_one_left hε hη'.le
      nlinarith only [h,hsmall]
    _ ≤ t := ht
  rw [mul_assoc]
  exact mul_lt_mul_of_pos_left he (fullPrefactor_pos x hu _ _)

end
end Foulkes.FixedScale.Transition.ActiveLocal
