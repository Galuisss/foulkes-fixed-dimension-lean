import Foulkes.FixedScale.Diagonal.Match

namespace Foulkes.FixedScale.Diagonal
open Finset Real Filter Topology Foulkes.Finite LargeBox
noncomputable section

variable {r : ℕ} {x : Configuration r} {A C T Θ δ : ℝ}

def boseDen (p ρ q : ℝ) := (1-ρ*p)*(1-ρ*p*q)
def boseKernel (p ρ q : ℝ) := p / boseDen p ρ q

theorem abs_mul_sub_mul_unit {a b c d : ℝ} (ha : |a| ≤ 1) (hd : |d| ≤ 1) :
    |a*b-c*d| ≤ |a-c|+|b-d| := by
  rw [show a*b-c*d = (a-c)*d+a*(b-d) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) hd)
    (mul_le_of_le_one_left (abs_nonneg _) ha)

theorem unit_abs {a : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) : |a| ≤ 1 := by
  rw [abs_of_nonneg ha.1]
  exact ha.2

theorem boseDen_bounds (hA : 1 ≤ A) {p ρ q : ℝ}
    (hp : p ∈ Set.Icc (0:ℝ) (exp (-A⁻¹)))
    (hρ : ρ ∈ Set.Icc (0:ℝ) 1) (hq : q ∈ Set.Icc (0:ℝ) 1) :
    boseDen p ρ q ∈ Set.Icc ((poleGap A)^2) 1 := by
  have hρp := mul_nonneg hρ.1 hp.1
  have hl := (mul_le_of_le_one_left hp.1 hρ.2).trans hp.2
  have hb : poleGap A ≤ 1-ρ*p := sub_le_sub_left hl _
  have hb' : poleGap A ≤ 1-ρ*p*q := sub_le_sub_left ((mul_le_of_le_one_right hρp hq.2).trans hl) _
  have hg := (poleGap_pos hA).le
  unfold boseDen
  rw [Set.mem_Icc,pow_two]
  exact ⟨mul_le_mul hb hb' hg (hg.trans hb),
    (mul_le_of_le_one_right (hg.trans hb) (sub_le_self _ (mul_nonneg hρp hq.1))).trans
      (sub_le_self _ hρp)⟩

theorem boseDen_sub_bound {p ρ q P R Q : ℝ}
    (hp : p ∈ Set.Icc (0:ℝ) 1) (hρ : ρ ∈ Set.Icc (0:ℝ) 1) (_hq : q ∈ Set.Icc (0:ℝ) 1)
    (hP : P ∈ Set.Icc (0:ℝ) 1) (hR : R ∈ Set.Icc (0:ℝ) 1) (hQ : Q ∈ Set.Icc (0:ℝ) 1) :
    |boseDen p ρ q-boseDen P R Q| ≤ 2*|p-P|+2*|ρ-R|+|q-Q| := by
  have hρθ : ρ*p ∈ Set.Icc (0:ℝ) 1 :=
    ⟨mul_nonneg hρ.1 hp.1, (mul_le_of_le_one_left hp.1 hρ.2).trans hp.2⟩
  have hRP : R*P ∈ Set.Icc (0:ℝ) 1 :=
    ⟨mul_nonneg hR.1 hP.1, (mul_le_of_le_one_left hP.1 hR.2).trans hP.2⟩
  have h₁ := abs_mul_sub_mul_unit (b:=p) (c:=R) (unit_abs hρ) (unit_abs hP)
  have h₂ := abs_mul_sub_mul_unit (b:=q) (c:=R*P) (unit_abs hρθ) (unit_abs hQ)
  have h₃ : |1-ρ*p| ≤ 1 := unit_abs
    ⟨sub_nonneg.mpr hρθ.2,sub_le_self _ hρθ.1⟩
  have h₄ : |1-R*P*Q| ≤ 1 := unit_abs
    ⟨sub_nonneg.mpr ((mul_le_of_le_one_right hRP.1 hQ.2).trans hRP.2),
      sub_le_self _ (mul_nonneg hRP.1 hQ.1)⟩
  have hh := abs_mul_sub_mul_unit (b:=1-ρ*p*q) (c:=1-R*P) h₃ h₄
  rw [sub_sub_sub_cancel_left,sub_sub_sub_cancel_left,abs_sub_comm (R*P),abs_sub_comm (R*P*Q)] at hh
  exact hh.trans (by linarith only [h₁,h₂])

theorem boseKernel_nonneg (hA : 1 ≤ A) {p ρ q : ℝ}
    (hp : p ∈ Set.Icc (0:ℝ) (exp (-A⁻¹)))
    (hρ : ρ ∈ Set.Icc (0:ℝ) 1) (hq : q ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ boseKernel p ρ q :=
  div_nonneg hp.1 ((sq_nonneg (poleGap A)).trans (boseDen_bounds hA hp hρ hq).1)

theorem boseKernel_upper (hA : 1 ≤ A) {p ρ q : ℝ}
    (hp : p ∈ Set.Icc (0:ℝ) (exp (-A⁻¹)))
    (hρ : ρ ∈ Set.Icc (0:ℝ) 1) (hq : q ∈ Set.Icc (0:ℝ) 1) :
    boseKernel p ρ q ≤ p * ((poleGap A)^2)⁻¹ := by
  rw [boseKernel,← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left hp.1 (sq_pos_of_pos (poleGap_pos hA)) (boseDen_bounds hA hp hρ hq).1

theorem boseKernel_sub_bound (hA : 1 ≤ A) {p ρ q P R Q : ℝ}
    (hp : p ∈ Set.Icc (0:ℝ) (exp (-A⁻¹))) (hP : P ∈ Set.Icc (0:ℝ) (exp (-A⁻¹)))
    (hρ : ρ ∈ Set.Icc (0:ℝ) 1) (hq : q ∈ Set.Icc (0:ℝ) 1)
    (hR : R ∈ Set.Icc (0:ℝ) 1) (hQ : Q ∈ Set.Icc (0:ℝ) 1) :
    |boseKernel p ρ q-boseKernel P R Q| ≤
      |p-P| * ((poleGap A)^2)⁻¹ +
        P * (2*|p-P|+2*|ρ-R|+|q-Q|) * ((poleGap A)^2)⁻¹^2 := by
  let d := boseDen p ρ q
  let D := boseDen P R Q
  let g := (poleGap A)^2
  have hd : g ≤ d := (boseDen_bounds hA hp hρ hq).1
  have hD : g ≤ D := (boseDen_bounds hA hP hR hQ).1
  have hg : 0 < g := sq_pos_of_pos (poleGap_pos hA)
  have hd0 := hg.trans_le hd
  have hD0 := hg.trans_le hD
  have hpo := exp_le_one_iff.mpr (neg_nonpos.mpr (inv_nonneg.mpr (zero_le_one.trans hA)))
  have hdiff := boseDen_sub_bound ⟨hp.1,hp.2.trans hpo⟩ hρ hq ⟨hP.1,hP.2.trans hpo⟩ hR hQ
  have hEq : p/d-P/D = (p-P)/d + P*(D-d)/(d*D) := by
    field_simp
    ring
  change |p/d-P/D| ≤ _
  rw [hEq]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_div,abs_of_pos hd0,← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hg hd
  · rw [abs_div,abs_of_pos (mul_pos hd0 hD0),abs_mul,abs_of_nonneg hP.1,abs_sub_comm D d]
    change P * |d-D| / (d*D) ≤ P * (2*|p-P|+2*|ρ-R|+|q-Q|) * (g⁻¹)^2
    rw [inv_pow g 2,← div_eq_mul_inv]
    exact div_le_div₀ (mul_nonneg hP.1 (by positivity)) (mul_le_mul_of_nonneg_left hdiff hP.1)
      (sq_pos_of_pos hg) (by rw [pow_two]; exact mul_le_mul hd hD hg.le hd0.le)

def kernelError (x : Configuration r) (C ρ q R Q : ℝ) :=
  displacement x C + |ρ-R| + |q-Q|

def kernelLipschitz (A : ℝ) := ((poleGap A)^2)⁻¹ + 2*((poleGap A)^2)⁻¹^2

theorem kernel_point_bound (hC : 0 ≤ C) (hb : (x.b:ℝ) ≤ C*x.a)
    (hs : Controls (src x) A T Θ δ) (ht : Controls (tgt x) A T Θ δ) (hδ : 0 < δ)
    {ρ q R Q : ℝ} (hρ : ρ ∈ Set.Icc (0:ℝ) 1) (hq : q ∈ Set.Icc (0:ℝ) 1)
    (hR : R ∈ Set.Icc (0:ℝ) 1) (hQ : Q ∈ Set.Icc (0:ℝ) 1)
    (f : Fin (r+1) → ℕ) {j : ℕ} (hj : j ≤ x.b) :
    |boseKernel (expAt (src x) f j) ρ q-boseKernel (expAt (tgt x) f j) R Q| ≤
      kernelLipschitz A * kernelError x C ρ q R Q * (1+Color.size f) * exp (-(δ*Color.size f)) := by
  let p := expAt (src x) f j
  let P := expAt (tgt x) f j
  let g := ((poleGap A)^2)⁻¹
  let z := exp (-(δ*Color.size f))
  let m := (1+(Color.size f:ℝ))
  let B := kernelError x C ρ q R Q
  have hp : p ∈ Set.Icc (0:ℝ) (exp (-A⁻¹)) := ⟨(exp_pos _).le,expAt_pole _ hs _ _⟩
  have hP : P ∈ Set.Icc (0:ℝ) (exp (-A⁻¹)) := ⟨(exp_pos _).le,expAt_pole _ ht _ _⟩
  have hz : z ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr
    (mul_nonneg hδ.le (Nat.cast_nonneg _)))
  have hm : 1 ≤ m := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hg : 0 ≤ g := inv_nonneg.mpr (sq_nonneg _)
  have hB : displacement x C ≤ B := by unfold B kernelError; linarith only [abs_nonneg (ρ-R),abs_nonneg (q-Q)]
  have hdiff : |p-P| ≤ displacement x C*m*z := expAt_sub_bound hC hb hs ht f hj
  have hdiff' : |p-P| ≤ B*m*z := hdiff.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB (zero_le_one.trans hm)) (exp_pos _).le)
  have hsum : 2*|p-P|+2*|ρ-R|+|q-Q| ≤ 2*B*m := by
    have hx : |p-P| ≤ displacement x C*m :=
      hdiff.trans (mul_le_of_le_one_right (mul_nonneg (displacement_nonneg hC) (zero_le_one.trans hm)) hz)
    have hy := mul_le_mul_of_nonneg_left hm (abs_nonneg (ρ-R))
    have hw := mul_le_mul_of_nonneg_left hm (abs_nonneg (q-Q))
    have hn := mul_nonneg (abs_nonneg (q-Q)) (zero_le_one.trans hm)
    unfold B kernelError
    linarith only [hx,hy,hw,hn]
  refine (boseKernel_sub_bound hs.regular.one hp hP hρ hq hR hQ).trans ?_
  change |p-P| * g + P*(2*|p-P|+2*|ρ-R|+|q-Q|)*g^2 ≤ (g+2*g^2)*B*m*z
  have hPz : P ≤ z := expAt_geom _ ht _ _
  refine (add_le_add (mul_le_mul_of_nonneg_right hdiff' hg) (mul_le_mul_of_nonneg_right
    (mul_le_mul hPz hsum (by positivity) (exp_pos _).le) (sq_nonneg g))).trans_eq ?_
  ring

end
end Foulkes.FixedScale.Diagonal
