import Foulkes.Transition.EmptyOuter.Kernel

namespace Foulkes.FixedScale.Transition.EmptyOuter

open Real Filter Topology MeasureTheory Spatial Spatial.Sample EmptyLocal
open LargeBox (Phases)
noncomputable section

variable {r : ℕ}

private theorem insertionMass_polynomial (q : Configuration r) {J : ℕ} (hJ : J ≤ q.a)
    (hB : (q.b:ℝ)+1 ≤ (q.a:ℝ)^2) :
    insertionMass q J (2*(q.a:ℝ)^2) ≤ 24*(q.a:ℝ)^((2*(r+3)+4:ℕ):ℝ) := by
  have hJB : ((J+1:ℕ):ℝ) ≤ (q.a:ℝ)^2 := by
    refine le_trans ?_ hB
    exact_mod_cast Nat.add_le_add_right (hJ.trans q.a_le_b) 1
  have hpow := pow_le_pow_left₀ (show (0:ℝ) ≤ (q.b:ℝ)+1 by positivity) hB (r+3)
  unfold insertionMass
  rw [rpow_natCast]
  calc
    _ ≤ ((q.a:ℝ)^2)*((12*(2*(q.a:ℝ)^2))*((q.a:ℝ)^2)^(r+3)) :=
      mul_le_mul hJB (mul_le_mul_of_nonneg_left hpow (by positivity)) (by positivity) (by positivity)
    _ = _ := by rw [← pow_mul,pow_add]; ring

/-- The outer integral of the normalized actual derivative is smaller
than every inverse power of the degree. All bounds are uniform in the
interpolation parameter and in the actual point on the stated chart. -/
theorem eventually_actualKernelAt_outer_le (q : CaseSequence r) (x : ℕ → Sample r)
    (J : ℕ → ℕ) (ha : Tendsto (fun n => (q n).a) atTop atTop)
    {M T κ D ε : ℝ} (hr : Regime x M) (hκ : 0 < κ) (hε : 0 < ε)
    (hData : ∀ᶠ n in atTop, (x n).d ≤ (q n).a ∧ J n ≤ (q n).a ∧
      ((q n).b:ℝ)+1 ≤ ((q n).a:ℝ)^2 ∧ κ ≤ exp (-1/2)*exp ((x n).z.v 1))
    (N : ℝ) :
    ∀ᶠ n in atTop, ∀ t ∈ Set.Icc (0:ℝ) 1,
      ∀ z : EmptyCountStationary (q n) t (J n:ℝ) (x n).w,
      ∀ c : Fin (r+2) → ℝ, (∀ i, |c i| ≤ 1/2) → z.w = referenceChart (x n).z.v c →
      -T ≤ z.xi → ((q n).a:ℝ)^(-D) ≤ leadingAt z.w →
      ∀ ω : ℝ, ((q n).a:ℝ)^(-D) ≤ ω →
      ‖∫ V, actualKernelAt (x n) z.w (q n) (J n) t
          (EmptyEndpoints.action (q n) (x n).w z.w z.s t) ω V -
        (centralDomain (x n) (cluster x true) (((q n).a:ℝ)^ε)).indicator
          (actualKernelAt (x n) z.w (q n) (J n) t
            (EmptyEndpoints.action (q n) (x n).w z.w z.s t) ω) V‖ ≤ ((q n).a:ℝ)^(-N) := by
  let C := orbitBound r M
  have hC : 0 < C := zero_lt_one.trans_le (orbitBound_ge _ _)
  let A (n : ℕ) : ℝ := (q n).a
  let F (n : ℕ) := centralDomain (x n) (cluster x true) (A n^ε)
  let l : ℕ := r+3
  have hl : r+3 < 2*l := by unfold l; omega
  let p : ℝ := ((2*(r+3)+4:ℕ):ℝ)+2*D
  obtain ⟨m,hm⟩ := exists_nat_gt ((p+N)/(2*ε))
  have hm' : p+N < 2*ε*m := by
    have hh := (div_lt_iff₀ (show 0 < 2*ε by positivity)).mp hm
    linarith only [hh]
  let Q := 24*EmptyEndpoints.weylConstant r*paddedColorConstant r M (rate r T κ) (l+m)
  have hQ : 0 < Q := by
    have := paddedColorConstant_pos r M (rate_pos r T κ) (l+m)
    unfold Q EmptyEndpoints.weylConstant
    positivity
  let I := ∫ V : Phases r, (1+‖V‖^2)^(-(l:ℝ))
  have hI : 0 ≤ I := integral_nonneg fun _ => by positivity
  let E := Q*C^(2*m)*I
  have hE : 0 ≤ E := by unfold E; positivity
  have ha' : Tendsto A atTop atTop := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp ha
  have hlim := ((tendsto_rpow_atTop (show 0 < 2*ε*m-p-N by linarith only [hm'])).comp ha').eventually_ge_atTop E
  filter_upwards [hData,hr.regular,hlim,eventually_norm_gt_outside_centralDomain hr
    (fun n => A n^ε)] with n hd hx he hOuter
  intro t ht z c hc hz ht' hL ω hω
  obtain ⟨hd,hJ,hB,hAnchor⟩ := hd
  have hA : 0 < A n := (q n).a_pos
  have hω₀ := (rpow_pos_of_pos hA _).trans_le hω
  have hL₀ := (rpow_pos_of_pos hA _).trans_le hL
  have hW (i : Fin (r+2)) : width z.w i ≤ 2*(A n)^2 := by
    rw [hz]
    refine (referenceChart_width_comparable (x n).z.v c (x n).z.neg hc i).2.2.2.trans ?_
    have hwidth := (x n).z.width_le i
    have hdb : ((x n).d:ℝ)+1 ≤ ((q n).b:ℝ)+1 :=
      add_le_add_left (Nat.cast_le.mpr (hd.trans (q n).a_le_b)) _
    exact mul_le_mul_of_nonneg_left (hwidth.trans (hdb.trans hB)) (by norm_num)
  let K := actualKernelAt (x n) z.w (q n) (J n) t
    (EmptyEndpoints.action (q n) (x n).w z.w z.s t) ω
  have hK : Integrable K := actualKernelAt_integrable _ _ (z.neg 0) _ _ _ _ _
  have hD : MeasurableSet (F n) := (centralDomain_closed _ _ _).measurableSet
  have hEq (V : Phases r) : K V - (F n).indicator K V = ((F n)ᶜ.indicator K) V := by
    by_cases hV : V ∈ F n <;> simp [hV]
  change ‖∫ V, K V-(F n).indicator K V‖ ≤ _
  simp_rw [hEq]
  rw [integral_indicator hD.compl]
  have hnorm (V : Phases r) : ‖K V‖ ≤ (Q*A n^p)/(1+‖V‖^2)^(l+m) := by
    have h := norm_actualKernelAt_le (q n) (x n) hJ hd ht z c hc hz ht' hκ hAnchor hW
      hω₀ hL₀ hx.1 hx.2 (l+m) V
    refine h.trans (div_le_div_of_nonneg_right ?_ (by positivity))
    have hpow := rpow_pos_of_pos hA (-D)
    have hden := mul_le_mul hω hL hpow.le hω₀.le
    have hnum := insertionMass_polynomial (q n) hJ hB
    change _ ≤ Q*A n^p
    have hWeyl : 0 ≤ EmptyEndpoints.weylConstant r*paddedColorConstant r M (rate r T κ) (l+m) := by
      have := paddedColorConstant_pos r M (rate_pos r T κ) (l+m)
      unfold EmptyEndpoints.weylConstant
      positivity
    rw [mul_assoc]
    refine (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hnum hWeyl)
      (mul_pos hpow hpow) hden).trans_eq ?_
    change (24*A n^((2*(r+3)+4:ℕ):ℝ)*_) / (A n^(-D)*A n^(-D)) = _
    rw [← rpow_add hA,show -D + -D = -(2*D) by ring,rpow_neg hA.le,div_inv_eq_mul]
    unfold Q p
    rw [rpow_add hA]
    ring
  have hh := norm_integral_outer_le K ((F n)ᶜ)
    (B:=Q*A n^p) (R:=A n^ε/C) (by positivity) (by positivity) hl m hD.compl hK.integrableOn
    (fun V hV => (hOuter V hV).le) hnorm
  have hR : 0 < A n^ε/C := div_pos (rpow_pos_of_pos hA _) hC
  have hden := pow_le_pow_left₀ (show 0 ≤ (A n^ε/C)^2 by positivity)
    (le_add_of_nonneg_left (show (0:ℝ) ≤ 1 by norm_num)) m
  refine hh.trans ((mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity)
    (pow_pos (sq_pos_of_pos hR) _) hden) hI).trans ?_)
  have hRpow : ((A n^ε/C)^2)^m = A n^(2*ε*m)/C^(2*m) := by
    rw [← pow_mul,div_pow,← rpow_natCast (A n^ε),← rpow_mul hA.le]
    push_cast
    ring_nf
  change (Q*A n^p/((A n^ε/C)^2)^m)*I ≤ A n^(-N)
  rw [hRpow,div_div_eq_mul_div]
  have hCfac : (Q*A n^p*C^(2*m)/A n^(2*ε*m))*I = E*A n^p/A n^(2*ε*m) := by unfold E; ring
  rw [hCfac,div_le_iff₀ (rpow_pos_of_pos hA _),← rpow_add hA]
  change E ≤ A n^(2*ε*m-p-N) at he
  have hh' := mul_le_mul_of_nonneg_right he (rpow_nonneg hA.le p)
  rw [← rpow_add hA,show 2*ε*m-p-N+p = -N+2*ε*m by ring] at hh'
  exact hh'

end
end Foulkes.FixedScale.Transition.EmptyOuter
