import Foulkes.Transition.Box.CountAxis
import Foulkes.Transition.Box.SeriesBound

namespace Foulkes.FixedScale.Transition.Box
open Finset Real Foulkes.Finite
open scoped Classical
noncomputable section

private theorem countSeries_estimates {ξ ξ₀ A : ℝ}
    (hξ : 0 < ξ) (hξ₀ : ξ ≤ ξ₀) (hAξ : 1 ≤ A*ξ) :
    exp (-ξ)/(1-exp (-ξ))^2 ≤ (1+ξ₀)^2*(A/ξ) ∧
      exp (-ξ)/(1-exp (-ξ)) ≤ 1/ξ ∧ -log (1-exp (-ξ)) ≤ log (2+1/ξ) := by
  let q := exp (-ξ)
  let δ := 1-q
  have hq : 0 < q := exp_pos _
  have hq₁ : q < 1 := exp_lt_one_iff.mpr (neg_neg_of_pos hξ)
  have hδ : 0 < δ := sub_pos.mpr hq₁
  have hξp : 0 < 1+ξ₀ := by linarith only [hξ,hξ₀]
  have hbase : ξ/(1+ξ) ≤ δ := countPole_ge_ratio hξ
  have hδ₀ : ξ/(1+ξ₀) ≤ δ :=
    (div_le_div_of_nonneg_left hξ.le (by positivity) (add_le_add le_rfl hξ₀)).trans hbase
  refine ⟨?_,?_,?_⟩
  · change q/δ^2 ≤ _
    have hh := div_le_div₀ (by norm_num : (0:ℝ) ≤ 1) hq₁.le
      (sq_pos_of_pos (div_pos hξ hξp))
      (pow_le_pow_left₀ (div_nonneg hξ.le hξp.le) hδ₀ 2)
    have he : 1/(ξ/(1+ξ₀))^2 = (1+ξ₀)^2/ξ^2 := by field_simp
    rw [he] at hh
    refine hh.trans ?_
    have h' : (1:ℝ)/ξ^2 ≤ A/ξ := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hξ) hξ]
      exact (mul_le_mul_of_nonneg_right hAξ hξ.le).trans_eq (by ring)
    exact (mul_le_mul_of_nonneg_left h' (sq_nonneg (1+ξ₀))).trans_eq' (by ring)
  · change q/δ ≤ _
    have he : q/δ = (exp ξ-1)⁻¹ := by
      have h := (sub_pos.mpr (one_lt_exp_iff.mpr hξ)).ne'
      field_simp [hδ.ne']
      unfold δ q
      rw [mul_sub,← exp_add,neg_add_cancel,exp_zero,mul_one]
    rw [he,one_div]
    exact inv_anti₀ hξ (by linarith only [add_one_le_exp ξ])
  · change -log δ ≤ _
    rw [← log_inv]
    apply log_le_log (inv_pos.mpr hδ)
    have hh := inv_anti₀ (div_pos hξ (by positivity)) hbase
    have he : (ξ/(1+ξ))⁻¹ = 1+1/ξ := by field_simp; ring
    rw [he] at hh
    exact hh.trans (by linarith)

namespace Rectangle
variable {r d : ℕ} (B : Rectangle r d) {S : Finset (Atom r d)}
    {ξ ξ₀ c U A R K : ℝ} {v : Fin (r+3) → ℝ} {e : Fin (r+2) → ℝ}

/-- The count variance includes the empty, one-row, and multi-row
contributions. The empty term is absorbed once `1 ≤ A * ξ`. -/
theorem countVariance_upper (h : B.UpperRadii (-ξ) v e c U)
    (hξ : 0 < ξ) (hξ₀ : ξ ≤ ξ₀) (hAξ : 1 ≤ A*ξ)
    (hA : ∀ i, (B.width i:ℝ) ≤ A) (he : ∀ i, e i ≤ 1) (hKR : B.volume ≤ K*R)
    (T : Finset (Finset (Fin (r+2)))) (hT : ∀ α ∈ S, occupied α ∈ T)
    (hp : ∀ α ∈ S, atomRadius (-ξ) v α < 1) :
    countVariance S (-ξ) v ≤ (T.card:ℝ) *
      (((1+ξ₀)^2+supportCoefficient c U 0)*(A/ξ) +
        (max 1 (supportCoefficient c U 0))^(r+2) * (K*R)*log (2+1/ξ)) := by
  let q := exp (-ξ)
  let D := supportCoefficient c U 0
  let F := (max 1 D)^(r+2) * (K*R)
  have hD : 0 ≤ D := by
    have := h.decay
    have := h.multiple
    unfold D supportCoefficient
    positivity
  have hA' : 0 ≤ A := (Nat.cast_nonneg (α:=ℝ) (B.width 0)).trans (hA 0)
  have hF : 0 ≤ F := mul_nonneg (pow_nonneg (zero_le_one.trans (le_max_left _ _)) _)
    (B.volume_pos.le.trans hKR)
  have hq : 0 < q := exp_pos _
  have hq₁ : q < 1 := exp_lt_one_iff.mpr (neg_neg_of_pos hξ)
  have hpows (n : ℕ) : exp (-ξ*((n+1:ℕ):ℝ)) = q^(n+1) := by unfold q; rw [mul_comm,exp_nat_mul]
  have hterm (I : Finset (Fin (r+2))) (n : ℕ) :
      ((n+1:ℕ):ℝ) *
        (B.supportAmplitude c U e I 0 / (((n+1:ℕ):ℝ)^(supportDegree I 0)) *
          exp (-(B.supportRate (-ξ) c I)*((n+1:ℕ):ℝ))*outsideFactor I 0) ≤
        ((n+1:ℕ):ℝ)*q^(n+1) + D*A*q^(n+1)+ F*q^(n+1)/((n+1:ℕ):ℝ) := by
    let n' : ℝ := (n+1:ℕ)
    have hn : 0 < n' := Nat.cast_pos.mpr (Nat.succ_pos _)
    have hn₁ : 1 ≤ n' := by
      change (1:ℝ) ≤ ((n+1:ℕ):ℝ)
      exact_mod_cast (show 1 ≤ n+1 by omega)
    have hAamp := B.supportAmplitude_nonneg h I 0
    have hpow : exp (-(B.supportRate (-ξ) c I)*n') ≤ q^(n+1) := by
      rw [← hpows]
      apply exp_le_exp.mpr
      apply mul_le_mul_of_nonneg_right _ hn.le
      unfold supportRate
      rw [neg_neg]
      have hc := h.decay
      linarith only [sum_nonneg (s:=I) (f:=fun i => c/(4*(B.width i:ℝ))) (fun _ _ => by positivity)]
    have hdeg : supportDegree I (fun _ => 0) = I.card := by simp [supportDegree]
    rw [show (0 : Fin (r+2) → ℕ) = fun _ => 0 from rfl,hdeg,show outsideFactor I (fun _ => 0) = 1 by
      simp [outsideFactor],mul_one]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow
      (div_nonneg hAamp (pow_nonneg hn.le _))) hn.le).trans ?_
    change n'*(B.supportAmplitude c U e I 0/n'^I.card*q^(n+1)) ≤ _
    by_cases h0 : I.card=0
    · rw [h0,pow_zero,div_one,card_eq_zero.mp h0,supportAmplitude,prod_empty,one_mul]
      exact le_add_of_nonneg_right (div_nonneg (mul_nonneg hF (pow_nonneg hq.le _)) hn.le) |>.trans'
        (le_add_of_nonneg_right (mul_nonneg (mul_nonneg hD hA') (pow_nonneg hq.le _)))
    by_cases h1 : I.card=1
    · obtain ⟨i,hi⟩ := card_eq_one.mp h1
      rw [h1,pow_one,show n'*(B.supportAmplitude c U e I 0/n'*q^(n+1)) =
        B.supportAmplitude c U e I 0*q^(n+1) by field_simp]
      have hi' : B.supportAmplitude c U e I 0 ≤ D*A := by
        rw [hi,supportAmplitude,prod_singleton]
        change D*e i*(B.width i:ℝ) ≤ D*A
        have hh := (mul_le_of_le_one_right (Nat.cast_nonneg (α:=ℝ) (B.width i)) (he i)).trans (hA i)
        exact (mul_le_mul_of_nonneg_left hh hD).trans_eq' (by ring)
      have hh := mul_le_mul_of_nonneg_right hi' (pow_nonneg hq.le (n+1))
      exact hh.trans ((le_add_of_nonneg_left (mul_nonneg hn.le (pow_nonneg hq.le _))).trans
        (le_add_of_nonneg_right (div_nonneg (mul_nonneg hF (pow_nonneg hq.le _)) hn.le)))
    have h₂ : 2 ≤ I.card := by omega
    have ha : B.supportAmplitude c U e I 0 ≤ F := by
      unfold supportAmplitude
      calc
        _ ≤ ∏ i ∈ I, max 1 D * (B.width i:ℝ) := by
          apply prod_le_prod₀ (fun i _ => mul_nonneg (mul_nonneg hD (h.odds i)) (Nat.cast_nonneg _))
          intro i _
          exact mul_le_mul_of_nonneg_right
            ((mul_le_of_le_one_right hD (he i)).trans (le_max_right _ _)) (Nat.cast_nonneg _)
        _ ≤ ∏ i : Fin (r+2), max 1 D * (B.width i:ℝ) := by
          apply prod_le_prod_of_subset_of_one_le₀ (subset_univ _)
            (fun i _ => mul_nonneg (zero_le_one.trans (le_max_left _ _)) (Nat.cast_nonneg _))
          intro i _ _
          have hw : (1:ℝ) ≤ B.width i := by exact_mod_cast Nat.succ_le_of_lt (B.width_pos i)
          exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) hw
        _ ≤ F := by
          rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
          exact mul_le_mul_of_nonneg_left hKR (pow_nonneg (zero_le_one.trans (le_max_left _ _)) _)
    have hh : B.supportAmplitude c U e I 0/n'^I.card ≤ F/n'^2 :=
      div_le_div₀ hF ha (sq_pos_of_pos hn) (pow_le_pow_right₀ hn₁ h₂)
    have hsum : 0 ≤ n'*q^(n+1)+D*A*q^(n+1) :=
      add_nonneg (mul_nonneg hn.le (pow_nonneg hq.le _)) (mul_nonneg (mul_nonneg hD hA') (pow_nonneg hq.le _))
    calc
      _ ≤ n'*(F/n'^2*q^(n+1)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh (pow_nonneg hq.le _)) hn.le
      _ = F*q^(n+1)/n' := by field_simp
      _ ≤ _ := le_add_of_nonneg_left hsum
  have henv := B.covariance_upper_series h T hT (Or.inl (neg_neg_of_pos hξ)) hp 0
  simp only [cumulant,Pi.zero_apply,pow_zero,prod_const_one,mul_one] at henv
  let g (n : ℕ) := (T.card:ℝ)*(((n+1:ℕ):ℝ)*q^(n+1)+D*A*q^(n+1)+F*q^(n+1)/((n+1:ℕ):ℝ))
  have hg : HasSum g ((T.card:ℝ)*(q/(1-q)^2 + D*A*(q/(1-q)) + F*(-log (1-q)))) := by
    have h₁ := curvature_hasSum (a:=-ξ) (neg_neg_of_pos hξ)
    have h₂ := (hasSum_geometric_of_lt_one hq.le hq₁).mul_left q
    have h₃ := Real.hasSum_pow_div_log_of_abs_lt_one (by rwa [abs_of_pos hq])
    have ht := (h₁.add (h₂.mul_left (D*A))).add (h₃.mul_left F)
    simp only [binaryCurvature] at ht
    unfold g
    convert ht.mul_left (T.card:ℝ) using 1
    · funext n
      simp only [show exp (-ξ) = q from rfl, pow_succ' q n, Nat.cast_add, Nat.cast_one,
        div_eq_mul_inv, mul_assoc]
    · simp only [div_eq_mul_inv]
      rfl
  have hh : ∑' n, B.seriesEnvelope T (-ξ) c U e 0 1 n ≤ ∑' n, g n := by
    apply (B.seriesEnvelope_summable h T (Or.inl (neg_neg_of_pos hξ)) 0 1).tsum_le_tsum _ hg.summable
    intro n
    rw [B.seriesEnvelope_eq]
    simp only [pow_one]
    exact (sum_le_sum (s:=T) (fun I _ => hterm I n)).trans_eq
      (by rw [sum_const,nsmul_eq_mul])
  rw [hg.tsum_eq] at hh
  refine henv.trans (hh.trans ?_)
  have hs := countSeries_estimates hξ hξ₀ hAξ
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  change q/(1-q)^2+D*A*(q/(1-q))+F*(-log (1-q)) ≤ _
  refine (add_le_add (add_le_add hs.1 (mul_le_mul_of_nonneg_left hs.2.1 (mul_nonneg hD hA')))
    (mul_le_mul_of_nonneg_left hs.2.2 hF)).trans_eq ?_
  unfold F D
  ring

end Rectangle
end
end Foulkes.FixedScale.Transition.Box
