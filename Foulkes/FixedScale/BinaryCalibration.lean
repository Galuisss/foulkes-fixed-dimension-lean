import Foulkes.FixedScale.BinarySubset

namespace Foulkes.FixedScale

open Set

private theorem odds_le_odds {w z : ℝ} (hw : 0 ≤ w) (hz : 0 ≤ z) (h : w ≤ z) :
    w / (1+w) ≤ z / (1+z) := by
  apply (div_le_div_iff₀ (by positivity : 0 < 1+w) (by positivity : 0 < 1+z)).2
  nlinarith only [h]

private theorem odds_lt_odds {w z : ℝ} (hw : 0 ≤ w) (hz : 0 ≤ z) (h : w < z) :
    w / (1+w) < z / (1+z) := by
  apply (div_lt_div_iff₀ (by positivity : 0 < 1+w) (by positivity : 0 < 1+z)).2
  nlinarith only [h]

/-- The geometric Bernoulli family has a unique positive tilt multiplier
at every interior mean count. -/
theorem existsUnique_geometricProbability_mean {q : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1)
    {N n : ℕ} (hn₀ : 0 < n) (hnN : n < N) :
    ∃! a : ℝ, 0 < a ∧ (∑ j ∈ Finset.range N, geometricProbability a q j) = (n : ℝ) := by
  let f (a : ℝ) := ∑ j ∈ Finset.range N, geometricProbability a q j
  let B := ((N : ℝ)+1)/q^N
  have hB : 0 < B := by dsimp [B]; positivity
  have hcont : ContinuousOn f (Icc 0 B) := by
    refine continuousOn_finsetSum _ fun j _ ↦ ?_
    apply ContinuousOn.div
    · exact (continuous_id.mul continuous_const).continuousOn
    · exact (continuous_const.add (continuous_id.mul continuous_const)).continuousOn
    · intro a ha
      have ha₀ := ha.1
      exact ne_of_gt (by positivity)
  have hfzero : f 0 = 0 := by simp [f, geometricProbability]
  have hhigh : (n : ℝ) ≤ f B := by
    have hterm (j : ℕ) (hj : j ∈ Finset.range N) :
        ((N : ℝ)+1)/((N : ℝ)+2) ≤ geometricProbability B q j := by
      have hpow := pow_le_pow_of_le_one hq.le hq₁ (Finset.mem_range.mp hj).le
      have hpw : (N : ℝ)+1 ≤ B*q^j := by
        dsimp [B]
        rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hq _)]
        gcongr
      simpa only [geometricProbability, show (1 : ℝ) + ((N : ℝ)+1) = (N : ℝ)+2 by ring] using
        (odds_le_odds (by positivity : 0 ≤ (N : ℝ)+1) (by positivity : 0 ≤ B*q^j) hpw)
    have hsum := Finset.sum_le_sum (fun j hj ↦ hterm j hj)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
    apply le_trans _ hsum
    rw [← mul_div_assoc, le_div_iff₀ (by positivity : 0 < (N : ℝ)+2)]
    have hdiff : (n : ℝ)+1 ≤ N := by exact_mod_cast hnN
    nlinarith only [mul_nonneg (show 0 ≤ (N : ℝ)+2 by positivity) (sub_nonneg.mpr hdiff)]
  obtain ⟨a, ha, hav⟩ := intermediate_value_Icc hB.le hcont
    (show (n : ℝ) ∈ Icc (f 0) (f B) from ⟨by rw [hfzero]; positivity, hhigh⟩)
  have ha₀ : 0 < a := by
    apply lt_of_le_of_ne ha.1
    intro he
    rw [← he, hfzero] at hav
    exact (by exact_mod_cast hn₀.ne' : (n : ℝ) ≠ 0) hav.symm
  have hmono : StrictMonoOn f (Ici 0) := by
    intro x hx y hy hxy
    refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨0, Finset.mem_range.mpr (hn₀.trans hnN), ?_⟩
    · exact odds_le_odds (mul_nonneg hx (pow_nonneg hq.le _))
        (mul_nonneg hy (pow_nonneg hq.le _)) (mul_le_mul_of_nonneg_right hxy.le (pow_nonneg hq.le _))
    · exact odds_lt_odds (mul_nonneg hx (pow_nonneg hq.le _))
        (mul_nonneg hy (pow_nonneg hq.le _)) (mul_lt_mul_of_pos_right hxy (pow_pos hq _))
  exact ⟨a, ⟨ha₀, hav⟩, fun b hb ↦ hmono.injOn hb.1.le ha₀.le (hb.2.trans hav.symm)⟩

/-- A balanced mean and a bounded change in odds over (L) sites
supply a consecutive block with probabilities in a common compact
subinterval of ((0,1)). -/
theorem exists_geometricProbability_block {a q δ c : ℝ} (ha : 0 < a)
    (hq : 0 < q) (hq₁ : q ≤ 1) (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hc : 0 < c) {N L : ℕ} (hL : 0 < L) (hLN : L ≤ N) (hqL : c ≤ q^L)
    (hmean₀ : δ*N ≤ ∑ j ∈ Finset.range N, geometricProbability a q j)
    (hmean₁ : (∑ j ∈ Finset.range N, geometricProbability a q j) ≤ (1-δ)*N) :
    ∃ off : ℕ, off+L ≤ N ∧ ∀ j ∈ Finset.Ico off (off+L),
      (δ*c^2)/(1+δ*c^2) ≤ geometricProbability a q j ∧
        geometricProbability a q j ≤ 1-(δ*c^2)/(1+δ*c^2) := by
  let w (j : ℕ) := a*q^j
  have hw (j : ℕ) : 0 < w j := mul_pos ha (pow_pos hq _)
  have hanti : Antitone w := fun i j hij ↦
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq.le hq₁ hij) ha.le
  have hN₀ : 0 < (N : ℝ) := by exact_mod_cast hL.trans_le hLN
  have hc₁ : c ≤ 1 := hqL.trans (pow_le_one₀ hq.le hq₁)
  have hw₀ : δ ≤ w 0 := by
    have hs : (∑ j ∈ Finset.range N, geometricProbability a q j) ≤ (N : ℝ) * w 0 := by
      calc
        _ ≤ ∑ _ ∈ Finset.range N, w 0 := by
          refine Finset.sum_le_sum fun j _ ↦ le_trans ?_ (hanti (Nat.zero_le j))
          apply (div_le_iff₀ (by have := hw j; positivity : 0 < 1+w j)).2
          nlinarith only [sq_nonneg (w j)]
        _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact le_of_mul_le_mul_right (by simpa only [mul_comm (N : ℝ)] using hmean₀.trans hs) hN₀
  have hwlast : w (N-1) ≤ 1/δ := by
    by_contra! hlast
    have hprob : 1-δ < w (N-1)/(1+w (N-1)) := by
      apply (lt_div_iff₀ (by have := hw (N-1); positivity : 0 < 1+w (N-1))).2
      have h := (div_lt_iff₀ hδ).1 hlast
      nlinarith only [h,hδ]
    have hterm (j : ℕ) (hj : j ∈ Finset.range N) : 1-δ < geometricProbability a q j :=
      hprob.trans_le (odds_le_odds (hw _).le (hw _).le (hanti (by
        have := Finset.mem_range.mp hj
        omega)))
    have hsum : (∑ _ ∈ Finset.range N, (1-δ)) <
        ∑ j ∈ Finset.range N, geometricProbability a q j :=
      Finset.sum_lt_sum (fun j hj ↦ (hterm j hj).le)
        ⟨0, Finset.mem_range.mpr (hL.trans_le hLN), hterm 0 (Finset.mem_range.mpr (hL.trans_le hLN))⟩
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm (N : ℝ)] at hsum
    exact (not_lt_of_ge hmean₁) hsum
  have hwstep (j : ℕ) : w (j+1) = q*w j := by simp only [w, pow_succ]; ring
  have hcq : c ≤ q := hqL.trans (by simpa using pow_le_pow_of_le_one hq.le hq₁ hL)
  have hseed : ∃ s < N, δ*c ≤ w s ∧ w s ≤ 1/δ := by
    let P (s : ℕ) := s < N ∧ w s ≤ 1/δ
    have (s : ℕ) : Decidable (P s) := Classical.propDecidable _
    have hex : ∃ s, P s := ⟨N-1, by have := hL.trans_le hLN; omega, hwlast⟩
    let s := Nat.find hex
    have hs : P s := Nat.find_spec hex
    refine ⟨s, hs.1, ?_, hs.2⟩
    by_cases hs₀ : s = 0
    · exact (mul_le_of_le_one_right hδ.le hc₁).trans (by simpa only [hs₀] using hw₀)
    have hpred : 1/δ < w (s-1) := by
      by_contra! h
      exact Nat.find_min hex (show s-1 < s by omega) ⟨by have := hs.1; omega, h⟩
    have hpred₁ : 1 ≤ w (s-1) := by
      apply le_trans _ hpred.le
      exact (le_div_iff₀ hδ).2 (by simpa using hδ₁)
    calc
      δ*c ≤ c := mul_le_of_le_one_left hc.le hδ₁
      _ ≤ q := hcq
      _ ≤ q*w (s-1) := le_mul_of_one_le_right hq.le hpred₁
      _ = w s := by rw [← hwstep, show s-1+1=s by omega]
  obtain ⟨s, hsN, hs₀, hs₁⟩ := hseed
  let off := min s (N-L)
  have hoff : off+L ≤ N := by have := min_le_right s (N-L); omega
  have hslo : off ≤ s := min_le_left _ _
  have hshi : s < off+L := by
    dsimp [off]
    rw [min_def]
    split <;> omega
  refine ⟨off, hoff, fun j hj ↦ ?_⟩
  obtain ⟨hjlo, hjhi⟩ := Finset.mem_Ico.mp hj
  have hmul (k : ℕ) : w (k+L) = q^L*w k := by simp only [w, pow_add]; ring
  have hj₀ : δ*c^2 ≤ w j := by
    calc
      _ = c*(δ*c) := by ring
      _ ≤ q^L*w s := mul_le_mul hqL hs₀ (mul_nonneg hδ.le hc.le) (pow_nonneg hq.le _)
      _ = w (s+L) := (hmul s).symm
      _ ≤ _ := hanti (by omega)
  have hj₁ : (δ*c^2)*w j ≤ 1 := by
    have he : c*w j ≤ w s := by
      calc
        _ ≤ q^L*w j := mul_le_mul_of_nonneg_right hqL (hw _).le
        _ = w (j+L) := (hmul j).symm
        _ ≤ _ := hanti (by omega)
    have he' : δ*(c*w j) ≤ 1 := by
      have h := mul_le_mul_of_nonneg_left (he.trans hs₁) hδ.le
      rwa [mul_one_div_cancel hδ.ne'] at h
    calc
      _ = c*(δ*(c*w j)) := by ring
      _ ≤ c*1 := mul_le_mul_of_nonneg_left he' hc.le
      _ ≤ _ := by simpa only [mul_one] using hc₁
  constructor
  · exact odds_le_odds (by positivity) (hw _).le hj₀
  · change w j/(1+w j) ≤ 1-(δ*c^2)/(1+δ*c^2)
    rw [le_sub_iff_add_le]
    have hk : 0 < 1+δ*c^2 := by positivity
    have hwj : 0 < 1+w j := by have := hw j; positivity
    apply (le_of_mul_le_mul_right ?_ (mul_pos hwj hk))
    field_simp
    nlinarith only [hj₁]

end Foulkes.FixedScale
