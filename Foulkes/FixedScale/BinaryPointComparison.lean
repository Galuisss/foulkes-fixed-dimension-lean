import Foulkes.FixedScale.BinaryPrincipalPoints

open scoped BigOperators
open Filter Topology

namespace Foulkes.FixedScale

/-- Uniform saddle bounds on the actual principal groups imply the
asymptotic binary comparison for the actual multiplicities. -/
theorem binary_actual_comparison_eventually_of_points {r : ℕ} (s : CaseSequence r)
    (hn : ∀ n, (s n).Normal)
    (htail : Tendsto (fun n ↦ ((s n).tail : ℝ)/Real.sqrt (s n).m) atTop (𝓝 0))
    {A c B A₀ b₀ : ℝ} (hA : 0 ≤ A) (hc : 0 < c) (hB : 0 ≤ B) (hA₀ : 0 < A₀) (hb₀ : 0 < b₀)
    (hpoints : ∀ᶠ n in atTop, BinaryPrincipalPoints (s n) A c B A₀ b₀) :
    ∀ᶠ n in atTop, (s n).sourceMultiplicity < (s n).targetMultiplicity := by
  obtain ⟨C,hC,hLong⟩ := binaryLongMass_le_of_points B hB
  obtain ⟨D,hD,hShort⟩ := binaryShortMass_le_of_points B A₀ b₀ hB hA₀ hb₀
  let X (n : ℕ) := ((s n).tail : ℝ)/Real.sqrt (s n).m
  let k : ℝ := (r+2 : ℕ)^2*(1+2*(r+1 : ℕ))
  let l (n : ℕ) := ((s n).tail+9)/10
  let εL (n : ℕ) := (A/c)*k*C*X n
  let εS (n : ℕ) := (2*A/c)*k*(((s n).tail : ℝ)^2*D^(s n).tail*X n^(l n))
  have hM (n : ℕ) : 0 < Real.sqrt (s n).m := Real.sqrt_pos.mpr ((s n).normal_m_pos (hn n))
  have hK (n : ℕ) : 0 < (s n).tail := by
    have h := Finset.single_le_sum (f := fun i : Fin (r+1) ↦ (s n).rows i.succ.succ)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ 0)
    have hk : 2 ≤ (s n).rows (0 : Fin (r+1)).succ.succ := by exact_mod_cast (hn n).2.1
    exact (show 0 < (s n).rows (0 : Fin (r+1)).succ.succ by omega).trans_le h
  have hX₀ (n : ℕ) : 0 ≤ X n := by unfold X; positivity
  have hl (n : ℕ) : (s n).tail ≤ 10*l n ∧ 1 ≤ l n := by
    have := hK n
    unfold l
    omega
  have hs : ∀ᶠ n in atTop,
      ((s n).tail : ℝ) ≤ Real.sqrt (s n).m ∧ (s n).b ≤ 2*(s n).a ∧
      Real.sqrt (s n).m ≤ (s n).a ∧ 4*(s n).tail ≤ (s n).a := by
    filter_upwards [(tendsto_order.1 htail).2 (1/4) (by norm_num)] with n hx
    have hh := (div_lt_iff₀ (hM n)).1 hx
    have hKM : ((s n).tail : ℝ) ≤ Real.sqrt (s n).m := by linarith only [hh,hM n]
    have hba := (s n).binary_b_le_twice (hn n) hKM
    have hMa : Real.sqrt (s n).m ≤ (s n).a := by
      apply (Real.sqrt_le_left (s n).a_pos.le).2
      nlinarith only [mul_le_mul_of_nonneg_left hba (s n).a_pos.le, (s n).two_m_le]
    exact ⟨hKM,by exact_mod_cast hba,hMa,by
      exact_mod_cast (show 4*((s n).tail : ℝ) ≤ (s n).a by linarith only [hh,hMa])⟩
  have hp : ∀ᶠ n in atTop, 0 < (s n).binaryPrincipalMass := by
    filter_upwards [hs,hpoints] with n hn' hpoint
    exact binaryPrincipalMass_pos_of_points (hK n) (hn n) (by have := hn'.2.2.2; omega) hc hpoint
  refine binary_actual_comparison_eventually s (εL := εL) (εS := εS)
    (hs.mono fun _ h ↦ by have := h.2.2.2; omega) hp ?_ ?_ ?_ ?_
  · have hCX : Tendsto (fun n ↦ C*X n) atTop (𝓝 0) := by simpa [X] using htail.const_mul C
    filter_upwards [hs,hpoints,hp,(tendsto_order.1 hCX).2 1 zero_lt_one] with n hn' hpoint hmass hx
    let P := (s n).binaryPrincipalMass
    have hbound (i j : ℕ) (hi : i ∈ Finset.range (r+2)) (hj : j ∈ Finset.range (r+2)) :
        (if 0 < i+j then (s n).binaryLongMass i j abs else 0) ≤
          (A/c)*(1+2*(r+1 : ℕ))*C*X n*P := by
      by_cases hij : 0 < i+j
      · rw [ite_eq_left hij]
        have hh := hLong (i := i) (j := j) (hK n) hn'.2.2.2 (hn n) hn'.2.1 hn'.2.2.1 hA hc hpoint
        rw [mul_div_assoc] at hh
        refine hh.trans ?_
        have hdeg : (i+j : ℕ) ≤ 2*(r+1) := by
          have := Finset.mem_range.mp hi
          have := Finset.mem_range.mp hj
          omega
        have hdeg' : ((i+j : ℕ) : ℝ) ≤ 2*(r+1 : ℕ) := by exact_mod_cast hdeg
        have hh' : (C*X n)^(i+j) ≤ C*X n := by
          simpa only [pow_one] using pow_le_pow_of_le_one (mul_nonneg hC.le (hX₀ n)) hx.le
            (show 1 ≤ i+j by omega)
        change (A/c)*(1+(i+j : ℕ))*(C*X n)^(i+j)*P ≤ _
        rw [mul_assoc ((A/c)*(1+2*(r+1 : ℕ))) C]
        gcongr
      · rw [ite_eq_right hij]
        positivity
    calc
      _ ≤ ∑ _i ∈ Finset.range (r+2), ∑ _j ∈ Finset.range (r+2),
          (A/c)*(1+2*(r+1 : ℕ))*C*X n*P :=
        Finset.sum_le_sum (fun i hi ↦ Finset.sum_le_sum (fun j hj ↦ hbound i j hi hj))
      _ = εL n*P := by simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]; unfold εL k; ring
  · filter_upwards [hs,hpoints,hp] with n hn' hpoint hmass
    let P := (s n).binaryPrincipalMass
    let L := ((s n).tail : ℝ)^2*D^(s n).tail*X n^(l n)
    have hbound (i j : ℕ) (hi : i ∈ Finset.range (r+2)) (hj : j ∈ Finset.range (r+2)) :
        (s n).binaryShortMass i j abs ≤ (2*A/c)*(1+2*(r+1 : ℕ))*L*P := by
      have hh := hShort (i := i) (j := j) (hK n) hn'.2.2.2 (hn n) hn'.2.1 hn'.2.2.1 hn'.1 hA hc hpoint
      have hdeg : (i+j : ℕ) ≤ 2*(r+1) := by
        have := Finset.mem_range.mp hi
        have := Finset.mem_range.mp hj
        omega
      have hdeg' : ((i+j : ℕ) : ℝ) ≤ 2*(r+1 : ℕ) := by exact_mod_cast hdeg
      refine hh.trans ?_
      have hs : 0 ≤ L := by unfold L; positivity
      calc
        _ = (2*A/c)*(1+(i+j : ℕ))*L*P := by unfold L X l P; ring
        _ ≤ _ := by gcongr
    calc
      _ ≤ ∑ _i ∈ Finset.range (r+2), ∑ _j ∈ Finset.range (r+2), (2*A/c)*(1+2*(r+1 : ℕ))*L*P :=
        Finset.sum_le_sum (fun i hi ↦ Finset.sum_le_sum (fun j hj ↦ hbound i j hi hj))
      _ = εS n*P := by simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]; unfold εS k L; ring
  · simpa only [εL,mul_zero] using htail.const_mul ((A/c)*k*C)
  · simpa only [εS,mul_zero] using (binary_short_cost_tendsto_zero hD.le (Eventually.of_forall hX₀)
      htail (Eventually.of_forall hl)).const_mul ((2*A/c)*k)

end Foulkes.FixedScale
