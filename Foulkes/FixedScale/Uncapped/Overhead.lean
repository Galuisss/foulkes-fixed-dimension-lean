import Foulkes.FixedScale.Uncapped.Step

open Filter Topology
open scoped BigOperators
open Finset Real

namespace Foulkes.FixedScale.Uncapped

noncomputable section

def volumeFactor (t : ℕ) : ℝ :=
  2*(2 : ℝ)^(t+1)*4^(t+1)+2*((t : ℝ)+2^t)*4^t

/-- The two parts of the logarithmic overhead are a logarithmic
factor and the mass of the geometric box divided by its head width. -/
theorem normalizerOverhead_le {t : ℕ} {v : Fin (t+1) → ℝ} (hv : ∀ i, v i < 0)
    (hhead : ∀ i, v i ≤ v 0) (hsmall : -1 ≤ v 0)
    {τ : ℝ} (hτ : 0 ≤ τ) (hτ' : τ ≤ -(v 0)/4) :
    normalizerOverhead v τ ≤ 3*(t+1 : ℕ)*log (8*Spatial.width v 0)+
      volumeFactor t*(-v 0)*Spatial.volume v := by
  let M := Spatial.width v 0
  let R := Spatial.volume v
  let V (i : Fin (t+1)) := v i/4
  let ℓ := log (8*M)
  let α := -v 0
  have hα : 0 < α := neg_pos.mpr (hv 0)
  have hα' : α ≤ 1 := by unfold α; linarith only [hsmall]
  have hM : 1 ≤ M := Spatial.width_ge hv 0
  have hM₀ : 0 < M := zero_lt_one.trans_le hM
  have hR : 0 ≤ R := zero_le_one.trans (Spatial.volume_ge hv)
  have hℓ : 0 ≤ ℓ := log_nonneg (by linarith only [hM])
  have hMi (i : Fin (t+1)) : Spatial.width v i ≤ M := Spatial.width_anti hv (hhead i)
  have hVi (i : Fin (t+1)) : Spatial.width V i ≤ 4*M :=
    (quarter_width_le hv i).trans (mul_le_mul_of_nonneg_left (hMi i) (by norm_num))
  have hV : ∀ i, V i < 0 := fun i ↦ div_neg_of_neg_of_pos (hv i) (by norm_num)
  have hτM : τ*(4*M) ≤ 2 := by
    have he := Spatial.width_upper hv 0
    change α*(M-1) ≤ 1 at he
    have hh := mul_le_mul_of_nonneg_right hτ' (show 0 ≤ 4*M by positivity)
    change τ*(4*M) ≤ (α/4)*(4*M) at hh
    nlinarith only [hh,he,hα']
  have hτ'₂ : τ ≤ α := by change τ ≤ α/4 at hτ'; linarith only [hτ',hα]
  have hSum : (∑ i : Fin (t+1), Spatial.width V i*log (2*Spatial.width V i)) ≤ ((t+1 : ℕ) : ℝ)*(4*M*ℓ) := by
    calc
      _ ≤ ∑ _i : Fin (t+1), 4*M*ℓ := by
        apply Finset.sum_le_sum
        intro i _
        have hp : (0 : ℝ) < Spatial.width V i := zero_lt_one.trans_le (Spatial.width_ge hV i)
        have hh : log (2*Spatial.width V i) ≤ ℓ := log_le_log (by positivity)
          (by unfold ℓ at *; linarith only [hVi i])
        exact mul_le_mul (hVi i) hh (log_nonneg (by linarith only [Spatial.width_ge hV i])) (by positivity)
      _ = _ := by simp [Finset.sum_const,nsmul_eq_mul]
  have hT₁ : τ*(∑ i : Fin (t+1), Spatial.width V i*log (2*Spatial.width V i)) ≤ 2*(t+1 : ℕ)*ℓ := by
    refine (mul_le_mul_of_nonneg_left hSum hτ).trans ?_
    calc
      _ = ((t+1 : ℕ) : ℝ)*(τ*(4*M))*ℓ := by ring
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hτM (Nat.cast_nonneg (t+1))) hℓ
        linarith only [h]
  have hSumSingle : (∑ i : Fin (t+1), log (4*Spatial.width v i)) ≤ ((t+1 : ℕ) : ℝ)*ℓ := by
    calc
      _ ≤ ∑ _i : Fin (t+1), ℓ := by
        exact Finset.sum_le_sum (fun i _ ↦ log_le_log (by positivity [Spatial.width_ge hv i])
          (by linarith only [hMi i,hM]))
      _ = _ := by simp [Finset.sum_const,nsmul_eq_mul]
  have hT₂ : τ*((2 : ℝ)^(t+1)*Spatial.volume V*2) ≤ (2*(2 : ℝ)^(t+1)*4^(t+1))*α*R := by
    have hVq : Spatial.volume V ≤ 4^(t+1)*R := quarter_volume_le hv
    have hV₀ : 0 ≤ Spatial.volume V := zero_le_one.trans (Spatial.volume_ge hV)
    calc
      _ ≤ α*((2 : ℝ)^(t+1)*(4^(t+1)*R)*2) := by gcongr
      _ = _ := by ring
  let W (i : Fin t) := v i.succ
  have hW (i : Fin t) : W i < 0 := hv _
  have hVol : R = M*Spatial.volume W := by
    unfold R M Spatial.volume W
    rw [Fin.prod_univ_succ]
    rfl
  have hR₁ : Spatial.volume W ≤ α*R := by
    rw [hVol,← mul_assoc]
    exact le_mul_of_one_le_left (zero_le_one.trans (Spatial.volume_ge hW)) (Spatial.width_lower hv 0)
  have hT₃ : 2*((t : ℝ)+2^t)*Spatial.volume (fun i : Fin t ↦ v i.succ/4) ≤
      (2*((t : ℝ)+2^t)*4^t)*α*R := by
    have h := (quarter_volume_le hW).trans (mul_le_mul_of_nonneg_left hR₁ (by positivity : 0 ≤ (4 : ℝ)^t))
    change _ ≤ _
    calc
      _ ≤ 2*((t : ℝ)+2^t)*(4^t*(α*R)) := mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by ring
  unfold normalizerOverhead volumeFactor
  change τ*((∑ i : Fin (t+1), Spatial.width V i*log (2*Spatial.width V i))+
      (2 : ℝ)^(t+1)*Spatial.volume V*2)+(∑ i : Fin (t+1), log (4*Spatial.width v i))+
    2*((t : ℝ)+2^t)*Spatial.volume (fun i : Fin t ↦ v i.succ/4) ≤ _
  rw [mul_add]
  nlinarith only [hT₁,hSumSingle,hT₂,hT₃]

def cutoffLog {r : ℕ} (x : Configuration r) : ℝ := log (8*(x.tailSize+1 : ℕ))

/-- A uniformly polynomial prefactor contributes only a logarithm
to the cutoff loss. -/
theorem cutoffLoss_le {r : ℕ} {x : Configuration r} (j : ℕ)
    {v : Fin (r+2) → ℝ} (hv : ∀ i, v i < 0) (hhead : ∀ i, v i ≤ v 0) (hsmall : -1 ≤ v 0)
    (hW : ∀ i, Spatial.width v i ≤ (x.tailSize+1 : ℕ)) {L : ℝ} :
    cutoffLoss x j v L ≤
      log ((2 : ℝ)^(2*(r+1)+1)*(r+1).factorial*(4^(r+2)+2))+
      (4*(r+2 : ℕ))*cutoffLog x+volumeFactor (r+1)*(-v 0)*Spatial.volume v+2*L := by
  let t := r+1
  let B : ℝ := (x.tailSize+1 : ℕ)
  have hB : 1 ≤ B := by unfold B; exact_mod_cast Nat.succ_pos x.tailSize
  have hB₀ : 0 < B := zero_lt_one.trans_le hB
  have hR : Spatial.volume v ≤ B^(t+1) := by
    unfold Spatial.volume
    rw [show B^(t+1) = ∏ _ : Fin (t+1), B from by simp]
    exact Finset.prod_le_prod₀ (fun i _ ↦ zero_le_one.trans (Spatial.width_ge hv i)) (fun i _ ↦ hW i)
  have htail : x.tail ≤ x.tailSize := by
    rw [Configuration.tailSize,Fin.sum_univ_succ]
    exact Nat.le_add_left _ _
  have hN : ((x.tailSize+x.tail-(j+1) : ℕ) : ℝ) ≤ 2*B := by
    have h : x.tailSize+x.tail-(j+1) ≤ 2*(x.tailSize+1) := by omega
    unfold B
    exact_mod_cast h
  have hN' : ((x.tailSize+x.tail-(j+1) : ℕ) : ℝ) ≤ 2*B^(t+1) :=
    hN.trans (mul_le_mul_of_nonneg_left (by
      simpa only [pow_one] using pow_le_pow_right₀ hB (Nat.succ_le_succ (Nat.zero_le t))) (by norm_num))
  let C := (2 : ℝ)^(2*t+1)*t.factorial*(4^(t+1)+2)
  have hC : 0 < C := by unfold C; positivity
  have hD : 0 < cutoffPrefactor x j v := by
    unfold cutoffPrefactor
    have h := (zero_lt_one : (0 : ℝ) < 1).trans_le (Spatial.volume_ge hv)
    positivity
  have hD' : cutoffPrefactor x j v ≤ C*B^(t+1) := by
    change (2 : ℝ)^(2*t+1)*t.factorial*
      (4^(t+1)*Spatial.volume v+((x.tailSize+x.tail-(j+1) : ℕ) : ℝ)) ≤ _
    unfold C
    nlinarith only [mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hR (by positivity : 0 ≤ (4 : ℝ)^(t+1))) hN')
      (by positivity : 0 ≤ (2 : ℝ)^(2*t+1)*t.factorial)]
  have hLogD := log_le_log hD hD'
  rw [log_mul hC.ne' (pow_pos hB₀ _).ne',log_pow] at hLogD
  have hLogB : log B ≤ cutoffLog x := log_le_log hB₀
    (show B ≤ 8*B by linarith only [hB])
  have hLogM : log (8*Spatial.width v 0) ≤ cutoffLog x := log_le_log
    (by have hh := (zero_lt_one : (0 : ℝ) < 1).trans_le (Spatial.width_ge hv 0); positivity)
    (show 8*Spatial.width v 0 ≤ 8*B by linarith only [hW 0])
  have hO := normalizerOverhead_le hv hhead hsmall (show 0 ≤ -(v 0)/4 by linarith only [hv 0]) le_rfl
  unfold cutoffLoss
  nlinarith only [hO,hLogD,mul_le_mul_of_nonneg_left hLogB (Nat.cast_nonneg (t+1)),
    mul_le_mul_of_nonneg_left hLogM (show (0 : ℝ) ≤ 3*(t+1 : ℕ) by positivity)]

end
end Foulkes.FixedScale.Uncapped
