import Foulkes.FixedScale.Spatial.Series
import Foulkes.FixedScale.Spatial.Saddle

namespace Foulkes.FixedScale.Spatial
open Finset Real Filter Topology
noncomputable section
variable {k d : ℕ} {v : Fin k → ℝ} {u : ℝ}

def mean (S : Finset (Atom k d)) (u : ℝ) (v : Fin k → ℝ) :=
  ∑ α ∈ S, binaryDensity (logAt α u v)

def harmonic (v : Fin k → ℝ) (h : ℕ) (i : Fin k) :=
  exp (v i)^(h+1)/(1-exp (v i)^(h+1))

theorem harmonic_nonneg (hv : ∀ i, v i < 0) (h : ℕ) (i : Fin k) : 0 ≤ harmonic v h i :=
  div_nonneg (by positivity) (sub_nonneg.mpr
    (pow_le_one₀ (exp_pos _).le (exp_le_one_iff.mpr (hv _).le)))

theorem harmonic_le (hv : ∀ i, v i < 0) (h : ℕ) (i : Fin k) :
    harmonic v h i * ((h:ℝ)+1) ≤ width v i := by
  have hu := geom_ratio (exp_pos _) (exp_lt_one_iff.mpr (hv i)) h
  exact ((le_div_iff₀ (by positivity)).mp hu).trans (mul_le_of_le_one_right
    (zero_le_one.trans (width_ge hv i)) (pow_le_one₀ (sqrt_nonneg _)
      (by simpa using sqrt_le_sqrt (exp_le_one_iff.mpr (hv i).le))))

theorem harmonic_sum (hv : ∀ i, v i < 0) (m : ℕ) (i : Fin k) :
    ∑ h ∈ range m, harmonic v h i ≤ width v i * log (2*width v i) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sqrt_sum (exp_pos _).le
    (exp_lt_one_iff.mpr (hv i)) m) (zero_le_one.trans (width_ge hv i)))
  rw [mul_sum]
  apply sum_le_sum
  intro h _
  rw [← mul_div_assoc]
  exact geom_ratio (exp_pos _) (exp_lt_one_iff.mpr (hv i)) _

theorem power_box {S : Finset (Atom k d)} (hs : NonemptyParts S)
    (hv : ∀ i, v i < 0) (h : ℕ) :
    ∑ α ∈ S, exp (logAt α u v)^(h+1) ≤
      exp u^(h+1) * ((∏ i, (1+harmonic v h i)) - 1) := by
  let y := fun i => exp (v i)^(h+1)
  let F := fun α : Atom k d => ∏ i, (y i)^(part α i)
  let e : Atom k d := Foulkes.FixedScale.pureColor d 0
  have hz (i) : part e i = 0 := by simp [part,e,pureColor]
  have he : e ∉ S := by
    intro hm
    have := hs e hm
    simp [hz] at this
  have hu : ∑ α ∈ S, F α ≤ (∏ i, (1+harmonic v h i))-1 := by
    have ht := box_sum (insert e S) (fun i j => y i ^ j) (by intros; unfold y; positivity)
    rw [sum_insert he] at ht
    have he' : ∏ i, (y i)^(part e i) = 1 := by simp [hz]
    rw [he',add_comm] at ht
    refine le_sub_iff_add_le.mpr (ht.trans ?_)
    apply prod_le_prod₀ (by intros; exact sum_nonneg fun _ _ => by unfold y;positivity)
    intro i _
    have hl : y i < 1 := pow_lt_one₀ (exp_pos _).le (exp_lt_one_iff.mpr (hv i)) (Nat.succ_ne_zero _)
    have hg := hasSum_geometric_of_lt_one (show 0 ≤ y i by unfold y;positivity) hl
    refine (hg.summable.sum_le_tsum _ (fun _ _ => by unfold y;positivity)).trans
      (hg.tsum_eq.trans_le ?_)
    change (1-y i)⁻¹ ≤ 1+y i/(1-y i)
    field_simp [sub_pos.mpr hl];linarith
  simp_rw [logAt_exp]
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left hu (by positivity)

theorem power_bound {S : Finset (Atom k d)} (hs : NonemptyParts S)
    (hu : u ≤ 0) (hv : ∀ i, v i < 0) (h : ℕ) :
    ∑ α ∈ S, exp (logAt α u v)^(h+1) ≤ exp u *
      ((∑ i, harmonic v h i) + (2:ℝ)^k * volume v * (1/((h:ℝ)+1)^2)) := by
  have hh := product_linear univ _ _ (show 1 ≤ (h:ℝ)+1 by simp)
    (harmonic_nonneg hv h) (harmonic_le hv h)
  have he : ∏ i,(1+width v i) ≤ (2:ℝ)^k*volume v := by
    have ht := prod_le_prod₀ (s:=univ) (fun i _ =>
      add_nonneg zero_le_one (zero_le_one.trans (width_ge hv i)))
      (fun i _ => by linarith only [width_ge hv i] : ∀ i ∈ univ, 1+width v i ≤ 2*width v i)
    simpa only [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,volume] using ht
  refine (power_box (u:=u) hs hv h).trans ?_
  refine mul_le_mul (pow_le_of_le_one (exp_pos _).le (exp_le_one_iff.mpr hu)
    (Nat.succ_ne_zero _)) (hh.trans ?_) (sub_nonneg.mpr (one_le_prod₀ fun i _ =>
      le_add_of_nonneg_right (harmonic_nonneg hv _ _))) (exp_pos _).le
  rw [← mul_div_assoc,mul_one]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right he (sq_nonneg _))

theorem mean_upper {S : Finset (Atom k d)} (hs : NonemptyParts S)
    (hu : u ≤ 0) (hv : ∀ i, v i < 0) :
    mean S u v ≤ exp u * ((∑ i,width v i * log (2*width v i)) + 2^k*volume v*2) := by
  let f (α : Atom k d) (h : ℕ) := exp (logAt α u v)^(h+1)
  have he : HasSum (fun h => ∑ α ∈ S, f α h) (mean S u v) :=
    hasSum_sum fun _ hα => density_series (logAt_neg hu hv (hs _ hα))
  apply le_of_tendsto he.tendsto_sum_nat
  apply Eventually.of_forall
  intro m
  have ht := sum_le_sum (s:=range m) fun h _ => power_bound hs hu hv h
  rw [← mul_sum,sum_add_distrib,← mul_sum,sum_comm (s:=range m) (t:=univ)
    (f:=fun h i => harmonic v h i)] at ht
  exact ht.trans (mul_le_mul_of_nonneg_left
    (add_le_add (sum_le_sum fun i _ => harmonic_sum hv m i)
      (mul_le_mul_of_nonneg_left (sum_inv_shift_sq m)
        (mul_nonneg (by positivity) (zero_le_one.trans (volume_ge hv))))) (exp_pos _).le)

end
end Foulkes.FixedScale.Spatial
