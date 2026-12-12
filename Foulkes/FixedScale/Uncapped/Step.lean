import Foulkes.FixedScale.Uncapped.Pressure

open scoped BigOperators Classical
open Finset Real Foulkes.Finite

namespace Foulkes.FixedScale.Uncapped

open Parts

noncomputable section

/-- The actual loads used for the extra two-strip coefficient, with
the usual unit shift in each spatial coordinate. -/
def extraLoads {r : ℕ} (x : Configuration r) (j : ℕ) (η : Fin (r+1) → ℕ) : Fin (r+2) → ℝ :=
  Fin.cons ((x.second-(j+1)+2 : ℕ) : ℝ)
    (fun i ↦ ((η i+weightStaircase (r+1) i+1 : ℕ) : ℝ))

def extraExponent {r : ℕ} (x : Configuration r) (j : ℕ) (η : Fin (r+1) → ℕ) (v : Fin (r+2) → ℝ) : ℝ :=
  Spatial.pressure (Spatial.parts (r+2) x.tailSize 2) 0 v-∑ i, v i*extraLoads x j η i

def cutoffPrefactor {r : ℕ} (x : Configuration r) (j : ℕ) (v : Fin (r+2) → ℝ) : ℝ :=
  (2 : ℝ)^(2*(r+1)+1)*(r+1).factorial*
    (4^(r+2)*Spatial.volume v+((x.tailSize+x.tail-(j+1) : ℕ) : ℝ))

def cutoffLoss {r : ℕ} (x : Configuration r) (j : ℕ) (v : Fin (r+2) → ℝ) (L : ℝ) : ℝ :=
  log (cutoffPrefactor x j v)+normalizerOverhead v (-(v 0)/4)+2*L

def cutoffSaving {r : ℕ} (x : Configuration r) (v : Fin (r+2) → ℝ) : ℝ := (-(v 0)/4)*x.a

private def readLog {r : ℕ} (x : Configuration r) (j : ℕ) (v : Fin (r+2) → ℝ) : ℝ :=
  let δ := weightStaircase (r+1)
  let ν : Fin (r+1) → ℕ := fun i ↦ x.rows i.succ.succ
  let d := x.second-(j+1)
  v 0*((d : ℝ)-(∑ i, δ i : ℕ))+∑ i, ((ν i+δ i : ℕ) : ℝ)*v i.succ

private theorem shifted_read_weight_eq_exp {r : ℕ} (x : Configuration r) (j : ℕ) (hj : j < x.second)
    (v : Fin (r+2) → ℝ) :
    let e := shiftedReadExponent (j+1) (fun i ↦ x.rows i.succ)
    (∏ i, readRadii v i^e i) = exp (readLog x j v) := by
  intro e
  let t := r+1
  let ν : Fin t → ℕ := fun i ↦ x.rows i.succ.succ
  let δ := weightStaircase t
  have hs : x.tailSize = x.second+x.tail := by
    rw [Configuration.tailSize,Fin.sum_univ_succ,Configuration.tail]
  have he : e 0 = x.second-(j+1)+x.tail := by
    change x.tailSize-(j+1) = _
    omega
  have he' (i : Fin t) : e i.succ = ν i+δ i := rfl
  rw [Fin.prod_univ_succ,he]
  simp_rw [he',readRadii,Fin.cons_zero,Fin.cons_succ,← exp_nat_mul,← exp_sum,← exp_add]
  congr 1
  change ((x.second-(j+1)+x.tail : ℕ) : ℝ)*v 0+
      ∑ i : Fin t, ((ν i+δ i : ℕ) : ℝ)*(v i.succ-v 0) =
    v 0*(((x.second-(j+1) : ℕ) : ℝ)-((∑ i, δ i : ℕ) : ℝ))+
      ∑ i : Fin t, ((ν i+δ i : ℕ) : ℝ)*v i.succ
  simp_rw [Nat.cast_add,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul]
  have hS : (∑ i : Fin t, (ν i : ℝ)) = x.tail := by
    exact_mod_cast (show (∑ i : Fin t, ν i) = x.tail from rfl)
  have hS' : (∑ i : Fin t, (δ i : ℝ)) = ((∑ i : Fin t, δ i : ℕ) : ℝ) := by
    rw [Nat.cast_sum]
  rw [Finset.sum_add_distrib (f := fun i : Fin t ↦ (ν i : ℝ)) (g := fun i : Fin t ↦ (δ i : ℝ))]
  rw [hS,hS']
  ring

private theorem extra_load_log_le_read {r : ℕ} (x : Configuration r) (j : ℕ)
    {η : Fin (r+1) → ℕ} (hη : Horizontal (fun i ↦ x.rows i.succ.succ) η 2)
    {v : Fin (r+2) → ℝ} (hv : ∀ i, v i < 0) {L : ℝ} (hL : ∀ i, -v i ≤ L) :
    (∑ i, v i*extraLoads x j η i)-readLog x j v ≤ 2*L := by
  let t := r+1
  let ν : Fin t → ℕ := fun i ↦ x.rows i.succ.succ
  let δ := weightStaircase t
  let d := x.second-(j+1)
  let e (i : Fin t) := ν i-η i
  have he (i : Fin t) : η i+e i = ν i := Nat.add_sub_of_le (hη.below i)
  have heS : (∑ i, e i) = 2 := by
    have h : (∑ i : Fin t, (η i+e i)) = ∑ i : Fin t, ν i :=
      Finset.sum_congr rfl (fun i _ ↦ he i)
    rw [Finset.sum_add_distrib] at h
    have hs := hη.size
    change (∑ i, η i)+2 = (∑ i, ν i) at hs
    exact Nat.add_left_cancel (h.trans hs.symm)
  have hE (i : Fin t) : (η i : ℝ)+(e i : ℝ) = ν i := by exact_mod_cast he i
  have hE' : ∑ i : Fin t, (e i : ℝ) = 2 := by exact_mod_cast heS
  have hSum : (∑ i : Fin t, (e i : ℝ)*(-v i.succ)) ≤ 2*L := by
    refine (Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) ↦
      mul_le_mul_of_nonneg_left (hL i.succ) (Nat.cast_nonneg (e i)))).trans_eq ?_
    rw [← Finset.sum_mul,hE']
  have hδ : 0 ≤ ((∑ i : Fin t, δ i : ℕ) : ℝ) := Nat.cast_nonneg _
  have hV : (∑ i : Fin t, v i.succ) ≤ 0 := Finset.sum_nonpos (fun i _ ↦ (hv i.succ).le)
  have hterm (i : Fin t) : v i.succ*((η i+δ i+1 : ℕ) : ℝ) =
      ((ν i+δ i : ℕ) : ℝ)*v i.succ+(e i : ℝ)*(-v i.succ)+v i.succ := by
    push_cast
    nlinarith only [congrArg (fun y : ℝ ↦ y*v i.succ) (hE i)]
  rw [Fin.sum_univ_succ]
  change v 0*((d+2 : ℕ) : ℝ)+(∑ i : Fin t, v i.succ*((η i+δ i+1 : ℕ) : ℝ))-readLog x j v ≤ _
  simp_rw [hterm,Finset.sum_add_distrib]
  change v 0*((d+2 : ℕ) : ℝ)+_-(v 0*((d : ℝ)-((∑ i : Fin t, δ i : ℕ) : ℝ))+_) ≤ _
  push_cast only [Nat.cast_add,Nat.cast_ofNat]
  nlinarith only [hSum,hV,mul_nonpos_of_nonpos_of_nonneg (hv 0).le hδ,hv 0]

/-- Count and size cutoff errors measured in the units of the actual
extra-term saddle. -/
theorem extra_cutoff_le {r : ℕ} (x : Configuration r) (j : ℕ) (hj : x.a ≤ j) (hj' : j < x.second)
    {η : Fin (r+1) → ℕ} (hη : Horizontal (fun i ↦ x.rows i.succ.succ) η 2)
    {v : Fin (r+2) → ℝ} (hv : ∀ i, v i < 0) (hhead : ∀ i, v i ≤ v 0)
    (hsep : ∀ i : Fin (r+1), v i.succ ≤ 2*v 0) {L : ℝ} (hL : ∀ i, -v i ≤ L) :
    commonTerm x j+shiftTerm x (x.second-(j+1)+1) η-targetLayers x j ≤
      exp (extraExponent x j η v+cutoffLoss x j v L-cutoffSaving x v) := by
  let t := r+1
  let B := x.tailSize
  let N := B+x.tail
  let τ := -(v 0)/4
  let P₀ := Spatial.pressure (Spatial.parts (t+1) B 2) 0 v
  let O := normalizerOverhead v τ
  let D := cutoffPrefactor x j v
  let W := readLog x j v
  have ha₂ := x.a_ge_two
  have ha : 0 < x.a := by omega
  have hs : B = x.second+x.tail := by
    unfold B
    rw [Configuration.tailSize,Fin.sum_univ_succ,Configuration.tail]
  have hB : 0 < B := by omega
  have hB₂ : 2 ≤ B := by omega
  have hab : x.a ≤ B := by omega
  have hτ : 0 ≤ τ := div_nonneg (neg_nonneg.mpr (hv 0).le) (by norm_num)
  have hC := uncapped_sub_target_weighted_abs_le x j hj hj'
    (fun i ↦ (readRadii_pos v i).le) (readRadii_le_one (hv 0).le hhead)
    (by simpa only [exp_zero] using exp_le_exp.mpr hτ)
    (countNormalizer_converges ha hv hhead hsep le_rfl) (fun m ↦ by
      simpa only [exp_zero,one_mul] using countNormalizer_converges hB hv hhead hsep hτ m)
  dsimp only at hC
  rw [shifted_read_weight_eq_exp x j hj' v] at hC
  have hCount := countNormalizer_le_spatial ha₂ hab hv hhead hsep hτ le_rfl
  have hSize := countNormalizer_le_spatial hB₂ (le_rfl : B ≤ B) hv hhead hsep (le_rfl : (0 : ℝ) ≤ 0) hτ
  have hSize' : countNormalizer t B (readRadii v) 1 ≤ exp (P₀+O) := by
    refine (by simpa only [exp_zero] using hSize : _ ≤ exp (P₀+normalizerOverhead v 0)).trans ?_
    have hW₀ (i : Fin (t+1)) : 1 ≤ Spatial.width (fun j ↦ v j/4) i :=
      Spatial.width_ge (fun j ↦ div_neg_of_neg_of_pos (hv j) (by norm_num)) i
    have hW₁ : 0 ≤ Spatial.volume (fun j ↦ v j/4) :=
      zero_le_one.trans (Spatial.volume_ge (fun j ↦ div_neg_of_neg_of_pos (hv j) (by norm_num)))
    have hSummand : 0 ≤ (∑ i : Fin (t+1), Spatial.width (fun j ↦ v j/4) i*
        log (2*Spatial.width (fun j ↦ v j/4) i)) := Finset.sum_nonneg (fun i _ ↦
      mul_nonneg (zero_le_one.trans (hW₀ i)) (log_nonneg (by linarith only [hW₀ i])))
    have hPos : 0 ≤ τ*((∑ i : Fin (t+1), Spatial.width (fun j ↦ v j/4) i*
        log (2*Spatial.width (fun j ↦ v j/4) i))+(2 : ℝ)^(t+1)*Spatial.volume (fun j ↦ v j/4)*2) :=
      mul_nonneg hτ (add_nonneg hSummand (by positivity))
    have hp : normalizerOverhead v 0 ≤ normalizerOverhead v τ := by
      simp only [normalizerOverhead,zero_mul,zero_add]
      exact add_le_add (le_add_of_nonneg_left hPos) le_rfl
    exact exp_le_exp.mpr (add_le_add le_rfl hp)
  have hOver := oversizedSum_spatial_le (B := B) (show 1 ≤ x.a by omega) hv hhead
  have hSaving : ((exp τ)^(j+2))⁻¹ ≤ exp (v 0*x.a/4) := by
    rw [← exp_nat_mul,← exp_neg]
    apply exp_le_exp.mpr
    have hj₀ : (x.a : ℝ) ≤ (j+2 : ℕ) := by exact_mod_cast (show x.a ≤ j+2 by omega)
    have hh := mul_le_mul_of_nonneg_right hj₀ hτ
    unfold τ at *
    nlinarith only [hh]
  have hVol : 0 ≤ Spatial.volume v := zero_le_one.trans (Spatial.volume_ge hv)
  have hNormSize : 0 ≤ countNormalizer t B (readRadii v) 1 := by
    unfold countNormalizer
    simp only [one_mul]
    exact Finset.prod_nonneg (fun m _ ↦ inv_nonneg.mpr (sub_nonneg.mpr
      (by simpa only [exp_zero,one_mul] using (countNormalizer_converges hB hv hhead hsep hτ m).le)))
  have hOver₀ : 0 ≤ oversizedSum t x.a B (readRadii v) :=
    Finset.sum_nonneg (fun m _ ↦ shiftedValue_nonneg (fun i ↦ (readRadii_pos v i).le) m.val.val.val)
  have hNormCount : 0 ≤ countNormalizer t x.a (readRadii v) (exp τ) :=
    Finset.prod_nonneg (fun m _ ↦ inv_nonneg.mpr
      (sub_nonneg.mpr (countNormalizer_converges ha hv hhead hsep le_rfl m).le))
  have hS : countNormalizer t B (readRadii v) 1*oversizedSum t x.a B (readRadii v) ≤
      exp (P₀+O)*(exp (v 0*x.a/4)*4^(t+1)*Spatial.volume v) :=
    mul_le_mul hSize' hOver hOver₀ (exp_pos _).le
  have hCount' : ((N-(j+1) : ℕ) : ℝ)/(exp τ)^(j+2)*countNormalizer t x.a (readRadii v) (exp τ) ≤
      ((N-(j+1) : ℕ) : ℝ)*exp (v 0*x.a/4)*exp (P₀+O) := by
    rw [div_eq_mul_inv]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hSaving (Nat.cast_nonneg _)) hCount hNormCount (by positivity)
  have hBound : |uncappedTerm x j-targetLayers x j| * exp W ≤ D*exp (P₀+O+v 0*x.a/4) := by
    refine hC.trans ?_
    refine (mul_le_mul_of_nonneg_left (add_le_add hS hCount') (by positivity)).trans_eq ?_
    unfold D cutoffPrefactor t N B
    simp only [exp_add]
    ring
  have hD : 0 < D := by
    unfold D cutoffPrefactor
    have h := Spatial.volume_ge hv
    positivity
  have hCut := (le_div_iff₀ (exp_pos W)).2 hBound
  have hCoeff := common_add_extra_le_uncapped x j hj' hη
  have hToAbs : commonTerm x j+shiftTerm x (x.second-(j+1)+1) η-targetLayers x j ≤
      |uncappedTerm x j-targetLayers x j| := (sub_le_sub_right hCoeff _).trans (le_abs_self _)
  calc
    _ ≤ D*exp (P₀+O+v 0*x.a/4)/exp W := hToAbs.trans hCut
    _ = exp (log D+P₀+O+v 0*x.a/4-W) := by
      rw [show log D+P₀+O+v 0*x.a/4-W = log D+(P₀+O+v 0*x.a/4)-W by ring,
        exp_sub,exp_add (log D),exp_log hD]
    _ ≤ _ := by
      apply exp_le_exp.mpr
      have hL' := extra_load_log_le_read x j hη hv hL
      unfold extraExponent cutoffLoss cutoffSaving
      change log D+P₀+O+v 0*x.a/4-W ≤
        P₀-(∑ i, v i*extraLoads x j η i)+(log D+O+2*L)-τ*x.a
      change (∑ i, v i*extraLoads x j η i)-W ≤ 2*L at hL'
      unfold τ
      linarith only [hL']

/-- The spatial lower bound and the quantified cutoff saving give
the extra-term alternative at the genuine target increment. -/
theorem extraTerm_of_local {r : ℕ} (x : Configuration r) (j : ℕ) (hj : x.a ≤ j) (hj' : j < x.second)
    {η : Fin (r+1) → ℕ} (hη : Horizontal (fun i ↦ x.rows i.succ.succ) η 2)
    {v : Fin (r+2) → ℝ} (hv : ∀ i, v i < 0) (hhead : ∀ i, v i ≤ v 0)
    (hsep : ∀ i : Fin (r+1), v i.succ ≤ 2*v 0) {L cost : ℝ} (hL : ∀ i, -v i ≤ L)
    (hLower : exp (extraExponent x j η v-cost) ≤ shiftTerm x (x.second-(j+1)+1) η)
    (hgain : cost+cutoffLoss x j v L ≤ cutoffSaving x v) :
    Nonempty (ExtraTerm x j) :=
  ⟨⟨η,hη,extraExponent x j η v,cost,cutoffLoss x j v L,cutoffSaving x v,hLower,
    extra_cutoff_le x j hj hj' hη hv hhead hsep hL,hgain⟩⟩

end
end Foulkes.FixedScale.Uncapped
