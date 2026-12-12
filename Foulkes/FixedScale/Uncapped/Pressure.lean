import Foulkes.FixedScale.Uncapped.Geometry

open scoped BigOperators Classical
open Finset Real MvPolynomial Foulkes.Finite Filter

namespace Foulkes.FixedScale.Uncapped

open Parts

noncomputable section

private theorem binaryPotential_nonneg' {s : ℝ} (hs : s < 0) : 0 ≤ binaryPotential s := by
  unfold binaryPotential
  exact neg_nonneg.mpr (log_nonpos (sub_nonneg.mpr (exp_le_one_iff.mpr hs.le)) (sub_le_self _ (exp_pos _).le))

private theorem binaryPotential_mono' {s t : ℝ} (hst : s ≤ t) (ht : t < 0) :
    binaryPotential s ≤ binaryPotential t := by
  unfold binaryPotential
  exact neg_le_neg (log_le_log (sub_pos.mpr (exp_lt_one_iff.mpr ht))
    (sub_le_sub_left (exp_le_exp.mpr hst) 1))

private theorem binaryDensity_mono' {s t : ℝ} (hst : s ≤ t) (ht : t < 0) :
    binaryDensity s ≤ binaryDensity t := by
  unfold binaryDensity
  have h := exp_le_exp.mpr hst
  have ht' := sub_pos.mpr (exp_lt_one_iff.mpr ht)
  exact (div_le_div_of_nonneg_right h (sub_nonneg.mpr (h.trans (exp_le_one_iff.mpr ht.le)))).trans
    (div_le_div_of_nonneg_left (exp_pos _).le ht' (sub_le_sub_left h 1))

/-- A finite pressure with the zero atom omitted has the scale of
the geometric box, also when all but one coordinate stay bounded. -/
theorem spatial_pressure_le_volume {k d : ℕ} {v : Fin k → ℝ} (hv : ∀ i, v i < 0)
    {S : Finset (Spatial.Atom k d)} (hS : Spatial.NonemptyParts S) :
    Spatial.pressure S 0 v ≤ 2*((k : ℝ)+2^k)*Spatial.volume v := by
  let f (α : Spatial.Atom k d) (h : ℕ) := exp (Spatial.logAt α 0 v)^(h+1)/((h : ℝ)+1)
  have hseries : HasSum (fun h ↦ ∑ α ∈ S, f α h) (Spatial.pressure S 0 v) :=
    hasSum_sum (fun α hα ↦ Spatial.log_series (exp_pos _).le
      (exp_lt_one_iff.mpr (Spatial.logAt_neg le_rfl hv (hS α hα))))
  have hvol : 0 ≤ Spatial.volume v := zero_le_one.trans (Spatial.volume_ge hv)
  have hW (i : Fin k) : Spatial.width v i ≤ Spatial.volume v := by
    unfold Spatial.volume
    rw [← Finset.mul_prod_erase _ (Spatial.width v) (Finset.mem_univ i)]
    exact le_mul_of_one_le_right (zero_le_one.trans (Spatial.width_ge hv i))
      (one_le_prod₀ (fun j _ ↦ Spatial.width_ge hv j))
  have hs (h : ℕ) : (∑ α ∈ S, f α h) ≤ (((k : ℝ)+2^k)*Spatial.volume v)/((h:ℝ)+1)^2 := by
    let j : ℝ := (h : ℝ)+1
    have hj : 1 ≤ j := le_add_of_nonneg_left (Nat.cast_nonneg _)
    have hjp : 0 < j := zero_lt_one.trans_le hj
    have hh := Spatial.power_bound hS (show (0 : ℝ) ≤ 0 from le_rfl) hv h
    rw [exp_zero,one_mul] at hh
    change (∑ α ∈ S, exp (Spatial.logAt α 0 v)^(h+1)) ≤ _ at hh
    have hh' : (∑ i, Spatial.harmonic v h i) ≤ (k : ℝ)*Spatial.volume v/j := by
      calc
        _ ≤ ∑ _i : Fin k, Spatial.volume v/j := Finset.sum_le_sum (fun i _ ↦
          (le_div_iff₀ hjp).2 ((Spatial.harmonic_le hv h i).trans (hW i)))
        _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_div_assoc]
    have hpow : (1 : ℝ)/j^2 ≤ 1/j := by
      exact one_div_le_one_div_of_le hjp (by nlinarith only [mul_nonneg hjp.le (sub_nonneg.mpr hj)])
    have he : 2^k*Spatial.volume v*(1/j^2) ≤ 2^k*Spatial.volume v*(1/j) :=
      mul_le_mul_of_nonneg_left hpow (mul_nonneg (by positivity) hvol)
    have hsum' := hh.trans (add_le_add hh' he)
    unfold f
    rw [← Finset.sum_div]
    apply (div_le_iff₀ hjp).2
    convert hsum' using 1
    field_simp [hjp.ne']
    ring
  apply le_of_tendsto hseries.tendsto_sum_nat
  apply Eventually.of_forall
  intro N
  have hsum := Finset.sum_le_sum (s := Finset.range N) (fun h _ ↦ hs h)
  have he : (∑ h ∈ Finset.range N, (((k : ℝ)+2^k)*Spatial.volume v)/((h:ℝ)+1)^2) =
      (((k : ℝ)+2^k)*Spatial.volume v)*∑ h ∈ Finset.range N, 1/((h:ℝ)+1)^2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun h _ ↦ by ring)
  rw [he] at hsum
  exact hsum.trans ((mul_le_mul_of_nonneg_left (Spatial.sum_inv_shift_sq N) (by positivity)).trans_eq (by ring))

private def asPartAtom {k n d lo : ℕ} (hn : n ≤ d) (m : PartIndex k lo n) : Spatial.Atom k d :=
  ⟨Fin.cons (d-m.val.degree) (fun i ↦ m.val i), Finset.mem_piAntidiag.mpr ⟨by
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ,← Finsupp.degree_eq_sum]
    exact Nat.sub_add_cancel (m.property.2.trans hn),by simp⟩⟩

private theorem asPartAtom_injective {k n d lo : ℕ} (hn : n ≤ d) :
    Function.Injective (asPartAtom (k := k) (lo := lo) hn) := by
  intro m n h
  apply Subtype.ext
  ext i
  exact congrArg (fun α : Spatial.Atom k d ↦ Spatial.part α i) h

@[simp] private theorem asPartAtom_log {k n d lo : ℕ} (hn : n ≤ d) (m : PartIndex k lo n)
    (u : ℝ) (v : Fin k → ℝ) : Spatial.logAt (asPartAtom hn m) u v = u+partLog v m.val := rfl

private theorem sum_partIndex_le_spatial {k n d lo : ℕ} (hn : n ≤ d)
    (f : Spatial.Atom k d → ℝ) (hF : ∀ α ∈ Spatial.parts k d lo, 0 ≤ f α) :
    (∑ m : PartIndex k lo n, f (asPartAtom hn m)) ≤ ∑ α ∈ Spatial.parts k d lo, f α := by
  rw [← Finset.sum_image (f := f) (g := asPartAtom hn) (asPartAtom_injective hn).injOn]
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun α hα _ ↦ hF α hα)
  intro x hx
  obtain ⟨m,_,rfl⟩ := Finset.mem_image.mp hx
  apply Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
  change lo ≤ ∑ i, m.val i
  rw [← Finsupp.degree_eq_sum]
  exact m.property.1

private theorem partLog_neg {k n lo : ℕ} (hlo : 1 ≤ lo) {v : Fin k → ℝ}
    (hv : ∀ i, v i < 0) (m : PartIndex k lo n) : partLog v m.val < 0 := by
  have he : (1 : ℕ) ≤ ∑ i, m.val i := by
    rw [← Finsupp.degree_eq_sum]
    exact hlo.trans m.property.1
  simpa only [asPartAtom_log,zero_add] using
    Spatial.logAt_neg (u := 0) le_rfl hv (α := asPartAtom (le_rfl : n ≤ n) m) he

private theorem partLog_quarter {k : ℕ} (v : Fin k → ℝ) (m : Fin k →₀ ℕ) :
    partLog (fun i ↦ v i/4) m = partLog v m/4 := by
  unfold partLog
  simp_rw [← mul_div_assoc,← Finset.sum_div]

private theorem density_nonneg' {z : ℝ} (h : z < 0) : 0 ≤ binaryDensity z :=
  div_nonneg (exp_pos _).le (sub_pos.mpr (exp_lt_one_iff.mpr h)).le

/-- Tilting the genuine degree-two-and-higher core costs at most
the tilt times the mean of the wider geometric box. -/
theorem nonsingleton_tilt_pressure_le {t B a : ℕ} (ha : a ≤ B)
    {v : Fin (t+1) → ℝ} (hv : ∀ i, v i < 0) (hhead : ∀ i, v i ≤ v 0)
    {τ : ℝ} (hτ : 0 ≤ τ) (hτ' : τ ≤ -(v 0)/4) :
    (∑ m : PartIndex (t+1) 2 a, binaryPotential (τ+partLog v m.val)) ≤
      Spatial.pressure (Spatial.parts (t+1) B 2) 0 v+
        τ*Spatial.mean (Spatial.parts (t+1) B 2) 0 (fun i ↦ v i/4) := by
  have hv' : ∀ i, v i/4 < 0 := fun i ↦ div_neg_of_neg_of_pos (hv i) (by norm_num)
  have hCore (m : PartIndex (t+1) 2 a) :
      binaryPotential (τ+partLog v m.val) ≤
        binaryPotential (partLog v m.val) + τ*binaryDensity (partLog (fun i ↦ v i/4) m.val) := by
    have hℓ := partLog_neg (by norm_num : 1 ≤ 2) hv m
    have hDeg : (2 : ℝ) ≤ m.val.degree := by exact_mod_cast m.property.1
    have he := (partLog_le_head hhead m.val).trans (mul_le_mul_of_nonpos_right hDeg (hv 0).le)
    have hq : τ+partLog v m.val ≤ partLog (fun i ↦ v i/4) m.val := by
      rw [partLog_quarter]
      linarith only [hτ',he,hv 0]
    have hq' := partLog_neg (by norm_num : 1 ≤ 2) hv' m
    have hh := binaryPotential_support (hq.trans_lt hq') hℓ
    have hDensity := mul_le_mul_of_nonneg_left (binaryDensity_mono' hq hq') hτ
    linarith only [hh,hDensity]
  refine (Finset.sum_le_sum (fun m _ ↦ hCore m)).trans ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum]
  have hP : (∑ m : PartIndex (t+1) 2 a, binaryPotential (partLog v m.val)) ≤
      Spatial.pressure (Spatial.parts (t+1) B 2) 0 v := by
    simpa only [asPartAtom_log,zero_add,Spatial.pressure] using
      sum_partIndex_le_spatial (lo := 2) ha (fun m ↦ binaryPotential (Spatial.logAt m 0 v)) (fun m hm ↦
        binaryPotential_nonneg' (Spatial.logAt_neg le_rfl hv (Spatial.nonsingleton _ _ m hm)))
  have hMean : (∑ m : PartIndex (t+1) 2 a, binaryDensity (partLog (fun i ↦ v i/4) m.val)) ≤
      Spatial.mean (Spatial.parts (t+1) B 2) 0 (fun i ↦ v i/4) := by
    simpa only [asPartAtom_log,zero_add,Spatial.mean] using
      sum_partIndex_le_spatial (lo := 2) ha (fun m ↦ binaryDensity (Spatial.logAt m 0 (fun i ↦ v i/4))) (fun m hm ↦
        density_nonneg' (Spatial.logAt_neg le_rfl hv' (Spatial.nonsingleton _ _ m hm)))
  exact add_le_add hP (mul_le_mul_of_nonneg_left hMean hτ)

private theorem eval_radialPart_eq_exp {t : ℕ} (v : Fin (t+1) → ℝ) (m : Fin (t+1) →₀ ℕ) :
    (radialRegrade t (monomial m 1)).eval₂ (Int.castRingHom ℝ) (readRadii v) = exp (partLog v m) := by
  rw [radialRegrade_monomial,eval₂_monomial,map_one,one_mul,Finsupp.prod_pow,Fin.prod_univ_succ]
  simp only [radialExponent_zero,radialExponent_succ,readRadii,Fin.cons_zero,Fin.cons_succ,
    ← exp_nat_mul,← exp_sum,← exp_add]
  congr 1
  unfold partLog
  rw [Finsupp.degree_eq_sum,Nat.cast_sum,Fin.sum_univ_succ,Fin.sum_univ_succ]
  simp_rw [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul]
  ring

private theorem eval_shiftedTailPart_eq_exp {t : ℕ} (v : Fin (t+1) → ℝ) (m : Fin t →₀ ℕ)
    (hm : 1 ≤ m.degree) :
    (shiftedTailPart m).eval₂ (Int.castRingHom ℝ) (readRadii v) =
      exp (partLog (fun i : Fin t ↦ v i.succ) m-v 0) := by
  unfold shiftedTailPart
  rw [eval₂_monomial,map_one,one_mul,Finsupp.prod_pow,Fin.prod_univ_succ]
  simp only [stripExponent_apply,Fin.cons_zero,Fin.cons_succ,readRadii,← exp_nat_mul,← exp_sum,← exp_add]
  congr 1
  unfold partLog
  rw [Nat.cast_sub hm,Nat.cast_one,Finsupp.degree_eq_sum,Nat.cast_sum]
  simp_rw [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul]
  ring

private theorem shiftedValue_split_first {t a : ℕ} (ha : 0 < a) (v : Fin (t+1) → ℝ)
    (m : PartIndex (t+1) 1 (a-1)) :
    shiftedValue (readRadii v) ((splitPartIndex ha) (.inl m)).val.val = exp (partLog v m.val) := by
  rw [← eval_shiftedPart,shiftedPart_inl,eval_radialPart_eq_exp]

private theorem shiftedValue_split_tail {t a : ℕ} (ha : 0 < a) (v : Fin (t+1) → ℝ)
    (m : PartIndex t 1 a) :
    shiftedValue (readRadii v) ((splitPartIndex ha) (.inr m)).val.val =
      exp (partLog (fun i : Fin t ↦ v i.succ) m.val-v 0) := by
  rw [← eval_shiftedPart,shiftedPart_inr,eval_shiftedTailPart_eq_exp v m.val m.property.1]

private theorem partLog_le_constant {k : ℕ} {v : Fin k → ℝ} {V : ℝ} (h : ∀ i, v i ≤ V)
    (m : Fin k →₀ ℕ) : partLog v m ≤ (m.degree : ℝ)*V := by
  unfold partLog
  rw [Finsupp.degree_eq_sum,Nat.cast_sum,Finset.sum_mul]
  exact Finset.sum_le_sum (fun i _ ↦ mul_le_mul_of_nonneg_left (h i) (Nat.cast_nonneg _))

private theorem shiftedFirstLog_neg {t a : ℕ} {v : Fin (t+1) → ℝ} (hv : v 0 < 0)
    (hhead : ∀ i, v i ≤ v 0) {τ : ℝ} (hτ : τ ≤ -(v 0)/4)
    (m : PartIndex (t+1) 1 a) : τ+partLog v m.val < 0 := by
  have he : (1 : ℝ) ≤ m.val.degree := by exact_mod_cast m.property.1
  have h := (partLog_le_head hhead m.val).trans (mul_le_mul_of_nonpos_right he hv.le)
  linarith only [h,hv,hτ]

private theorem shiftedTailLog_le_quarter {t a : ℕ} {v : Fin (t+1) → ℝ} (hv : v 0 < 0)
    (hsep : ∀ i : Fin t, v i.succ ≤ 2*v 0) {τ : ℝ} (hτ : τ ≤ -(v 0)/4)
    (m : PartIndex t 1 a) :
    τ+(partLog (fun i : Fin t ↦ v i.succ) m.val-v 0) ≤ partLog (fun i : Fin t ↦ v i.succ/4) m.val := by
  have he : (1 : ℝ) ≤ m.val.degree := by exact_mod_cast m.property.1
  have h := (partLog_le_constant hsep m.val).trans
    (mul_le_mul_of_nonpos_right he (show 2*v 0 ≤ 0 by linarith only [hv]))
  rw [partLog_quarter]
  linarith only [h,hv,hτ]

theorem countNormalizer_converges {t a : ℕ} (ha : 0 < a) {v : Fin (t+1) → ℝ}
    (hv : ∀ i, v i < 0) (hhead : ∀ i, v i ≤ v 0) (hsep : ∀ i : Fin t, v i.succ ≤ 2*v 0)
    {τ : ℝ} (hτ : τ ≤ -(v 0)/4) (m : NonconstantIndex t a) :
    exp τ*shiftedValue (readRadii v) m.val.val < 1 := by
  obtain ⟨m | m,rfl⟩ := (splitPartIndex ha).surjective m
  · rw [shiftedValue_split_first,← exp_add]
    exact exp_lt_one_iff.mpr (shiftedFirstLog_neg (hv 0) hhead hτ m)
  · rw [shiftedValue_split_tail,← exp_add]
    exact exp_lt_one_iff.mpr ((shiftedTailLog_le_quarter (hv 0) hsep hτ m).trans_lt
      (partLog_neg le_rfl (fun i ↦ div_neg_of_neg_of_pos (hv i.succ) (by norm_num)) m))

private theorem countNormalizer_eq_exp_split {t a : ℕ} (ha : 0 < a) {v : Fin (t+1) → ℝ}
    (hv : ∀ i, v i < 0) (hhead : ∀ i, v i ≤ v 0) (hsep : ∀ i : Fin t, v i.succ ≤ 2*v 0)
    {τ : ℝ} (hτ : τ ≤ -(v 0)/4) :
    countNormalizer t a (readRadii v) (exp τ) =
      exp ((∑ m : PartIndex (t+1) 1 (a-1), binaryPotential (τ+partLog v m.val))+
        ∑ m : PartIndex t 1 a, binaryPotential (τ+(partLog (fun i : Fin t ↦ v i.succ) m.val-v 0))) := by
  unfold countNormalizer
  rw [← Equiv.prod_comp (splitPartIndex (t := t) ha)
    (fun m ↦ (1-exp τ*shiftedValue (readRadii v) m.val.val)⁻¹),Fintype.prod_sum_type,exp_add,exp_sum,exp_sum]
  congr 1
  · apply Finset.prod_congr rfl
    intro m _
    rw [shiftedValue_split_first,← exp_add,binaryPotential,exp_neg,exp_log
      (sub_pos.mpr (exp_lt_one_iff.mpr (shiftedFirstLog_neg (hv 0) hhead hτ m)))]
  · apply Finset.prod_congr rfl
    intro m _
    have hq := (shiftedTailLog_le_quarter (hv 0) hsep hτ m).trans_lt
      (partLog_neg le_rfl (fun i ↦ div_neg_of_neg_of_pos (hv i.succ) (by norm_num)) m)
    rw [shiftedValue_split_tail,← exp_add,binaryPotential,exp_neg,exp_log
      (sub_pos.mpr (exp_lt_one_iff.mpr hq))]

def normalizerOverhead {t : ℕ} (v : Fin (t+1) → ℝ) (τ : ℝ) : ℝ :=
  let V := fun i ↦ v i/4
  τ*((∑ i, Spatial.width V i*log (2*Spatial.width V i))+
      (2 : ℝ)^(t+1)*Spatial.volume V*2) +
    (∑ i, log (4*Spatial.width v i)) +
    2*((t : ℝ)+2^t)*Spatial.volume (fun i : Fin t ↦ v i.succ/4)

/-- Count tilting changes the core pressure only by its controlled
mean, and the shifted tail-only contribution has the lower-dimensional
geometric box scale. -/
theorem countNormalizer_le_spatial {t a B : ℕ} (ha : 2 ≤ a) (haB : a ≤ B)
    {v : Fin (t+1) → ℝ} (hv : ∀ i, v i < 0) (hhead : ∀ i, v i ≤ v 0)
    (hsep : ∀ i : Fin t, v i.succ ≤ 2*v 0) {τ : ℝ} (hτ : 0 ≤ τ) (hτ' : τ ≤ -(v 0)/4) :
    countNormalizer t a (readRadii v) (exp τ) ≤ exp
      (Spatial.pressure (Spatial.parts (t+1) B 2) 0 v+normalizerOverhead v τ) := by
  have ha' : 0 < a := by omega
  rw [countNormalizer_eq_exp_split ha' hv hhead hsep hτ']
  apply exp_le_exp.mpr
  rw [← Equiv.sum_comp (separateSingletons (t := t+1) (a := a-1) (by omega))
      (fun m ↦ binaryPotential (τ+partLog v m.val)),Fintype.sum_sum_type]
  have hSingle (i : Fin (t+1)) :
      binaryPotential (τ+partLog v (Finsupp.single i 1)) ≤ log (4*Spatial.width v i) := by
    have he : partLog v (Finsupp.single i 1) = v i := by
      unfold partLog
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        simp [Finsupp.single_eq_of_ne hj]
      · simp
    rw [he]
    have h₄ : v i/4 < 0 := div_neg_of_neg_of_pos (hv i) (by norm_num)
    have hle : τ+v i ≤ v i/4 := by linarith only [hτ',hhead i,hv i]
    refine (binaryPotential_mono' hle h₄).trans ?_
    rw [binaryPotential,← log_inv]
    exact log_le_log (inv_pos.mpr (sub_pos.mpr (exp_lt_one_iff.mpr h₄))) (quarter_width_le hv i)
  have hL : (∑ m : PartIndex t 1 a, binaryPotential (τ+(partLog (fun i : Fin t ↦ v i.succ) m.val-v 0))) ≤
      2*((t : ℝ)+2^t)*Spatial.volume (fun i : Fin t ↦ v i.succ/4) := by
    let W (i : Fin t) := v i.succ/4
    have hW : ∀ i, W i < 0 := fun i ↦ div_neg_of_neg_of_pos (hv i.succ) (by norm_num)
    let S := Spatial.parts t a 1
    have hS : Spatial.NonemptyParts S := fun _ h ↦ (Finset.mem_filter.mp h).2
    calc
      _ ≤ ∑ m : PartIndex t 1 a, binaryPotential (partLog W m.val) :=
        Finset.sum_le_sum (fun m _ ↦ binaryPotential_mono' (shiftedTailLog_le_quarter (hv 0) hsep hτ' m)
          (partLog_neg le_rfl hW m))
      _ ≤ Spatial.pressure S 0 W := by
        simpa only [asPartAtom_log,zero_add,Spatial.pressure,S] using sum_partIndex_le_spatial (lo := 1) (le_rfl : a ≤ a)
          (fun m ↦ binaryPotential (Spatial.logAt m 0 W)) (fun m hm ↦
            binaryPotential_nonneg' (Spatial.logAt_neg le_rfl hW (hS m hm)))
      _ ≤ _ := spatial_pressure_le_volume hW hS
  have hcore := nonsingleton_tilt_pressure_le (show a-1 ≤ B by omega) hv hhead hτ hτ'
  have hmean := Spatial.mean_upper (Spatial.nonsingleton (t+1) B) (show (0 : ℝ) ≤ 0 from le_rfl)
    (fun i ↦ div_neg_of_neg_of_pos (hv i) (by norm_num : (0 : ℝ) < 4))
  rw [exp_zero,one_mul] at hmean
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (t+1)))) (fun i _ ↦ hSingle i)
  change (∑ i : Fin (t+1), binaryPotential (τ+partLog v (Finsupp.single i 1)))+
      (∑ m : PartIndex (t+1) 2 (a-1), binaryPotential (τ+partLog v m.val))+
      (∑ m : PartIndex t 1 a, binaryPotential (τ+(partLog (fun i : Fin t ↦ v i.succ) m.val-v 0))) ≤ _
  unfold normalizerOverhead
  linarith only [hcore,hL,hsum,mul_le_mul_of_nonneg_left hmean hτ]

end
end Foulkes.FixedScale.Uncapped
