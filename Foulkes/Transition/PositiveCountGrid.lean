import Foulkes.Transition.EmptyCountPole

namespace Foulkes.FixedScale.Transition

open Finset Real Spatial Foulkes.Finite
open scoped BigOperators Classical
noncomputable section

private def positiveGridAtom {r d : ℕ} {v : Fin (r+2) → ℝ} (hv : ∀ i, v i < 0)
    (hd : Fits v d) (g : (filled hv hd).Grid) : PositiveAlphabet r d := by
  let f (i : Fin (r+2)) := (g i).val + if i=Fin.succ 0 then 1 else 0
  let k := ∑ i, f i
  have hcap : k ≤ d := by
    have he : k = (∑ i, (g i).val)+1 := by
      simp only [k,f,sum_add_distrib,sum_ite_eq',mem_univ,ite_true]
    have hsum : (∑ i, (g i).val) ≤ ∑ i, steps v i :=
      sum_le_sum fun i _ => (g i).isLt.le
    unfold Fits at hd
    omega
  refine ⟨⟨⟨k,Nat.lt_succ_of_le hcap⟩,⟨f,mem_piAntidiag.mpr ⟨rfl,by simp⟩⟩⟩,?_⟩
  exact ⟨0,by change 0 < f _; simp [f]⟩

private theorem positiveGridAtom_apply {r d : ℕ} {v : Fin (r+2) → ℝ} (hv : ∀ i, v i < 0)
    (hd : Fits v d) (g : (filled hv hd).Grid) (i : Fin (r+2)) :
    (positiveGridAtom hv hd g).val.2.val i = (g i).val+(if i=Fin.succ 0 then 1 else 0) := rfl

private theorem positiveGridAtom_injective {r d : ℕ} {v : Fin (r+2) → ℝ} (hv : ∀ i, v i < 0)
    (hd : Fits v d) : Function.Injective (positiveGridAtom hv hd) := by
  intro g h he
  funext j
  apply Fin.ext
  have hEq := congrArg (fun ω : PositiveAlphabet r d => ω.val.2.val j) he
  rw [positiveGridAtom_apply,positiveGridAtom_apply] at hEq
  exact Nat.add_right_cancel hEq

/-- A grid of true positive-color atoms supplies a lower bound of
volume order for the counting mean, as soon as one colored letter
has a radius bounded away from zero. -/
theorem positiveCountMean_ge_volume {r d : ℕ} (v : Fin (r+2) → ℝ)
    (hv : ∀ i, v i < 0) (hsort : Antitone v) (hd : Fits v d) {ξ : ℝ} (hξ : ξ ≤ 0) :
    exp (ξ+v (Fin.succ 0)-((r:ℝ)+2))*volume v / 2^(r+2) ≤
      positiveCountMean d (fun k => exp (v k)) ξ := by
  let R := filled hv hd
  let L := exp (ξ+v (Fin.succ 0)-((r:ℝ)+2))
  let f (i : PositiveAlphabet r d) :=
    exp ξ*positiveWeight (fun k => exp (v k)) i /
      (1-exp ξ*positiveWeight (fun k => exp (v k)) i)
  have hf (i : PositiveAlphabet r d) : 0 ≤ f i := by
    unfold f
    exact div_nonneg (mul_nonneg (exp_pos _).le (prod_nonneg fun j _ => by positivity))
      (sub_nonneg.mpr ((positiveWeight_le_firstColor v hv hsort hξ i).trans
        (exp_le_one_iff.mpr (hv _).le)))
  have hpoint (g : R.Grid) : L ≤ f (positiveGridAtom hv hd g) := by
    let α := positiveGridAtom hv hd g
    have he : exp ξ*positiveWeight (fun k => exp (v k)) α =
        exp (ξ+positiveSpatialLog α v) := by rw [exp_add,exp_positiveSpatialLog]
    have ha := positiveWeight_le_firstColor v hv hsort hξ α
    rw [he] at ha
    have ha' : ξ+positiveSpatialLog α v < 0 := exp_lt_one_iff.mp (ha.trans_lt (exp_lt_one_iff.mpr (hv _)))
    change L ≤ exp ξ*positiveWeight (fun k => exp (v k)) α /
      (1-exp ξ*positiveWeight (fun k => exp (v k)) α)
    rw [he]
    apply le_trans ?_ (density_ge ha')
    apply exp_le_exp.mpr
    have hz := sum_le_sum (s:=univ) (fun j _ => step_decay hv j (g j).isLt)
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_ofNat] at hz
    simp only [positiveSpatialLog_apply,α,positiveGridAtom_apply,Nat.cast_add,Nat.cast_ite,
      Nat.cast_one,Nat.cast_zero,add_mul,sum_add_distrib,ite_mul,one_mul,zero_mul,
      sum_ite_eq',mem_univ,ite_true]
    linarith only [hz]
  have hsum : (∑ g : R.Grid, L) ≤ positiveCountMean d (fun k => exp (v k)) ξ := by
    refine (sum_le_sum fun g _ => hpoint g).trans ?_
    rw [← sum_image (positiveGridAtom_injective hv hd).injOn]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hf i)
  have hVol := filled_size hv hd
  rw [sum_const,card_univ,nsmul_eq_mul] at hsum
  apply le_trans _ hsum
  rw [div_le_iff₀ (pow_pos (by norm_num : (0:ℝ)<2) _)]
  exact (mul_le_mul_of_nonneg_left hVol (exp_pos _).le).trans_eq (by ring)

/-- Both degree widths have the same grid lower bound, so the
stationary mixed count is of volume order uniformly in the blend. -/
theorem interpolatedCountMean_ge_volume {r a b : ℕ} (hab : a ≤ b) (v : Fin (r+2) → ℝ)
    (hv : ∀ i, v i < 0) (hsort : Antitone v) (hd : Fits v a) {ξ t : ℝ}
    (hξ : ξ ≤ 0) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    exp (ξ+v (Fin.succ 0)-((r:ℝ)+2))*volume v / 2^(r+2) ≤
      interpolatedCountMean a b (fun k => exp (v k)) t ξ := by
  have hb : Fits v b := hd.trans hab
  have ha' := positiveCountMean_ge_volume v hv hsort hd hξ
  have hb' := positiveCountMean_ge_volume v hv hsort hb hξ
  unfold interpolatedCountMean
  exact (by ring : exp (ξ+v (Fin.succ 0)-((r:ℝ)+2))*volume v / 2^(r+2) =
    (1-t)*(exp (ξ+v (Fin.succ 0)-((r:ℝ)+2))*volume v / 2^(r+2)) +
      t*(exp (ξ+v (Fin.succ 0)-((r:ℝ)+2))*volume v / 2^(r+2))).le.trans
    (add_le_add (mul_le_mul_of_nonneg_left ha' (sub_nonneg.mpr ht')) (mul_le_mul_of_nonneg_left hb' ht))

/-- The reference grid gives a positive-color lower bound at every
nearby radius, using its reference degree cap and widths. -/
theorem positiveCountMean_ge_referenceVolume {r d : ℕ} (b v : Fin (r+2) → ℝ)
    (hb : ∀ i, b i < 0) (hv : ∀ i, v i < 0) (hd : Fits b d) {ξ : ℝ} (hξ : ξ ≤ 0)
    (hnear : ∀ i, 3*b i/2 ≤ v i) :
    exp (ξ+v (Fin.succ 0)-(3*((r:ℝ)+2)/2))*volume b/2^(r+2) ≤
      positiveCountMean d (fun k => exp (v k)) ξ := by
  let R := filled hb hd
  let L := exp (ξ+v (Fin.succ 0)-3*((r:ℝ)+2)/2)
  let f (i : PositiveAlphabet r d) := binaryDensity (ξ+positiveSpatialLog i v)
  have hlog (i : PositiveAlphabet r d) : ξ+positiveSpatialLog i v < 0 := by
    obtain ⟨j,hj⟩ := i.property
    refine add_neg_of_nonpos_of_neg hξ ?_
    rw [positiveSpatialLog_apply]
    exact sum_neg' (fun k _ => mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (hv k).le)
      ⟨j.succ,mem_univ _,mul_neg_of_pos_of_neg (by exact_mod_cast hj) (hv _)⟩
  have hpoint (g : R.Grid) : L ≤ f (positiveGridAtom hb hd g) := by
    let α := positiveGridAtom hb hd g
    refine (exp_le_exp.mpr ?_).trans (density_ge (hlog α))
    have hz := sum_le_sum (s:=univ) (fun j _ => step_decay hb j (g j).isLt)
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_ofNat] at hz
    have hW : (3:ℝ)/2*(∑ j, ((g j).val:ℝ)*b j) ≤ ∑ j, ((g j).val:ℝ)*v j := by
      rw [mul_sum]
      apply sum_le_sum
      intro j _
      have he := mul_le_mul_of_nonneg_left (hnear j) (Nat.cast_nonneg (α:=ℝ) (g j).val)
      linarith only [he]
    simp only [positiveSpatialLog_apply,positiveGridAtom_apply,Nat.cast_add,Nat.cast_ite,
      Nat.cast_one,Nat.cast_zero,add_mul,sum_add_distrib,ite_mul,one_mul,zero_mul,
      sum_ite_eq',mem_univ,ite_true]
    linarith only [hz,hW]
  have hsum : (∑ g : R.Grid, L) ≤ ∑ i, f i := by
    refine (sum_le_sum fun g _ => hpoint g).trans ?_
    rw [← sum_image (positiveGridAtom_injective hb hd).injOn]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => Color.density_nonneg (hlog i))
  have hVol := filled_size hb hd
  rw [sum_const,card_univ,nsmul_eq_mul] at hsum
  simp only [positiveCountMean,← exp_positiveSpatialLog,← exp_add]
  change L*volume b/2^(r+2) ≤ ∑ i, f i
  apply le_trans _ hsum
  rw [div_le_iff₀ (pow_pos (by norm_num : (0:ℝ)<2) _)]
  exact (mul_le_mul_of_nonneg_left hVol (exp_pos _).le).trans_eq (by ring)

theorem interpolatedCountMean_ge_referenceVolume {r a d : ℕ} (had : a ≤ d) (b v : Fin (r+2) → ℝ)
    (hb : ∀ i, b i < 0) (hv : ∀ i, v i < 0) (hd : Fits b a) {ξ t : ℝ} (hξ : ξ ≤ 0)
    (hnear : ∀ i, 3*b i/2 ≤ v i) (ht : t ∈ Set.Icc 0 1) :
    exp (ξ+v (Fin.succ 0)-(3*((r:ℝ)+2)/2))*volume b/2^(r+2) ≤
      interpolatedCountMean a d (fun k => exp (v k)) t ξ := by
  let L := exp (ξ+v (Fin.succ 0)-(3*((r:ℝ)+2)/2))*volume b/2^(r+2)
  have ha' := positiveCountMean_ge_referenceVolume b v hb hv hd hξ hnear
  have hd' := positiveCountMean_ge_referenceVolume b v hb hv (hd.trans had) hξ hnear
  exact (by ring : L = (1-t)*L+t*L).le.trans
    (add_le_add (mul_le_mul_of_nonneg_left ha' (sub_nonneg.mpr ht.2))
      (mul_le_mul_of_nonneg_left hd' ht.1))

/-- A colored load comparable to the volume keeps its letter radius
strictly positive at a real spatial reference point. -/
theorem reference_firstColorRadius_ge {r : ℕ} (x : Configuration r)
    (v : Fin (r+2) → ℝ) (hv : ∀ i, v i < 0) {C ε : ℝ}
    (hC : 0 < C) (hε : 0 < ε) (hvol : volume v ≤ C*x.scale)
    (hk : ε*x.scale ≤ x.k)
    (hload : x.k ≤ 2*(width v (Fin.succ 0)-1)*volume v) :
    ε/(2*C+ε) ≤ exp (v (Fin.succ 0)) := by
  have hg : ε ≤ 2*C*(width v (Fin.succ 0)-1) := by
    apply (mul_le_mul_iff_of_pos_right x.scale_pos).mp
    refine (hk.trans hload).trans ?_
    have he := mul_le_mul_of_nonneg_left hvol (by
      have := width_ge hv (Fin.succ 0)
      positivity : 0 ≤ 2*(width v (Fin.succ 0)-1))
    exact he.trans_eq (by ring)
  rw [← width_div hv] at hg
  unfold width at hg
  rw [← mul_assoc,← div_eq_mul_inv,le_div_iff₀ (sub_pos.mpr (exp_lt_one_iff.mpr (hv _)))] at hg
  rw [div_le_iff₀ (by positivity : 0 < 2*C+ε)]
  linarith only [hg]

end
end Foulkes.FixedScale.Transition
