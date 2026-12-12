import Foulkes.FixedScale.Spatial.Domination

namespace Foulkes.FixedScale.Transition.ActiveLocal

open Finset Real MeasureTheory Filter Topology Spatial
open LargeBox (Phases cube)
open LargeBox.Saddle (chord norm_chord)
open Equiv Walls Spatial.Sample
open scoped Classical
noncomputable section

variable {r : ℕ}

abbrev Insertion (r : ℕ) := ℝ → (Fin (r+2) → ℝ) → (Fin (r+2) → ℂ) → ℂ

variable (x : Sample r) (E : Insertion r)

def insertedKernel (v : Phases r) : ℂ :=
  x.inversionKernel true v * E (x.psi true v) (x.phi true v) (base x.z.v)

def analyticRemainder (v : Phases r) (p : Fin (r+2) → ℂ) : ℂ :=
  Complex.exp (x.logKernel true v p) * chord (x.inversionPhase true v) *
    (inversionSingletons true (leg (x.phi true v) p) /
      Complex.ofReal (inversionSingletons true x.inversionRadius)) *
    inversionWeyl true (leg (x.phi true v) p) *
    (E (x.psi true v) (x.phi true v) p - 1)

def remainderMean (G : Subgroup (Perm (Fin (r+2)))) : Phases r → ℂ :=
  (x.inversionDomain true).indicator fun v =>
    alternating G (analyticRemainder x E v) (base x.z.v) /
      ((Fintype.card G:ℂ)*Complex.ofReal (inversionWeyl true x.inversionRadius))

theorem integrable_insertedKernel
    (hc : Continuous (fun v : Phases r => E (v 0) (fun i => v i.succ) (base x.z.v))) :
    Integrable (insertedKernel x E) := by
  let L := x.z.scale true
  let s : Set (Phases r) := Set.Icc (fun _ => -π) (fun _ => π)
  let F := fun v : Phases r => E (v 0) (fun i => v i.succ) (base x.z.v)
  have hm : MeasurableSet (L ⁻¹' s) :=
    measurableSet_Icc.preimage L.continuous_of_finiteDimensional.measurable
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (f:=F) hc.continuousOn
  let g := (L ⁻¹' s).indicator (F ∘ L)
  have hgm : Measurable g :=
    (hc.comp L.continuous_of_finiteDimensional).measurable.indicator hm
  have hgb (v : Phases r) : ‖g v‖ ≤ max C 0 := by
    change ‖(L ⁻¹' s).indicator (F ∘ L) v‖ ≤ _
    by_cases hv : v ∈ L ⁻¹' s
    · rw [Set.indicator_of_mem hv]
      exact (hC _ hv).trans (le_max_left _ _)
    rw [Set.indicator_of_notMem hv,norm_zero]
    exact le_max_right _ _
  refine ((x.integrable_inversionKernel true (fun h => Bool.noConfusion h)).mul_bdd
    hgm.aestronglyMeasurable (ae_of_all _ hgb)).congr ?_
  refine ae_of_all _ fun v => ?_
  by_cases hv : v ∈ x.inversionDomain true
  · have hs : v ∈ L ⁻¹' s := by
      refine ⟨?_,?_⟩
      · intro i
        cases i using Fin.cases with
        | zero => exact hv.1.1.le
        | succ j => exact (hv.2 j (Set.mem_univ _)).1.le
      · intro i
        cases i using Fin.cases with
        | zero => exact hv.1.2
        | succ j => exact (hv.2 j (Set.mem_univ _)).2
    change _ * (L ⁻¹' s).indicator (F ∘ L) v = _
    rw [Set.indicator_of_mem hs]
    rfl
  simp [insertedKernel,inversionKernel,hv]

def Relabels (G : Subgroup (Perm (Fin (r+2)))) : Prop :=
  ∀ (σ : G) (ψ : ℝ) (φ : Fin (r+2) → ℝ),
    E ψ φ (base x.z.v ∘ σ.val) = E ψ (φ ∘ σ.val.symm) (base x.z.v)

private theorem remainder_orbit (σ : Perm (Fin (r+2))) (v : Phases r)
    (hE : E (x.psi true v) (x.phi true v) (base x.z.v ∘ σ) =
      E (x.psi true v) (x.phi true v ∘ σ.symm) (base x.z.v))
    (hv : v ∈ x.inversionDomain true) :
    ((σ.sign:ℤ):ℂ) * analyticRemainder x E v (base x.z.v ∘ σ) /
      Complex.ofReal (inversionWeyl true x.inversionRadius) =
      (insertedKernel x E - x.inversionKernel true) (x.orbit true σ v) := by
  have hw := (x.orbit_mem true σ v).mpr hv
  rw [Pi.sub_apply,insertedKernel,inversionKernel,Set.indicator_of_mem hw,
    analyticRemainder,orbit_base,leg_orbit,singleton_relabel,
    weyl_relabel σ _ (x.inversionPoint_ne _) (Or.inl rfl),hE]
  simp only [inversionIntegrand,orbit_psi,orbit_phi,orbit_phase,inversionWeylRatio,
    inversionSingletonRatio,chord,ite_true,mul_one,div_eq_mul_inv]
  rcases Int.units_eq_one_or σ.sign with ht|ht <;> simp [ht] <;> ring

private theorem remainder_eq (G : Subgroup (Perm (Fin (r+2))))
    (hE : Relabels x E G) (v : Phases r) :
    remainderMean x E G v =
      (∑ σ : G, (insertedKernel x E - x.inversionKernel true) (x.orbit true σ.val v)) /
        (Fintype.card G:ℂ) := by
  by_cases hv : v ∈ x.inversionDomain true
  · rw [remainderMean,Set.indicator_of_mem hv,alternating,mul_comm (Fintype.card G:ℂ),
      ← div_div,sum_div]
    exact congrArg (· / (Fintype.card G:ℂ)) (sum_congr rfl
      (fun σ _ => remainder_orbit x E σ.val v (hE σ _ _) hv))
  simp [remainderMean,hv,insertedKernel,inversionKernel]

theorem integral_remainder (G : Subgroup (Perm (Fin (r+2))))
    (hE : Relabels x E G) (hi : Integrable (insertedKernel x E)) :
    Integrable (remainderMean x E G) ∧ (∫ v, remainderMean x E G v) =
      (∫ v, insertedKernel x E v) - ∫ v,x.inversionKernel true v := by
  have hk := x.integrable_inversionKernel true (fun h => Bool.noConfusion h)
  have he : remainderMean x E G = _ := funext (remainder_eq x E G hE)
  have hm (σ : G) (_ : σ ∈ univ) : Integrable (fun v =>
      (insertedKernel x E-x.inversionKernel true) (x.orbit true σ.val v)) :=
    (x.orbit_preserving true σ.val).integrable_comp_of_integrable (hi.sub hk)
  rw [he]
  refine ⟨(integrable_finsetSum _ hm).div_const _,?_⟩
  rw [integral_div,integral_finsetSum _ hm]
  simp_rw [x.orbit_integral true]
  rw [sum_const,card_univ,nsmul_eq_mul,mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
  exact integral_sub hi hk

private theorem remainder_holo (σ : Perm (Fin (r+2))) (v : Phases r)
    {δ : ℝ} {p : Fin (r+2) → ℂ}
    (hδ : δ ≤ 1/4) (hp : p ∈ disk (x.z.v ∘ σ) (slack x.z.v ∘ σ) δ)
    (hE : DifferentiableAt ℂ (E (x.psi true v) (x.phi true v)) p) :
    DifferentiableAt ℂ (analyticRemainder x E v) p := by
  have hw : DifferentiableAt ℂ (fun y => inversionWeyl true (leg (x.phi true v) y)) p := by
    simp_rw [← edges_prod]
    unfold leg
    fun_prop
  have hs : DifferentiableAt ℂ (fun y => inversionSingletons true (leg (x.phi true v) y)) p := by
    simp only [inversionSingletons,ite_true,leg]
    fun_prop
  unfold analyticRemainder
  simp only [div_eq_mul_inv]
  exact ((((x.log_holo true σ v hδ hp).cexp.mul_const _).mul
    (hs.mul_const _)).mul hw).mul (hE.sub_const 1)

private theorem weyl_bound (v : Phases r) {p : Fin (r+2) → ℂ}
    (hp : p ∈ disk x.z.v (slack x.z.v) 1) (hi : x.Inside (1+‖v‖^2) (x.phi true v)) :
    ‖inversionWeyl true (leg (x.phi true v) p)‖ ≤
      (legCost*(1+‖v‖^2))^(edges r true).card*x.reference true := by
  have href := x.reference_pos true
  have h := prod_le_prod₀ (s:=edges r true)
    (fun _ _ => norm_nonneg (x.unitEdge (x.phi true v) p _))
    (x.unitEdge_bound hp (le_add_of_nonneg_right (sq_nonneg _)) hi)
  rwa [← norm_prod,x.prod_unitEdge,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos href,
    div_le_iff₀ href,prod_const] at h

private theorem remainder_bound (v : Phases r) {K ε : ℝ} {m N : ℕ} (hK : 0 ≤ K) (_hε : 0 ≤ ε)
    (hi : x.Inside (1+‖v‖^2) (x.phi true v)) {p : Fin (r+2) → ℂ}
    (hp : p ∈ disk x.z.v (slack x.z.v) 1)
    (he : ‖Complex.exp (x.logKernel true v p)‖ ≤
      K/(1+‖v‖^2)^((r+2)+(edges r true).card+m+N))
    (hE : ‖E (x.psi true v) (x.phi true v) p - 1‖ ≤ ε*(1+‖v‖^2)^m) :
    ‖analyticRemainder x E v p‖ ≤
      (K*legCost^((r+2)+(edges r true).card)*ε/(1+‖v‖^2)^N) * x.reference true := by
  let H := 1+‖v‖^2
  have hH : 1 ≤ H := le_add_of_nonneg_right (sq_nonneg _)
  have hl : 0 < legCost := zero_lt_one.trans_le legCost_ge
  have hS := (x.inversionSingletons_pos true)
  have hR := x.reference_pos true
  have hs : ‖inversionSingletons true (leg (x.phi true v) p) /
      Complex.ofReal (inversionSingletons true x.inversionRadius)‖ ≤ (legCost*H)^(r+2) := by
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hS,div_le_iff₀ hS]
    exact x.singletons_bound true hp hH hi
  simp only [analyticRemainder,norm_mul,norm_chord,mul_one]
  change _ ≤ (K*legCost^((r+2)+(edges r true).card)*ε/H^N) * x.reference true
  calc
    _ ≤ K/H^((r+2)+(edges r true).card+m+N)*(legCost*H)^(r+2)*
        ((legCost*H)^(edges r true).card*x.reference true)*(ε*H^m) :=
      mul_le_mul (mul_le_mul (mul_le_mul he hs (norm_nonneg _) (by positivity))
        (weyl_bound x v hp hi) (norm_nonneg _) (by positivity)) hE (norm_nonneg _) (by positivity)
    _ = _ := by
      rw [mul_pow,mul_pow,pow_add,pow_add,pow_add,pow_add]
      field_simp
      ring


def wallOrder (r : ℕ) := (edges r true).card

def perturbationConstant (r : ℕ) (K : ℝ) : ℝ :=
  K*legCost^((r+2)+wallOrder r)*(2/radius r 1)^(wallOrder r) *
    (∫ v : Phases r, 1/(1+‖v‖^2)^(r+3))

theorem perturbationConstant_nonneg (K : ℝ) (hK : 0 ≤ K) :
    0 ≤ perturbationConstant r K := by
  have := radius_pos r (zero_lt_one : (0:ℝ)<1)
  have := zero_lt_one.trans_le legCost_ge
  have : 0 ≤ ∫ v : Phases r, 1/(1+‖v‖^2)^(r+3) := integral_nonneg fun _ => by positivity
  unfold perturbationConstant
  positivity

/-- Multiplying by an analytic insertion changes the integral by its
disk error times the inverse wall-division radius to a fixed power. -/
theorem integral_perturbation (G : Subgroup (Perm (Fin (r+2)))) {δ K ε : ℝ} {m : ℕ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1/4) (hK : 0 ≤ K) (hε : 0 ≤ ε)
    (hs : ∀ i j, i < j → dividedGap x.z.v (slack x.z.v) (i,j) ≤ δ → swap i j ∈ G)
    (hrel : Relabels x E G) (hi : Integrable (insertedKernel x E))
    (hinside : ∀ v : Phases r, x.Inside (1+‖v‖^2) (x.phi true v))
    (hdisk : ∀ (v : Phases r) (σ : G),
      disk (x.z.v ∘ σ.val) (slack x.z.v ∘ σ.val) (δ/(1+‖v‖^2)) ⊆ disk x.z.v (slack x.z.v) 1)
    (hlog : ∀ v ∈ x.inversionDomain true, ∀ (σ : G),
      ∀ p ∈ disk (x.z.v ∘ σ.val) (slack x.z.v ∘ σ.val) (δ/(1+‖v‖^2)),
        ‖Complex.exp (x.logKernel true v p)‖ ≤ K/(1+‖v‖^2)^((r+2)+wallOrder r+m+(r+3)+wallOrder r))
    (hsmall : ∀ v ∈ x.inversionDomain true, ∀ (σ : G),
      ∀ p ∈ disk (x.z.v ∘ σ.val) (slack x.z.v ∘ σ.val) (δ/(1+‖v‖^2)),
        DifferentiableAt ℂ (E (x.psi true v) (x.phi true v)) p ∧
        ‖E (x.psi true v) (x.phi true v) p-1‖ ≤ ε*(1+‖v‖^2)^m) :
    ‖(∫ v, insertedKernel x E v) - ∫ v, x.inversionKernel true v‖ ≤
      perturbationConstant r K*ε/δ^(wallOrder r) := by
  let c := K*legCost^((r+2)+wallOrder r)*(2/radius r 1)^(wallOrder r)*ε/δ^(wallOrder r)
  have hleg : 0 < legCost := zero_lt_one.trans_le legCost_ge
  have hrad := radius_pos r (zero_lt_one : (0:ℝ)<1)
  have hc : 0 ≤ c := by unfold c; positivity
  have hb (v : Phases r) : ‖remainderMean x E G v‖ ≤ c/(1+‖v‖^2)^(r+3) := by
    let H := 1+‖v‖^2
    have hH : 0 < H := by unfold H; positivity
    have hH' : 1 ≤ H := le_add_of_nonneg_right (sq_nonneg _)
    have hR := div_pos hδ hH
    have hR' := div_le_self hδ.le hH'
    by_cases hv : v ∈ x.inversionDomain true
    · rw [remainderMean,Set.indicator_of_mem hv]
      let A := K*legCost^((r+2)+wallOrder r)*ε/H^((r+3)+wallOrder r)
      refine (x.wall_division G hR (hR'.trans (hδ'.trans (by norm_num)))
        (fun i j hij _ hh => hs i j hij (hh.trans hR'))
        (analyticRemainder x E v) (A:=A) (by unfold A; positivity)
        (fun σ p hp => remainder_holo x E σ.val v (hR'.trans hδ') hp (hsmall v hv σ p hp).1)
        (fun σ p hp => ?_)).trans_eq ?_
      · exact remainder_bound x E v hK hε (hinside v) (hdisk v σ hp)
          (by simpa only [← Nat.add_assoc,wallOrder] using hlog v hv σ p hp)
          (hsmall v hv σ p hp).2
      · have hz : 2/radius r (δ/H) = (2/radius r 1)*(H/δ) := by
          unfold radius
          field_simp
        rw [hz]
        unfold A c
        change _ * _ ^ wallOrder r = _ / H^(r+3)
        simp only [pow_add,mul_pow,div_pow]
        field_simp [hH.ne',hδ.ne',hrad.ne',hleg.ne']
    rw [remainderMean,Set.indicator_of_notMem hv,norm_zero]
    positivity
  rw [← (integral_remainder x E G hrel hi).2]
  have h := norm_integral_le_of_norm_le (integrable_weight (r:=r) c (N:=r+3) (by omega))
    (ae_of_all _ hb)
  refine h.trans_eq ?_
  rw [show (fun v : Phases r => c/(1+‖v‖^2)^(r+3)) =
    (fun v => c*(1/(1+‖v‖^2)^(r+3))) from funext (fun _ => (mul_one_div _ _).symm),
    integral_const_mul]
  unfold c perturbationConstant
  ring


end
end Foulkes.FixedScale.Transition.ActiveLocal
