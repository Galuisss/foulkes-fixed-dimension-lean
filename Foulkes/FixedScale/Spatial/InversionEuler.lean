import Foulkes.FixedScale.Spatial.InversionKernel
import Foulkes.Parts.PartSeries
import Foulkes.FixedScale.BinaryGroupFourier

namespace Foulkes.FixedScale.Spatial

open Finset Foulkes.Finite MvPolynomial MeasureTheory Filter Topology
open Parts (P)
open scoped Classical
noncomputable section

local instance : Fact (0 < (2:ℝ)*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩

variable {k d : ℕ}

private def partDegreeHom : Parts.PartIndex k 2 d ≃ ↥(parts k d 2) where
  toFun m := ⟨⟨Fin.cons (d-m.val.degree) m.val, mem_piAntidiag.mpr ⟨by
      rw [Fin.sum_univ_succ,Fin.cons_zero]
      simp only [Fin.cons_succ,← Finsupp.degree_eq_sum]
      exact Nat.sub_add_cancel m.property.2, by simp⟩⟩, mem_filter.mpr ⟨mem_univ _,by
      simpa only [part,Fin.cons_succ,← Finsupp.degree_eq_sum] using m.property.1⟩⟩
  invFun α := ⟨stripExponent (part α.val), by
    rw [Finsupp.degree_eq_sum]
    simp only [stripExponent_apply]
    exact ⟨(mem_filter.mp α.property).2, (Nat.le_add_left _ _).trans_eq (part_total α.val)⟩⟩
  left_inv m := by
    apply Subtype.ext
    ext i
    rw [stripExponent_apply]
    rfl
  right_inv α := by
    apply Subtype.ext
    apply part_injective
    funext i
    exact stripExponent_apply _ i

def inversionLetter (α : ↥(parts k d 2)) : P k := monomial (stripExponent (part α.val)) 1

theorem nonSingletons_coeff_eq (d n : ℕ) :
    PowerSeries.coeff n (Parts.nonSingletons k d) = completeWeight (inversionLetter (k:=k) (d:=d)) n := by
  rw [Parts.nonSingletons_eq_completeSeries]
  change completeWeight (fun m : Parts.PartIndex k 2 d => (monomial m.val 1 : P k)) n = _
  rw [← completeWeight_equiv (partDegreeHom (k:=k) (d:=d))]
  congr 1
  funext m
  have he : stripExponent (part (partDegreeHom m).val) = m.val :=
    congrArg Subtype.val (partDegreeHom.left_inv m)
  rw [inversionLetter,he]

def inversionWeight (Y : Fin k → ℂ) (α : ↥(parts k d 2)) : ℂ :=
  ∏ i, Y i ^ part α.val i

@[simp] theorem eval_inversionLetter (Y : Fin k → ℂ) (α : ↥(parts k d 2)) :
    (inversionLetter α).eval₂ (Int.castRingHom ℂ) Y = inversionWeight Y α := by
  simp [inversionLetter,inversionWeight,MvPolynomial.eval₂_monomial,Finsupp.prod_pow]

theorem eval_nonSingletons_coeff (n : ℕ) (Y : Fin k → ℂ) :
    (PowerSeries.coeff n (Parts.nonSingletons k d)).eval₂ (Int.castRingHom ℂ) Y =
      completeWeight (inversionWeight (d:=d) Y) n := by
  rw [nonSingletons_coeff_eq]
  exact completeWeight_map (MvPolynomial.eval₂Hom (Int.castRingHom ℂ) Y) _ _
    |>.trans (by simp [MvPolynomial.coe_eval₂Hom])

private theorem inversionLetter_minGrade (α : ↥(parts k d 2)) :
    Parts.MinGrade Finsupp.degree 2 (inversionLetter α) := by
  refine (Parts.MinGrade.monomial Finsupp.degree _ _).of_le ?_
  simp only [Finsupp.degree_eq_sum,stripExponent_apply]
  exact (mem_filter.mp α.property).2

private theorem nonSingletons_coeff_minGrade (n : ℕ) :
    Parts.MinGrade Finsupp.degree (2*n) (PowerSeries.coeff n (Parts.nonSingletons k d)) := by
  rw [nonSingletons_coeff_eq,completeWeight_eq_sum_piAntidiag]
  apply Parts.MinGrade.sum
  intro m hm
  rw [← (mem_piAntidiag.mp hm).1,mul_sum]
  exact Parts.MinGrade.prod univ _ _ (fun α _ => (inversionLetter_minGrade α).pow (m α))

private def truncSpatialEuler (k d N : ℕ) : P k :=
  ∏ α : ↥(parts k d 2), Parts.geomPrefix N (inversionLetter α)

private theorem prefix_agrees (N : ℕ) (hN : 2*d ≤ N) :
    Parts.AgreeThrough Finsupp.degree (2*d) (Parts.E k d) (truncSpatialEuler k d N) := by
  have hn : d ≤ N := by omega
  have hprefix : Parts.AgreeThrough Finsupp.degree (2*d)
      (Parts.E k d) (Parts.completePrefix N (inversionLetter (k:=k) (d:=d))) := by
    intro e he
    simp only [Parts.E,Parts.completePrefix,← nonSingletons_coeff_eq,coeff_sum]
    apply sum_subset (range_mono (by omega))
    intro n _ hnd
    exact nonSingletons_coeff_minGrade n (show e.degree < 2*n by
      have hn' : d+1 ≤ n := Nat.le_of_not_gt (fun h => hnd (mem_range.mpr h))
      omega)
  exact hprefix.trans ((Parts.completePrefix_agree_geomProduct inversionLetter Finsupp.degree N
    (fun α => (inversionLetter_minGrade α).of_le (by decide))).mono hN)

theorem inversionWeight_norm (ρ : Fin k → ℂ) (θ : Fin k → Angle)
    (α : ↥(parts k d 2)) : ‖inversionWeight (angularPoint ρ θ) α‖ = ∏ i, ‖ρ i‖^part α.val i := by
  have hn (x : Angle) : ‖fourier 1 x‖ = 1 := Circle.norm_coe _
  rw [inversionWeight,norm_prod]
  simp only [norm_pow,angularPoint,norm_mul,hn,mul_one]

private theorem continuous_angularCoord (ρ : Fin k → ℂ) (i : Fin k) :
    Continuous (fun θ : Fin k → Angle => angularPoint ρ θ i) :=
  continuous_const.mul ((fourier 1).continuous.comp (continuous_apply i))

theorem continuous_angularEval (ρ : Fin k → ℂ) (P : P k) :
    Continuous (fun θ : Fin k → Angle => P.eval₂ (Int.castRingHom ℂ) (angularPoint ρ θ)) := by
  simp only [MvPolynomial.eval₂_eq']
  exact continuous_finsetSum _ fun e _ => continuous_const.mul
    (continuous_finsetProd _ fun i _ => (continuous_angularCoord ρ i).pow (e i))

theorem continuous_inversionEuler (ρ : Fin k → ℂ) (τ : ℂ)
    (hρ : ∀ α : ↥(parts k d 2), ‖τ‖*(∏ i, ‖ρ i‖^part α.val i) < 1) :
    Continuous (fun p : Angle × (Fin k → Angle) =>
      angularEuler (fun α : ↥(parts k d 2) => τ*inversionWeight (angularPoint ρ p.2) α) p.1) := by
  unfold angularEuler
  apply continuous_finsetProd
  intro α _
  have hc : Continuous (fun p : Angle × (Fin k → Angle) =>
      τ*inversionWeight (angularPoint ρ p.2) α*fourier 1 p.1) :=
    (continuous_const.mul (continuous_finsetProd _ fun i _ =>
      ((continuous_angularCoord ρ i).comp continuous_snd).pow _)).mul
      ((fourier 1).continuous.comp continuous_fst)
  refine (continuous_const.sub hc).inv₀ ?_
  intro p
  have hn : ‖fourier 1 p.1‖ = 1 := Circle.norm_coe _
  have hh : ‖τ*inversionWeight (angularPoint ρ p.2) α*fourier 1 p.1‖ < 1 := by
    rw [norm_mul,hn,mul_one,norm_mul,inversionWeight_norm]
    exact hρ α
  exact sub_ne_zero.mpr (fun h => (by simpa only [← h,norm_one] using hh : (1:ℝ) < 1).false)

def jointHaarIntegrand (d n : ℕ) (B : P k) (L : Fin k →₀ ℕ) (ρ : Fin k → ℂ) (τ : ℂ)
    (θ : Fin (k+1) → Angle) : ℂ :=
  let Y := angularPoint ρ (fun i => θ i.succ)
  angularEuler (fun α : ↥(parts k d 2) => τ*inversionWeight Y α) (θ 0) *
    fourier (-(n:ℤ)) (θ 0) * B.eval₂ (Int.castRingHom ℂ) Y *
    angularCharacter (fun i => -(L i:ℤ)) (fun i => θ i.succ)

theorem continuous_jointHaarIntegrand (n : ℕ) (B : P k) (L : Fin k →₀ ℕ) (ρ : Fin k → ℂ) (τ : ℂ)
    (hρ : ∀ α : ↥(parts k d 2), ‖τ‖*(∏ i, ‖ρ i‖^part α.val i) < 1) :
    Continuous (jointHaarIntegrand d n B L ρ τ) := by
  have htail : Continuous (fun θ : Fin (k+1) → Angle => fun i : Fin k => θ i.succ) :=
    continuous_pi fun i => continuous_apply i.succ
  let g (p : Angle × (Fin k → Angle)) :=
    angularEuler (fun α : ↥(parts k d 2) => τ*inversionWeight (angularPoint ρ p.2) α) p.1 *
      fourier (-(n:ℤ)) p.1 * B.eval₂ (Int.castRingHom ℂ) (angularPoint ρ p.2) *
      angularCharacter (fun i => -(L i:ℤ)) p.2
  have hG : Continuous g := (((continuous_inversionEuler ρ τ hρ).mul
    ((fourier (-(n:ℤ))).continuous.comp continuous_fst)).mul
    ((continuous_angularEval ρ B).comp continuous_snd)).mul
    ((angularCharacter_continuous _).comp continuous_snd)
  let s (θ : Fin (k+1) → Angle) : Angle × (Fin k → Angle) := (θ 0, fun i => θ i.succ)
  have hs : Continuous s := (continuous_apply 0).prodMk htail
  have he : jointHaarIntegrand d n B L ρ τ = g ∘ s := rfl
  rw [he]
  exact hG.comp hs

theorem layer_haar (n : ℕ) (B : P k) (L : Fin k →₀ ℕ) (ρ : Fin k → ℂ) (τ : ℂ)
    (hρ : ∀ α : ↥(parts k d 2), ‖τ‖*(∏ i, ‖ρ i‖^part α.val i) < 1) :
    (↑((PowerSeries.coeff n (Parts.nonSingletons k d)*B).coeff L):ℂ)*τ^n*(∏ i, ρ i^L i) =
      ∫ θ, jointHaarIntegrand d n B L ρ τ θ ∂angularHaar (Fin (k+1)) := by
  let f := jointHaarIntegrand d n B L ρ τ
  have hf := continuous_jointHaarIntegrand n B L ρ τ hρ
  rw [angularHaar_integral_cons hf]
  have hc : Continuous (fun p : Angle × (Fin k → Angle) => f (Fin.cons p.1 p.2)) := by
    apply hf.comp
    exact continuous_pi (Fin.cases continuous_fst (fun i => (continuous_apply i).comp continuous_snd))
  let _ : IsFiniteMeasure (angularHaar (Fin k)) := by unfold angularHaar; infer_instance
  have hi : Integrable (fun p : Angle × (Fin k → Angle) => f (Fin.cons p.1 p.2))
      (AddCircle.haarAddCircle.prod (angularHaar (Fin k))) :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_integral_swap hi]
  simp only [jointHaarIntegrand,Fin.cons_zero,Fin.cons_succ,integral_mul_const]
  have hinner (θ : Fin k → Angle) :
      (∫ p : Angle, angularEuler (fun α : ↥(parts k d 2) =>
        τ*inversionWeight (angularPoint ρ θ) α) p * fourier (-(n:ℤ)) p
        ∂AddCircle.haarAddCircle) =
          τ^n*(PowerSeries.coeff n (Parts.nonSingletons k d)).eval₂
            (Int.castRingHom ℂ) (angularPoint ρ θ) := by
    rw [← completeWeight_eq_integral_angularEuler]
    · rw [completeWeight_scale,eval_nonSingletons_coeff]
    · intro α
      rw [norm_mul,inversionWeight_norm]
      exact hρ α
  simp_rw [hinner,mul_assoc,integral_const_mul]
  simp_rw [← mul_assoc (eval₂ _ _ (PowerSeries.coeff n (Parts.nonSingletons k d))),
    ← MvPolynomial.eval₂_mul,integral_eval₂_angularPoint_mul_character]
  simp only [Int.coe_castRingHom]
  ring

/-- The spatial extraction sees only the count prefix when the extracted
total degree is at most twice the count cap. -/
theorem shift_haar (B : P k) (L : Fin k →₀ ℕ) (ρ : Fin k → ℂ) (hL : L.degree ≤ 2*d)
    (hρ : ∀ α : ↥(parts k d 2), ∏ i, ‖ρ i‖^part α.val i < 1) :
    (↑(((Parts.E k d)*B).coeff L):ℂ)*(∏ i, ρ i^L i) =
      ∫ θ, (∏ α : ↥(parts k d 2), (1-inversionWeight (angularPoint ρ θ) α)⁻¹) *
        B.eval₂ (Int.castRingHom ℂ) (angularPoint ρ θ) *
        angularCharacter (fun i => -(L i:ℤ)) θ ∂angularHaar (Fin k) := by
  let _ : IsFiniteMeasure (angularHaar (Fin k)) := by unfold angularHaar; infer_instance
  let Z (θ : Fin k → Angle) := B.eval₂ (Int.castRingHom ℂ) (angularPoint ρ θ) *
    angularCharacter (fun i => -(L i:ℤ)) θ
  let F (N : ℕ) (θ : Fin k → Angle) :=
    (∏ α : ↥(parts k d 2), ∑ j ∈ range (N+1), inversionWeight (angularPoint ρ θ) α^j)*Z θ
  let C := ∏ α : ↥(parts k d 2), (1-(∏ i, ‖ρ i‖^part α.val i))⁻¹
  let H (θ : Fin k → Angle) : ℝ := C*‖Z θ‖
  have hZ : Continuous Z := (continuous_angularEval ρ B).mul (angularCharacter_continuous _)
  have hm (N : ℕ) : AEStronglyMeasurable (F N) (angularHaar (Fin k)) := by
    apply Continuous.aestronglyMeasurable
    unfold F inversionWeight
    exact (continuous_finsetProd _ fun _ _ => continuous_finsetSum _ fun _ _ =>
      (continuous_finsetProd _ fun i _ => (continuous_angularCoord ρ i).pow _).pow _).mul hZ
  have hb (N : ℕ) : ∀ᵐ θ ∂angularHaar (Fin k), ‖F N θ‖ ≤ H θ := by
    apply ae_of_all
    intro θ
    change ‖(∏ α : ↥(parts k d 2), ∑ j ∈ range (N+1),
      inversionWeight (angularPoint ρ θ) α^j)*Z θ‖ ≤ C*‖Z θ‖
    rw [norm_mul,norm_prod]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply prod_le_prod₀ (fun _ _ => norm_nonneg _)
    intro α _
    have hp : 0 ≤ ∏ i, ‖ρ i‖^part α.val i := prod_nonneg fun _ _ => pow_nonneg (norm_nonneg _) _
    calc
      _ ≤ ∑ j ∈ range (N+1), ‖inversionWeight (angularPoint ρ θ) α^j‖ := norm_sum_le _ _
      _ ≤ _ := by
        simp only [norm_pow,inversionWeight_norm]
        simpa only [tsum_geometric_of_lt_one hp (hρ α)] using
          (summable_geometric_of_lt_one hp (hρ α)).sum_le_tsum (range (N+1))
            (fun j _ => pow_nonneg hp j)
  have hh : Integrable H (angularHaar (Fin k)) :=
    (hZ.norm.const_mul C).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hl (θ : Fin k → Angle) :
      Tendsto (fun N => F N θ) atTop
        (𝓝 ((∏ α : ↥(parts k d 2), (1-inversionWeight (angularPoint ρ θ) α)⁻¹)*Z θ)) := by
    apply Tendsto.mul_const
    apply tendsto_finsetProd
    intro α _
    have h : ‖inversionWeight (angularPoint ρ θ) α‖ < 1 :=
      (inversionWeight_norm ρ θ α).trans_lt (hρ α)
    exact (hasSum_geometric_of_norm_lt_one h).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have ht := tendsto_integral_of_dominated_convergence H hm hh hb (ae_of_all _ hl)
  have he : ∀ᶠ N in atTop, (∫ θ,F N θ ∂angularHaar (Fin k)) =
      (↑(((Parts.E k d)*B).coeff L):ℂ)*(∏ i, ρ i^L i) := by
    filter_upwards [eventually_ge_atTop (2*d)] with N hN
    have hcoeff := ((prefix_agrees (k:=k) N hN).mul
      (show Parts.AgreeThrough Finsupp.degree (2*d) B B from fun _ _ => rfl)) hL
    rw [hcoeff]
    simpa only [F,Z,truncSpatialEuler,MvPolynomial.eval₂_mul,MvPolynomial.eval₂_prod,
      Parts.geomPrefix,MvPolynomial.eval₂_sum,MvPolynomial.eval₂_pow,eval_inversionLetter,mul_assoc,
      Int.coe_castRingHom] using
      integral_eval₂_angularPoint_mul_character (Int.castRingHom ℂ) (truncSpatialEuler k d N*B) ρ L
  simpa only [Z,← mul_assoc] using tendsto_nhds_unique
    (tendsto_const_nhds.congr' (he.mono fun _ hn => hn.symm)) ht

end
end Foulkes.FixedScale.Spatial
