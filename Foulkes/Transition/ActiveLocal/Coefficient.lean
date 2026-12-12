import Foulkes.Transition.ActiveLocal.Inversion
import Foulkes.Transition.ActiveLocal.Perturbation
import Foulkes.Transition.ActiveLocal.Factors

namespace Foulkes.FixedScale.Transition.ActiveLocal

open Finset Foulkes.Finite Real MeasureTheory Spatial ActiveShell
open LargeBox (Phases cube)
open LargeBox.Saddle (chord)
open Spatial.Sample
open scoped Classical
noncomputable section

variable {r : ℕ} (x : Sample r)

def countInsertion (n b : ℕ) : Insertion r := fun ψ φ p =>
  chord (((x.n:ℝ)-(n:ℝ))*ψ) * ratio (Complex.exp x.u) ψ *
    singletons x.u ψ φ p * shell x.d b x.u ψ φ p

theorem countInsertion_eq (n b : ℕ) (hb : x.d ≤ b) (hn : x.n+x.d = n+b) :
    countInsertion x n b = insertion x.d b x.u := by
  have he : (x.n:ℝ)-(n:ℝ) = (b-x.d:ℕ) := by
    rw [Nat.cast_sub hb]
    have hf : (x.n:ℝ)+(x.d:ℝ) = (n:ℝ)+(b:ℝ) := by exact_mod_cast hn
    linarith
  funext ψ φ p
  unfold countInsertion insertion
  rw [he]

private theorem logAt_neg_full (hu : x.u < 0) {b : ℕ} (α : Atom (r+2) b) :
    logAt α x.u x.z.v < 0 :=
  add_neg_of_neg_of_nonpos hu (sum_nonpos fun i _ =>
    mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (x.z.neg i).le)

def fullEuler (b : ℕ) : ℝ :=
  ∏ α : Atom (r+2) b, (1-exp (logAt α x.u x.z.v))⁻¹

theorem fullEuler_pos (hu : x.u < 0) (b : ℕ) : 0 < fullEuler x b :=
  prod_pos fun α _ => inv_pos.mpr (sub_pos.mpr (exp_lt_one_iff.mpr (logAt_neg_full x hu α)))

def fullPressure (b : ℕ) : ℝ := ∑ α : Atom (r+2) b, binaryPotential (logAt α x.u x.z.v)

theorem fullEuler_eq_exp (hu : x.u < 0) (b : ℕ) : fullEuler x b = exp (fullPressure x b) := by
  rw [fullEuler,fullPressure,exp_sum]
  apply prod_congr rfl
  intro α _
  rw [binaryPotential,exp_neg,exp_log (sub_pos.mpr (exp_lt_one_iff.mpr (logAt_neg_full x hu α)))]

def fullPrefactor (n b : ℕ) : ℝ :=
  fullEuler x b * x.inversionLeading true * (x.z.scale true).det /
    (inversionNormalization (r:=r) true * exp (logRadiusAt x n))

theorem fullPrefactor_pos (hu : x.u < 0) (n b : ℕ) : 0 < fullPrefactor x n b :=
  div_pos (mul_pos (mul_pos (fullEuler_pos x hu b) (x.inversionLeading_pos true)) (x.z.scale_pos true))
    (mul_pos (inversionNormalization_pos true) (exp_pos _))

theorem inversionPrefactor_le_fullPrefactor (hu : x.u < 0) :
    x.inversionPrefactor true ≤ fullPrefactor x x.n x.d := by
  have hp : exp x.inversionPressure ≤ fullEuler x x.d := by
    rw [fullEuler_eq_exp x hu,exp_le_exp]
    unfold Sample.inversionPressure pressure fullPressure
    refine sum_le_sum_of_subset_of_nonneg (subset_univ _) ?_
    intro α _ _
    unfold binaryPotential
    exact neg_nonneg.mpr (log_nonpos
      (sub_pos.mpr (exp_lt_one_iff.mpr (logAt_neg_full x hu α))).le
      (sub_le_self _ (exp_pos _).le))
  have hr : x.inversionLogRadius true = logRadiusAt x x.n := rfl
  rw [Sample.inversionPrefactor,fullPrefactor,hr,exp_sub]
  have hh := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hp (x.inversionLeading_pos true).le)
    (x.z.scale_pos true).le) (mul_nonneg (inversionNormalization_pos (r:=r) true).le (exp_pos (logRadiusAt x x.n)).le)
  exact le_trans (le_of_eq (by simp only [div_eq_mul_inv,mul_inv_rev]; ring)) hh


private theorem phaseMean_eq (ψ : ℝ) (φ : Fin (r+2) → ℝ) :
    Box.phaseMean (parts (r+2) x.d 2) x.u (Saddle.pad x.z.v) ψ (Saddle.pad φ) =
      x.z.countMean*ψ+∑ i, x.w i*φ i := by
  let S := parts (r+2) x.d 2
  let f (α : Atom (r+2) x.d) := binaryDensity (logAt α x.u x.z.v)
  have h (α : Atom (r+2) x.d) :
      affineColorLog α ψ (Saddle.pad φ) * binaryDensity (affineColorLog α x.u (Saddle.pad x.z.v)) =
        ψ*f α + ∑ i, (part α i:ℝ)*f α*φ i := by
    rw [pad_logAt,pad_logAt,logAt,add_mul,sum_mul]
    congr 1
    exact sum_congr rfl (fun _ _ => by unfold f; ring)
  unfold Box.phaseMean
  simp_rw [h]
  rw [sum_add_distrib,← mul_sum,sum_comm (s:=S)]
  have hs (i : Fin (r+2)) :
      (∑ α ∈ S, (part α i:ℝ)*f α*φ i) = x.w i*φ i := by
    rw [← sum_mul]
    exact congrArg (fun a : ℝ => a*φ i) (x.z.eqs i)
  simp_rw [hs]
  change ψ*x.z.countMean+_ = _
  rw [mul_comm ψ]

private theorem complexEuler_div_realEuler (ψ : ℝ) (φ : Fin (r+2) → ℝ) :
    Box.complexEuler (parts (r+2) x.d 2) x.u (Saddle.pad x.z.v) ψ (Saddle.pad φ) /
      (Box.realEuler (parts (r+2) x.d 2) x.u (Saddle.pad x.z.v):ℂ) =
      ∏ α ∈ parts (r+2) x.d 2,
        ratio (exp (logAt α x.u x.z.v):ℂ) (logAt α ψ φ) := by
  rw [Box.complexEuler,Box.realEuler,Complex.ofReal_prod,← prod_div_distrib]
  apply prod_congr rfl
  intro α _
  simp only [Box.atomRadius,pad_logAt,ratio,chord,Complex.ofReal_inv,Complex.ofReal_sub,Complex.ofReal_one,
    div_eq_mul_inv,inv_inv,mul_comm]

private theorem inversionIntegrand_formula (V : Phases r) :
    x.inversionIntegrand true V =
      (∏ α ∈ parts (r+2) x.d 2, ratio (exp (logAt α x.u x.z.v):ℂ)
        (logAt α (x.psi true V) (x.phi true V))) *
      x.inversionWeylRatio true (x.phi true V) * x.inversionSingletonRatio true (x.phi true V) *
      chord (-((x.n:ℝ)*x.psi true V+∑ i,(x.L i:ℝ)*x.phi true V i)) := by
  let ψ := x.psi true V
  let φ := x.phi true V
  let mean := Box.phaseMean (parts (r+2) x.d 2) x.u (Saddle.pad x.z.v) ψ (Saddle.pad φ)
  have hp : x.inversionPhase true V-mean = -((x.n:ℝ)*ψ+∑ i,(x.L i:ℝ)*φ i) := by
    unfold mean inversionPhase
    rw [phaseMean_eq x]
    simp only [ite_true,w,add_mul,one_mul,sum_add_distrib]
    ring
  have he : Complex.exp (-(Complex.I*(mean:ℂ))) *
      Complex.exp (Complex.I*(x.inversionPhase true V:ℂ)) =
      chord (-((x.n:ℝ)*ψ+∑ i,(x.L i:ℝ)*φ i)) := by
    rw [chord,← hp,← Complex.exp_add]
    congr 1
    push_cast
    ring
  unfold inversionIntegrand
  rw [show x.z.localLog true V =
    Box.centeredLog (parts (r+2) x.d 2) x.u (Saddle.pad x.z.v) ψ (Saddle.pad φ) from rfl,
    Box.exp_centeredLog x.z.atom_lt,complexEuler_div_realEuler x,← he]
  ring

private theorem fullNormalizedEuler_split (b : ℕ) (hb : x.d ≤ b) (hd : 1 ≤ x.d)
    (ψ : ℝ) (φ : Fin (r+2) → ℝ) :
    (∏ α : Atom (r+2) b, ratio (exp (logAt α x.u x.z.v):ℂ) (logAt α ψ φ)) =
      (∏ α ∈ parts (r+2) x.d 2, ratio (exp (logAt α x.u x.z.v):ℂ) (logAt α ψ φ)) *
      ratio (Complex.exp x.u) ψ * singletons x.u ψ φ (base x.z.v) *
      shell x.d b x.u ψ φ (base x.z.v) := by
  let f (a : Fin (r+2) → ℕ) :=
    ratio (exp (x.u+∑ i, (a i:ℝ)*x.z.v i):ℂ) (ψ+∑ i, (a i:ℝ)*φ i)
  change (∏ α : Atom (r+2) b, f (part α)) = (∏ α ∈ parts (r+2) x.d 2, f (part α)) * _ * _ * _
  rw [prod_split_atoms hd hb f]
  have hf₀ : f 0 = ratio (Complex.exp x.u) ψ := by simp [f,Complex.ofReal_exp]
  have hf₁ (i : Fin (r+2)) :
      f (Pi.single i 1) = ratio (Complex.exp (x.u+base x.z.v i)) (ψ+φ i) := by
    have he (v : Fin (r+2) → ℝ) : (∑ j, (((Pi.single i (1:ℕ) : Fin (r+2) → ℕ) j : ℕ):ℝ)*v j) = v i := by
      rw [sum_eq_single i]
      · simp
      · intro j _ hj
        simp [Pi.single_eq_of_ne hj]
      · simp
    simp only [f,he,base,Complex.ofReal_exp,Complex.ofReal_add]
  have hf₂ (α : Atom (r+2) b) :
      f (part α) = ratio (deformed x.u (base x.z.v) α) (logAt α ψ φ) := by
    simp only [f,deformed,base,logAt,Complex.ofReal_exp,Complex.ofReal_add,Complex.ofReal_sum,
      Complex.ofReal_mul,Complex.ofReal_natCast]
  simp_rw [hf₀,hf₁,hf₂,singletons,shell]

private theorem fullEuler_times_normalized (hu : x.u < 0) (b : ℕ)
    (ψ : ℝ) (φ : Fin (r+2) → ℝ) :
    (fullEuler x b:ℂ) * (∏ α : Atom (r+2) b,
        ratio (exp (logAt α x.u x.z.v):ℂ) (logAt α ψ φ)) =
      ∏ α : Atom (r+2) b, (1-(exp (logAt α x.u x.z.v):ℂ)*chord (logAt α ψ φ))⁻¹ := by
  simp only [fullEuler,Complex.ofReal_prod,Complex.ofReal_inv,Complex.ofReal_sub,Complex.ofReal_one,
    ← prod_mul_distrib]
  apply prod_congr rfl
  intro α _
  have h : (1:ℂ)-(exp (logAt α x.u x.z.v):ℂ) ≠ 0 := by
    simpa using Complex.ofReal_ne_zero.mpr (sub_pos.mpr (exp_lt_one_iff.mpr (logAt_neg_full x hu α))).ne'
  rw [ratio,div_eq_mul_inv,← mul_assoc,inv_mul_cancel₀ h,one_mul]

theorem fullContour_scaled (hu : x.u < 0) {n b : ℕ} (hb : x.d ≤ b) (hd : 1 ≤ x.d)
    (V : Phases r) :
    fullContour x n b (x.z.scale true V) =
      ((fullEuler x b*x.inversionLeading true:ℝ):ℂ) *
      (x.inversionIntegrand true V *
        countInsertion x n b (x.psi true V) (x.phi true V) (base x.z.v)) := by
  let ψ := x.psi true V
  let φ := x.phi true V
  rw [fullContour_formula]
  change (∏ α : Atom (r+2) b, (1-(exp (logAt α x.u x.z.v):ℂ)*chord (logAt α ψ φ))⁻¹) *
    inversionWeyl true (x.inversionPoint φ) * inversionSingletons true (x.inversionPoint φ) *
    chord (-((n:ℝ)*ψ+∑ i,(x.L i:ℝ)*φ i)) = _
  rw [← fullEuler_times_normalized x hu,fullNormalizedEuler_split x b hb hd,
    inversionIntegrand_formula x, countInsertion, inversionWeylRatio, inversionSingletonRatio,
    Complex.ofReal_mul, inversionLeading, Complex.ofReal_mul]
  have hφ : chord (-((x.n:ℝ)*ψ+∑ i,(x.L i:ℝ)*φ i)) * chord (((x.n:ℝ)-(n:ℝ))*ψ) =
      chord (-((n:ℝ)*ψ+∑ i,(x.L i:ℝ)*φ i)) := by
    rw [chord,chord,chord,← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [← hφ]
  simp only [ψ,φ]
  have hW := Complex.ofReal_ne_zero.mpr (x.inversionWeyl_pos true).ne'
  have hS := Complex.ofReal_ne_zero.mpr (x.inversionSingletons_pos true).ne'
  field_simp [hW,hS]

private theorem fullKernel_scaled (hu : x.u < 0) {n b : ℕ} (hb : x.d ≤ b) (hd : 1 ≤ x.d)
    (V : Phases r) :
    (cube (r+3)).indicator (fullContour x n b) (x.z.scale true V) =
      ((fullEuler x b*x.inversionLeading true:ℝ):ℂ) * insertedKernel x (countInsertion x n b) V := by
  have he (v : Phases r) : v ∈ cube (r+3) ↔
      v 0 ∈ Set.Ioc (-π) π ∧ (fun i => v i.succ) ∈ cube (r+2) := by
    simp only [cube,Set.mem_pi,Set.mem_univ,forall_const,Fin.forall_fin_succ]
  have hmem : (x.z.scale true V) ∈ cube (r+3) ↔ V ∈ x.inversionDomain true := he _
  by_cases hv : V ∈ x.inversionDomain true
  · rw [Set.indicator_of_mem (hmem.mpr hv),insertedKernel,inversionKernel,Set.indicator_of_mem hv,
      ite_eq_left rfl,mul_one]
    exact fullContour_scaled x hu hb hd V
  rw [Set.indicator_of_notMem (fun hh => hv (hmem.mp hh)),insertedKernel,inversionKernel,
    Set.indicator_of_notMem hv,zero_mul,mul_zero]

/-- Fourier inversion for the true multiplicity at the non-singleton saddle.
The degree cap and the extracted count can change independently. -/
theorem M_eq_inserted (q : Configuration r) (hq : q.Legal) (hu : x.u < 0)
    {n b : ℕ} (hn : q.a ≤ n) (hb : q.a ≤ b) (hd : x.d ≤ b) (hd₁ : 1 ≤ x.d)
    (hL : ∀ i, x.L i = q.rows i.succ+weightStaircase (r+2) i) :
    q.M n b = fullPrefactor x n b * (∫ V, insertedKernel x (countInsertion x n b) V).re := by
  let f := (cube (r+3)).indicator (fullContour x n b)
  have hm : MeasurableSet (cube (r+3)) :=
    MeasurableSet.pi Set.countable_univ (fun _ _ => measurableSet_Ioc)
  have hf : AEStronglyMeasurable f MeasureTheory.volume :=
    ((continuous_fullContour x hu n b).measurable.indicator hm).aestronglyMeasurable
  have hdet := x.z.scale_pos true
  have he := LargeBox.anisotropic_integral (μ:=MeasureTheory.volume) hdet.ne' hf
  have hphys : (∫ V, f V) =
      ((2*π)^(r+3):ℝ) • ((q.M n b:ℂ)*(exp (logRadiusAt x n):ℂ)) := by
    change (∫ V, (cube (r+3)).indicator (fullContour x n b) V) = _
    rw [integral_indicator hm,M_physical x q hq hu hn hb hL]
  change (∫ V, (cube (r+3)).indicator (fullContour x n b) (x.z.scale true V)) = _ at he
  simp_rw [fullKernel_scaled x hu hd hd₁,integral_const_mul,abs_of_pos (inv_pos.mpr hdet),
    hphys,Complex.real_smul] at he
  have hh := congrArg Complex.re he
  simp only [← Complex.ofReal_mul,Complex.re_ofReal_mul,Complex.ofReal_re] at hh
  have hnorm : inversionNormalization (r:=r) true = (2*π)^(r+3) := rfl
  unfold fullPrefactor
  rw [hnorm]
  field_simp
  field_simp at hh
  nlinarith only [hh]

theorem M_eq_shellInsertion (q : Configuration r) (hq : q.Legal) (hu : x.u < 0)
    {n b : ℕ} (hn : q.a ≤ n) (hb : q.a ≤ b) (hd : x.d = q.a)
    (hcount : x.n+x.d = n+b)
    (hL : ∀ i, x.L i = q.rows i.succ+weightStaircase (r+2) i) :
    q.M n b = fullPrefactor x n b *
      (∫ V, insertedKernel x (insertion x.d b x.u) V).re := by
  rw [M_eq_inserted x q hq hu hn hb (hd ▸ hb) (hd ▸ (by have := q.a_ge_two; omega)) hL,
    countInsertion_eq x n b (hd ▸ hb) hcount]

end
end Foulkes.FixedScale.Transition.ActiveLocal
