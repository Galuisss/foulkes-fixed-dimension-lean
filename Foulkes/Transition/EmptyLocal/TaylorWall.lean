import Foulkes.Transition.EmptyLocal.KeptWall
import Foulkes.Transition.EmptyLocal.CentralDomain

namespace Foulkes.FixedScale.Transition.EmptyLocal

open Finset Real Equiv Spatial Spatial.Sample Walls
open LargeBox (Phases)
open LargeBox.Saddle (chord)
open scoped Classical
noncomputable section

variable {r : ℕ}

def singletonCost : ℝ := 1+12*exp 1

theorem singletonCost_pos : 0 < singletonCost := by unfold singletonCost; positivity

def chamberSingletonRatio (ν φ : Fin (r+2) → ℝ) (p : Fin (r+2) → ℂ) : ℂ :=
  inversionSingletons true (leg φ p) / (singletonsAt ν:ℂ)

theorem norm_chamberSingletonRatio_le {ν b φ : Fin (r+2) → ℝ}
    (hν : ∀ i, ν i < 0) (hb : ∀ i, 0 < b i) (hb₁ : ∀ i, b i ≤ 1)
    (hSlack : ∀ i, b i ≤ 2*slack ν i)
    {p : Fin (r+2) → ℂ} (hp : p ∈ disk ν b 1) {H : ℝ}
    (hH : 1 ≤ H) (hφ : ∀ i, |φ i| ≤ 2*H*b i) :
    ‖chamberSingletonRatio ν φ p‖ ≤ (singletonCost*H)^(r+2) := by
  have h (i : Fin (r+2)) : ‖1-leg φ p i‖ ≤ singletonCost*H*slack ν i := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (exp (ν i):ℂ) _).trans ?_
    have hs := slack_pos hν i
    rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,norm_eq_abs,
      show (1-exp (ν i)) = slack ν i from rfl,abs_of_pos hs,norm_sub_rev]
    have ht := leg_boundAt hb hb₁ hp hH hφ i
    unfold span at ht
    have he : exp (ν i)*b i ≤ 2*slack ν i :=
      (mul_le_of_le_one_left (hb i).le (exp_le_one_iff.mpr (hν i).le)).trans (hSlack i)
    unfold singletonCost
    calc
      _ ≤ H*slack ν i+(6*exp 1*H)*(2*slack ν i) :=
        add_le_add (le_mul_of_one_le_left hs.le hH)
          (ht.trans (mul_le_mul_of_nonneg_left he (by positivity)))
      _ = _ := by ring
  have ht := prod_le_prod₀ (s := univ) (fun i _ => norm_nonneg (1-leg φ p i)) (fun i _ => h i)
  unfold chamberSingletonRatio
  rw [norm_div,Complex.norm_real,norm_eq_abs,abs_of_pos (singletonsAt_pos hν),
    div_le_iff₀ (singletonsAt_pos hν)]
  simpa only [inversionSingletons,singletonsAt,ite_true,norm_prod,prod_mul_distrib,prod_const,
    card_univ,Fintype.card_fin,slack,mul_pow] using ht

theorem chamberSingletonRatio_relabel (x : Sample r) (ν : Fin (r+2) → ℝ)
    (σ : Perm (Fin (r+2))) (v : Phases r) :
    chamberSingletonRatio ν (x.phi false v) (base ν ∘ σ) =
      chamberSingletonRatio ν (x.phi false (x.orbit false σ v)) (base ν) := by
  have he : leg (x.phi false v) (base ν ∘ σ) =
      leg (x.phi false v ∘ σ.symm) (base ν) ∘ σ := by
    funext i
    simp [leg,base]
  rw [chamberSingletonRatio,chamberSingletonRatio,he,singleton_relabel,orbit_phi]

/-- The actual Taylor correction on the central angles, with its complete
Weyl and singleton numerators. The amplitude already includes the padded Gaussian. -/
def taylorCorrection (x : Sample r) (ν : Fin (r+2) → ℝ)
    (G : Subgroup (Perm (Fin (r+2)))) (R : ℝ) (F : ChamberAmplitude r) : Phases r → ℂ :=
  ((x.inversionDomain false) ∩ centralDomain x G R).indicator fun v =>
    F v (base ν) * chamberSingletonRatio ν (x.phi false v) (base ν) *
      inversionWeyl true (leg (x.phi false v) (base ν)) / (weylAt ν:ℂ)

def taylorErrorSize (r : ℕ) (ε : ℝ) : ℝ :=
  ε*phaseCost^wallDegree r*singletonCost^(r+2)

/-- A holomorphic scalar correction on the shrinking disk gives the full
Weyl error after both spatial polynomial factors are inserted. -/
def taylor_wallControl (x : Sample r) (ν : Fin (r+2) → ℝ)
    (G : Subgroup (Perm (Fin (r+2)))) (R : ℝ) (F : ChamberAmplitude r) (δ ε : ℝ)
    (hε : 0 ≤ ε) (hν : StrictAnti ν) (hn : ∀ i, ν i < 0)
    (hSlack : ∀ i, slack ν i ≤ 2*slack x.z.v i)
    (hSlack' : ∀ i, slack x.z.v i ≤ 2*slack ν i)
    (hNear : ∀ i j, i < j → dividedGap ν (slack x.z.v) (i,j) ≤ δ → swap i j ∈ G)
    (hF : ∀ v ∈ x.inversionDomain false ∩ centralDomain x G R, ∀ σ : G,
      F v (base ν ∘ σ.val) = F (x.orbit false σ.val v) (base ν))
    (hi : ∀ v, x.Inside (1+‖v‖^2) (x.phi false v))
    (hSubset : ∀ v : Phases r, ∀ σ : G,
      disk (ν ∘ σ.val) (slack x.z.v ∘ σ.val) (δ/(1+‖v‖^2)) ⊆ disk ν (slack x.z.v) 1)
    (hDisk : ∀ v ∈ x.inversionDomain false ∩ centralDomain x G R, ∀ σ : G,
      ∀ p ∈ disk (ν ∘ σ.val) (slack x.z.v ∘ σ.val) (δ/(1+‖v‖^2)),
        DifferentiableAt ℂ (F v) p ∧
          ‖F v p‖ ≤ ε/(1+‖v‖^2)^((r+3)+2*wallDegree r+(r+2))) :
    WallControlAt x ν (taylorCorrection x ν G R F) δ (taylorErrorSize r ε) := by
  let F' : ChamberAmplitude r := fun v p =>
    if v ∈ centralDomain x G R then F v p*chamberSingletonRatio ν (x.phi false v) p else 0
  refine ⟨G,chamberError x ∅ F' 0,?_,?_,hNear,?_⟩
  · intro v hv
    rw [taylorCorrection,Set.indicator_of_notMem (fun h => hv h.1)]
  · refine chamberError_orbit x ν ∅ G F' 0 _ (by simp) ?_ (by simp) ?_
    · intro v hv σ
      by_cases hV : v ∈ centralDomain x G R
      · have ho := (centralDomain_orbit x G R σ v).mpr hV
        simp only [F',ite_eq_left hV,ite_eq_left ho,hF v ⟨hv,hV⟩ σ,chamberSingletonRatio_relabel]
      · have ho : x.orbit false σ.val v ∉ centralDomain x G R := fun hh =>
          hV ((centralDomain_orbit x G R σ v).mp hh)
        simp only [F',ite_eq_right hV,ite_eq_right ho]
    · intro v hv
      by_cases hV : v ∈ centralDomain x G R
      · rw [taylorCorrection,Set.indicator_of_mem (show v ∈ x.inversionDomain false ∩ centralDomain x G R from ⟨hv,hV⟩)]
        simp [chamberError,F',hV]
      · rw [taylorCorrection,Set.indicator_of_notMem (fun h => hV h.2)]
        simp [chamberError,F',hV]
  · intro v hv σ p hp
    by_cases hV : v ∈ centralDomain x G R
    · obtain ⟨hD,hBound⟩ := hDisk v ⟨hv,hV⟩ σ p hp
      have hW : DifferentiableAt ℂ (fun p => inversionWeyl true (leg (x.phi false v) p)) p := by
        simp_rw [← edges_prod]
        unfold leg chord
        fun_prop
      have hS : DifferentiableAt ℂ (chamberSingletonRatio ν (x.phi false v)) p := by
        unfold chamberSingletonRatio
        simp only [inversionSingletons,ite_true,leg,chord]
        fun_prop
      have hEq : chamberError x ∅ F' 0 v = fun p =>
          F v p*chamberSingletonRatio ν (x.phi false v) p*inversionWeyl true (leg (x.phi false v) p) := by
        funext p
        simp [chamberError,F',hV]
      rw [hEq]
      refine ⟨(hD.mul hS).mul hW,?_⟩
      let b := slack x.z.v
      let H := 1+‖v‖^2
      let J := wallDegree r
      have hH : 0 < H := by unfold H; positivity
      have hH₁ : 1 ≤ H := le_add_of_nonneg_right (sq_nonneg _)
      have hb := slack_pos x.z.neg
      have hb₁ (i : Fin (r+2)) : b i ≤ 1 := sub_le_self _ (exp_pos _).le
      have hdisk := hSubset v σ hp
      have he := norm_chamberSingletonRatio_le hn hb hb₁ hSlack' hdisk hH₁ (hi v)
      have hw := norm_weyl_leg_le hν hn hb hb₁ x.slack_mono hSlack hdisk hH₁ (hi v)
      simp only [norm_mul]
      refine (mul_le_mul (mul_le_mul hBound he (norm_nonneg _) (div_nonneg hε (pow_nonneg hH.le _)))
        hw (norm_nonneg _)
        (mul_nonneg (div_nonneg hε (pow_nonneg hH.le _))
          (pow_nonneg (mul_nonneg singletonCost_pos.le hH.le) _))).trans_eq ?_
      change ε/H^((r+3)+2*J+(r+2)) * (singletonCost*H)^(r+2) * ((phaseCost*H)^J*spanAt ν b) =
        ε*phaseCost^J*singletonCost^(r+2)/H^((r+3)+J)*spanAt ν b
      have hN : H ≠ 0 := hH.ne'
      rw [show (r+3)+2*J+(r+2) = ((r+3)+J)+(r+2)+J by omega,
        pow_add H (((r+3)+J)+(r+2)) J,pow_add H ((r+3)+J) (r+2),mul_pow,mul_pow]
      field_simp [pow_ne_zero _ hN]
    · have hEq : chamberError x ∅ F' 0 v = fun _ => 0 := by
        funext p
        simp [chamberError,F',hV]
      rw [hEq]
      refine ⟨differentiableAt_const _,?_⟩
      rw [norm_zero]
      have hs : 0 ≤ spanAt ν (slack x.z.v) :=
        prod_nonneg fun _ _ => mul_nonneg (exp_pos _).le (slack_pos x.z.neg _).le
      unfold taylorErrorSize
      have hC := phaseCost_pos
      have hS := singletonCost_pos
      positivity

/-- At the mixed center the scalar Taylor correction is exactly the
difference between the physical central derivative and its primary amplitude. -/
theorem taylorCorrection_eq_sub (x : Sample r) (ν : Fin (r+2) → ℝ)
    (G : Subgroup (Perm (Fin (r+2)))) (R : ℝ) (F : ChamberAmplitude r) (A : Phases r → ℂ)
    (q : Configuration r) (J : ℕ) (t S ω : ℝ)
    (hF : ∀ v ∈ x.inversionDomain false ∩ centralDomain x G R,
      F v (base ν) = (actualAmplitudeAt x ν q J t S ω v-A v)*padding (v 0)) :
    taylorCorrection x ν G R F =
      (centralDomain x G R).indicator (actualKernelAt x ν q J t S ω) -
        (centralDomain x G R).indicator (fullPrimaryKernelAt x ν A) := by
  funext v
  rw [Pi.sub_apply]
  unfold taylorCorrection
  by_cases hU : v ∈ centralDomain x G R
  · rw [Set.indicator_of_mem hU,Set.indicator_of_mem hU,actualKernelAt_apply,fullPrimaryKernelAt]
    by_cases hD : v ∈ x.inversionDomain false
    · rw [Set.indicator_of_mem (show v ∈ x.inversionDomain false ∩ centralDomain x G R from ⟨hD,hU⟩),Set.indicator_of_mem hD,Set.indicator_of_mem hD,hF v ⟨hD,hU⟩]
      have he : leg (x.phi false v) (base ν) = mixedPoint ν (x.phi false v) := by
        funext i
        simp only [leg,mixedPoint,base,LargeBox.Saddle.chord,Complex.ofReal_exp]
      rw [chamberSingletonRatio,he]
      simp only [singletonRatioAt,Sample.padding,Bool.false_eq_true,ite_false,padding]
      ring
    · rw [Set.indicator_of_notMem (fun h => hD h.1),Set.indicator_of_notMem hD,Set.indicator_of_notMem hD,sub_zero]
  · rw [Set.indicator_of_notMem (fun h => hU h.2),Set.indicator_of_notMem hU,Set.indicator_of_notMem hU,sub_zero]

/-- The absolute central remainder is isolated before either Weyl factor,
even when the Taylor amplitude agrees with the differentiated contour only
up to a rapidly decaying error. -/
theorem actualCentral_sub_primary_sub_taylor_eq (x : Sample r) (ν : Fin (r+2) → ℝ)
    (G : Subgroup (Perm (Fin (r+2)))) (R : ℝ) (F : ChamberAmplitude r) (A : Phases r → ℂ)
    (q : Configuration r) (J : ℕ) (t S ω : ℝ) :
    (centralDomain x G R).indicator (actualKernelAt x ν q J t S ω) -
      (centralDomain x G R).indicator (fullPrimaryKernelAt x ν A) -
      taylorCorrection x ν G R F =
    taylorCorrection x ν G R (fun v p =>
      (actualAmplitudeAt x ν q J t S ω v-A v)*padding (v 0)-F v p) := by
  rw [← taylorCorrection_eq_sub x ν G R (fun v _ => (actualAmplitudeAt x ν q J t S ω v-A v)*
    padding (v 0)) A q J t S ω (fun _ _ => rfl)]
  funext v
  rw [Pi.sub_apply]
  unfold taylorCorrection
  by_cases hv : v ∈ x.inversionDomain false ∩ centralDomain x G R
  · simp only [Set.indicator_of_mem hv]
    ring
  · simp [hv]

end
end Foulkes.FixedScale.Transition.EmptyLocal
