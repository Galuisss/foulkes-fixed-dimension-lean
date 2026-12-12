import Foulkes.Transition.EmptyExpansion.Series
import Foulkes.Transition.EmptyTails.Kernel

namespace Foulkes.FixedScale.Transition.EmptyExpansion

open Filter Topology Finset Set Real CountCurve EmptyCenter EmptyMoments EmptyTaylor
open scoped BigOperators Classical
noncomputable section

/-- With a fixed Taylor degree, the true negative derivative and the full
inserted expansion differ by an arbitrary inverse power of the real pressure. -/
theorem norm_negativeDerivativeKernel_sub_inserted_le (r k : ℕ) {δ ε P D N : ℝ}
    (hδ : 0 < δ) (hε : 0 < ε) (hε' : ε < 1/16)
    (hk : N+D+((4*(r+3)+4:ℕ)+ε/2)+1 ≤ (2*ε)*(k+1)) :
    ∀ᶠ a : ℝ in atTop, ∀ (q : Configuration r) (t : ℝ) (p : Fin (r+2) → ℂ) (s ξ : ℝ),
      (q.a:ℝ) = a → q.b ≤ 2*q.a^2 → t ∈ Icc (0:ℝ) 1 → s ≤ (1-2*δ)*a →
      ξ = interpolatedCountTilt q.a q.b (p 0).re t s →
      interpolatedCountMean q.a q.b (fun i => exp (p i).re) t ξ = s →
      a^(-P) ≤ 1-exp (p 0).re →
      emptyCountPole q (radii p) ξ (a^(-ε/2)) →
      (∃ R > 0, diskAdmissible q.a p ξ R ∧ diskAdmissible q.b p ξ R) →
      let L := mixedAxisPressure q (p 0).re t s
      let K := mixedColorPressure q t (fun i => exp (p i).re) ξ
      let F := insertionMultiplier q (p 0) s ξ t
      let G := multiplier q (p 0) s ξ t
      let ρ := a^(1/2+4*ε)
      DifferentiableOn ℂ F (Metric.closedBall 0 ρ) →
      DifferentiableOn ℂ G (Metric.closedBall 0 ρ) →
      (∀ w ∈ Metric.sphere (0:ℂ) ρ, ‖F w‖ ≤ a^D) →
      (∀ w ∈ Metric.sphere (0:ℂ) ρ, ‖G w‖ ≤ a^D) →
      ‖Complex.exp (axisPressure q (p 0) s t-(s:ℂ)*ξ)‖ ≤ exp 1*exp (L-s*ξ) →
      ‖negativeDerivativeKernel q (emptyCountCutoff q.a δ) t (radii p) -
        Complex.exp (mixedPressure q t s ξ p-(s:ℂ)*ξ)*inserted q t s ξ p k‖ ≤
          a^(-N)*exp (L+K-s*ξ) := by
  let C : ℝ := ((4*(r+3)+4:ℕ)+ε/2)
  let E := N+D+C+1
  have hK : E ≤ (2*ε)*(k+1) := hk
  let B : ℝ := 1+exp 1*(4+2*((k:ℝ)+1))
  have hsep : ∀ᶠ a : ℝ in atTop, 2 ≤ a^(2*ε) :=
    (tendsto_rpow_atTop (show 0 < 2*ε by positivity)).eventually (eventually_ge_atTop 2)
  have htail := (eventually_all_finset (range (k+1))).2 (fun m _ =>
    emptyCount_centeredMoment_tail r hδ hε hε' (N+D+1) m)
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop B,hsep,htail,
    norm_negativeDerivativeKernel_sub_window_le r (P:=P) hδ hε hε' (N+1)]
    with a ha hB hsep htail houter
  intro q t p s ξ hqa hb ht hs hξ hstat haxis hp hDisk
  dsimp only
  intro hF hG hbF hbG haxisExp
  let L := mixedAxisPressure q (p 0).re t s
  let K := mixedColorPressure q t (fun i => exp (p i).re) ξ
  let F := insertionMultiplier q (p 0) s ξ t
  let G := multiplier q (p 0) s ξ t
  let T := emptyCountWindow q.a δ ε s
  let c := emptyCountColorTerm q t (radii p) ξ
  let d := emptyCountColorDerivativeTerm q t (radii p) ξ
  let X := Complex.exp (axisPressure q (p 0) s t-(s:ℂ)*ξ)
  let U := a^(-(N+1))
  have ha₀ : 0 < a := zero_lt_one.trans_le ha
  have hrad (i : Fin (r+2)) : ‖radii p i‖ = exp (p i).re := Complex.norm_exp _
  have hsR (j : ℕ) (hj : j ∈ T) : |(j:ℝ)-s| ≤ a^(1/2+2*ε) := by
    have h := (mem_filter.mp hj).2
    rwa [hqa] at h
  have hsT (j : ℕ) (hj : j ∈ T) : j ≤ q.a := by
    have hJ : emptyCountCutoff q.a δ ≤ q.a := emptyCountCutoff_le q.a hδ.le
    exact (Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hj).1)).trans hJ
  have hAbs : (∑ j ∈ T, (‖c j‖+‖d j‖)) ≤ a^C*exp K := by
    have h := sum_norm_emptyCountWindow_le (δ:=δ) (s:=s) q t (radii p) ht hb hε (by rwa [hqa])
    rw [hqa] at h
    simpa only [hrad] using h
  have hAbs₁ : (∑ j ∈ T, ‖c j‖) ≤ a^C*exp K :=
    (sum_le_sum fun _ _ => le_add_of_nonneg_right (norm_nonneg _)).trans hAbs
  have hAbs₂ : (∑ j ∈ T, ‖d j‖) ≤ a^C*exp K :=
    (sum_le_sum fun _ _ => le_add_of_nonneg_left (norm_nonneg _)).trans hAbs
  have htail' (m : ℕ) (hm : m ≤ k) :
      ((Summable fun j : ℕ => ‖((j:ℂ)-s)^m*c j‖) ∧
        Summable (fun j : ℕ => ‖((j:ℂ)-s)^m*d j‖)) ∧
      ((∑' j : {j // j ∉ T}, ‖((j.val:ℂ)-s)^m*c j.val‖) ≤ a^(-(N+D+1))*exp K ∧
        (∑' j : {j // j ∉ T}, ‖((j.val:ℂ)-s)^m*d j.val‖) ≤ a^(-(N+D+1))*exp K) := by
    have h := htail m (mem_range.mpr (Nat.lt_succ_of_le hm)) q t (radii p) ξ s
      hqa hb ht hs (by simpa only [hrad] using hstat) hp
    simp only [hrad] at h
    refine ⟨h.1, ?_⟩
    have hC : Summable (fun j : {j // j ∉ T} => ‖((j.val:ℂ)-s)^m*c j.val‖) := h.1.1.subtype _
    have hD' : Summable (fun j : {j // j ∉ T} => ‖((j.val:ℂ)-s)^m*d j.val‖) := h.1.2.subtype _
    exact ⟨(hC.tsum_le_tsum (fun _ => le_add_of_nonneg_right (norm_nonneg _)) (hC.add hD')).trans h.2,
      (hD'.tsum_le_tsum (fun _ => le_add_of_nonneg_left (norm_nonneg _)) (hC.add hD')).trans h.2⟩
  have hRate₁ : a^D*a^(-E)*a^C = U := by
    rw [← rpow_add ha₀,← rpow_add ha₀]
    change _ = a^(-(N+1))
    congr 1
    unfold E
    ring
  have hRate₂ : a^D*a^(-(N+D+1)) = U := by
    rw [← rpow_add ha₀]
    change _ = a^(-(N+1))
    congr 1
    ring
  have hF' : ‖(∑ j ∈ T, F ((j:ℂ)-s)*c j)-pair k F (moment s c)‖ ≤
      (2+((k:ℝ)+1))*U*exp K := by
    refine (norm_pair_power ha hε hsep hK (rpow_nonneg ha₀.le _) hF hbF hsR hAbs₁
      (fun n hn => (htail' n hn).1.1) (fun n hn => (htail' n hn).2.1)).trans_eq ?_
    calc
      _ = 2*(a^D*a^(-E)*a^C)*exp K+((k:ℝ)+1)*(a^D*a^(-(N+D+1)))*exp K := by ring
      _ = _ := by rw [hRate₁,hRate₂]; ring
  have hG' : ‖(∑ j ∈ T, G ((j:ℂ)-s)*d j)-pair k G (moment s d)‖ ≤
      (2+((k:ℝ)+1))*U*exp K := by
    refine (norm_pair_power ha hε hsep hK (rpow_nonneg ha₀.le _) hG hbG hsR hAbs₂
      (fun n hn => (htail' n hn).1.2) (fun n hn => (htail' n hn).2.2)).trans_eq ?_
    calc
      _ = 2*(a^D*a^(-E)*a^C)*exp K+((k:ℝ)+1)*(a^D*a^(-(N+D+1)))*exp K := by ring
      _ = _ := by rw [hRate₁,hRate₂]; ring
  obtain ⟨R,hR,hdisk₀,hdisk₁⟩ := hDisk
  have hFull : X*(pair k F (moment s c)-pair k G (moment s d)) =
      Complex.exp (mixedPressure q t s ξ p-(s:ℂ)*ξ)*inserted q t s ξ p k := by
    rw [show pair k F (moment s c)-pair k G (moment s d) =
      Complex.exp (pressure q t ξ p)*inserted q t s ξ p k from
      full_series q t p s ξ hR hdisk₀ hdisk₁ k]
    unfold X
    rw [← mul_assoc,← Complex.exp_add,mixedPressure_eq]
    congr 2
    unfold axisPressure pressure radii
    ring
  have hWindow : ‖windowSum q t p T -
      Complex.exp (mixedPressure q t s ξ p-(s:ℂ)*ξ)*inserted q t s ξ p k‖ ≤
      exp 1*(4+2*((k:ℝ)+1))*U*exp (L+K-s*ξ) := by
    rw [← hFull,window_eq q t p s ξ T hsT,← mul_sub,norm_mul]
    let Af := ∑ j ∈ T, F ((j:ℂ)-s)*c j
    let Ag := ∑ j ∈ T, G ((j:ℂ)-s)*d j
    let Bf := pair k F (moment s c)
    let Bg := pair k G (moment s d)
    change ‖X‖ * ‖(Af-Ag)-(Bf-Bg)‖ ≤ _
    rw [show (Af-Ag)-(Bf-Bg) = (Af-Bf)-(Ag-Bg) by ring]
    have hInner := (norm_sub_le (Af-Bf) (Ag-Bg)).trans (add_le_add hF' hG')
    refine (mul_le_mul haxisExp hInner (norm_nonneg _) (by positivity)).trans_eq ?_
    rw [show L+K-s*ξ = (L-s*ξ)+K by ring,exp_add]
    ring
  have hOut : ‖negativeDerivativeKernel q (emptyCountCutoff q.a δ) t (radii p)-windowSum q t p T‖ ≤
      U*exp (L+K-s*ξ) := by
    have h := houter q t (radii p) (p 0).re s hqa hb ht hs (hrad 0) haxis
    rw [← hξ] at h
    simpa only [hrad,negativeDerivativeKernelOn,windowSum,T,U,L,K] using
      h (by simpa only [hrad] using hstat) hp
  refine (norm_sub_le_norm_sub_add_norm_sub _ (windowSum q t p T) _).trans ?_
  refine (add_le_add hOut hWindow).trans ?_
  have hSmall : B*U ≤ a^(-N) := by
    calc
      _ ≤ a*U := mul_le_mul_of_nonneg_right hB (by positivity)
      _ = _ := by
        unfold U
        conv_lhs => arg 1; rw [← rpow_one a]
        rw [← rpow_add ha₀]
        congr 1
        ring
  calc
    _ = (B*U)*exp (L+K-s*ξ) := by unfold B; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hSmall (exp_pos _).le

end
end Foulkes.FixedScale.Transition.EmptyExpansion
