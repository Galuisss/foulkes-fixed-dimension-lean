import Foulkes.Transition.EmptyComplex.Color
import Foulkes.Transition.EmptyComplex.FixedPoint

namespace Foulkes.FixedScale.Transition.EmptyComplex

open Set Metric Finset Real
noncomputable section

variable {r : ℕ}

/-- Uniform bound for the tilt with a remaining numerator width of at least `g`. -/
def tiltBound (ν : Fin (r+2) → ℝ) (g : ℝ) : ℝ := 5*exp (ν 0*g/2)

/-- The reduced count center over the actual spatial polydisc. -/
structure Center (a b : ℕ) (t : ℝ) (w ν : Fin (r+2) → ℝ) (ρ s₀ D T : ℝ) where
  s : (Fin (r+2) → ℂ) → ℂ
  xi : (Fin (r+2) → ℂ) → ℂ
  analytic_s : AnalyticOnNhd ℂ s (actualDisk w ν ρ)
  analytic_xi : AnalyticOnNhd ℂ xi (actualDisk w ν ρ)
  s_mem : ∀ p ∈ actualDisk w ν ρ, s p ∈ ball (s₀:ℂ) D
  xi_bound : ∀ p ∈ actualDisk w ν ρ, ‖xi p‖ ≤ T
  count_eq : ∀ p ∈ actualDisk w ν ρ, s p = mean a b t p (xi p)
  tilt_eq : ∀ p ∈ actualDisk w ν ρ, xi p = tilt a b t (p 0) (s p)
  unique : ∀ p ∈ actualDisk w ν ρ, ∀ y ∈ closedBall (s₀:ℂ) D, update a b t (p,y) = y → y = s p

namespace Center

variable {a b : ℕ} {t : ℝ} {w ν : Fin (r+2) → ℝ} {ρ s₀ D T : ℝ}

theorem atReal (C : Center a b t w ν ρ s₀ D T) (hw : ∀ i, w i < 0)
    (hρ : 0 < ρ) (hD : 0 ≤ D)
    (hs : interpolatedCountMean a b (fun i => Real.exp (ν i)) t
      (interpolatedCountTilt a b (ν 0) t s₀) = s₀) :
    C.s (fun i => (ν i:ℂ)) = s₀ ∧
      C.xi (fun i => (ν i:ℂ)) = (interpolatedCountTilt a b (ν 0) t s₀:ℂ) := by
  have hp := real_mem_actualDisk (ν:=ν) hw hρ
  have he := C.unique _ hp _ (mem_closedBall_self hD) (by rw [update_ofReal,hs])
  exact ⟨he.symm,by rw [C.tilt_eq _ hp,← he,tilt_ofReal]⟩

/-- Permuting colors preserves both scalar centers wherever the two
parameter charts are defined with the same count ball. -/
theorem eq_of_relabel (C : Center a b t w ν ρ s₀ D T)
    {w' ν' : Fin (r+2) → ℝ} {ρ' T' : ℝ} (C' : Center a b t w' ν' ρ' s₀ D T')
    (σ : Equiv.Perm (Fin (r+1))) {p : Fin (r+2) → ℂ}
    (hp : p ∈ actualDisk w ν ρ) (hp' : p ∘ Spatial.extend σ ∈ actualDisk w' ν' ρ') :
    C'.s (p ∘ Spatial.extend σ) = C.s p ∧ C'.xi (p ∘ Spatial.extend σ) = C.xi p := by
  let q := p ∘ Spatial.extend σ
  have hroot : update a b t (q,C'.s q) = C'.s q := by
    rw [update,← C'.tilt_eq q hp',← C'.count_eq q hp']
  have he := C.unique _ hp _ (ball_subset_closedBall (C'.s_mem q hp'))
    (by rw [← update_relabel a b t σ]; exact hroot)
  exact ⟨he,by rw [C'.tilt_eq q hp',C.tilt_eq p hp,he,tilt_relabel]⟩

end Center

/-- Quantitative reduced saddle on the actual spatial polydisc. The count
ball has radius `D` and the numerator has real count gap at least `2*g`.
The three smallness inequalities impose the pole margin, contraction, and
spatial displacement respectively. -/
theorem exists_center {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) {t : ℝ} (ht : t ∈ Set.Icc 0 1)
    {w ν : Fin (r+2) → ℝ} (hw : ∀ i, w i < 0) (hord : Antitone w)
    (hν : ∀ i, |ν i-w i| ≤ slack w i/4) {g D s₀ ρ : ℝ}
    (hg : 0 < g) (hD : 0 < D) (hDg : D ≤ g/2) (hgap : 2*g ≤ (a:ℝ)-s₀)
    (hρ : 0 < ρ) (hρ' : ρ ≤ 1/16)
    (hs : interpolatedCountMean a b (fun i => Real.exp (ν i)) t
      (interpolatedCountTilt a b (ν 0) t s₀) = s₀)
    (hsmall : tiltBound ν g ≤ slack w (Fin.succ 0)/8)
    (hcontract : 32*meanMajorant w*tiltBound ν g ≤ slack w (Fin.succ 0)*g)
    (hmove : 64*meanMajorant w*ρ ≤ D) :
    Nonempty (Center a b t w ν ρ s₀ D (tiltBound ν g)) := by
  let T := tiltBound ν g
  let τ := slack w (Fin.succ 0)
  let M := meanMajorant w
  let O := closedDisk w ν (1/8)
  let F := update (r:=r) a b t
  let G (p : Fin (r+2) → ℂ) (y : ℂ) := tilt a b t (p 0) y
  let K (p : Fin (r+2) → ℂ) (ξ : ℂ) := mean a b t p ξ
  change T ≤ τ/8 at hsmall
  change 32*M*T ≤ τ*g at hcontract
  change 64*M*ρ ≤ D at hmove
  have hτ : 0 < τ := slack_pos (hw _)
  have hτ' : τ ≤ 1 := sub_le_self _ (exp_pos _).le
  have hν₀ : ν 0 < 0 := by
    have h := (le_abs_self _).trans (hν 0)
    linarith only [h,slack_le_neg w 0,hw 0]
  have hb : (a:ℝ) ≤ b := by exact_mod_cast hab
  have hg₁ : g+g ≤ (b:ℝ)-s₀ := by linarith only [hb,hgap]
  have hE : exp (-(-ν 0)/2*g) ≤ 1/2 := by
    have he : 5*exp (ν 0*g/2) ≤ τ/8 := hsmall
    rw [show -(-ν 0)/2*g = ν 0*g/2 by ring]
    linarith only [he,hτ']
  have hAxis (p : Fin (r+2) → ℂ) (hp : p ∈ O) (y : ℂ) (hy : y ∈ closedBall (s₀:ℂ) g) :
      (∀ i : ℕ, ((p 0)*((a:ℂ)+i-y+1)).re ≤ -(-ν 0)/2*(g+i+1)) ∧
      (∀ i : ℕ, ((p 0)*((b:ℂ)+i-y+1)).re ≤ -(-ν 0)/2*(g+i+1)) ∧
      ‖G p y‖ ≤ 5*exp (-(-ν 0)/2*g) := by
    have hv : ‖p 0+((-ν 0:ℝ):ℂ)‖ ≤ (-ν 0)/4 := by
      simpa only [Complex.ofReal_neg,← sub_eq_add_neg] using axisPerturbation_le (hν 0) hp
    have hy' := mem_closedBall_iff_norm.mp hy
    exact ⟨fun i : ℕ => axisArgument_re_le (n:=a) i hv hy' le_rfl hg (by linarith only [hgap]),
      fun i : ℕ => axisArgument_re_le (n:=b) i hv hy' le_rfl hg hg₁,
      norm_tilt_le ht.1 ht.2 (neg_pos.mpr hν₀) hv hy' le_rfl hg (by linarith only [hgap]) hg₁ hE⟩
  have hTlt (p : Fin (r+2) → ℂ) (hp : p ∈ O) (y : ℂ) (hy : y ∈ closedBall (s₀:ℂ) g) :
      ‖G p y‖ ≤ T := by
    unfold G T tiltBound
    simpa only [show -(-ν 0)/2*g = ν 0*g/2 by ring] using (hAxis p hp y hy).2.2
  have hArg (p : Fin (r+2) → ℂ) (hp : p ∈ O) (y : ℂ) (hy : y ∈ closedBall (s₀:ℂ) g)
      (n : ℕ) (hn : n=a ∨ n=b) (i : ℕ) : ((p 0)*((n:ℂ)+i-y+1)).re < 0 := by
    have H := hAxis p hp y hy
    have hneg : -(-ν 0)/2*(g+(i:ℝ)+1) < 0 := by
      apply mul_neg_of_neg_of_pos (by linarith only [hν₀])
      linarith only [hg,Nat.cast_nonneg (α:=ℝ) i]
    rcases hn with rfl | rfl
    · exact (H.1 i).trans_lt hneg
    · exact (H.2.1 i).trans_lt hneg
  have hK (p : Fin (r+2) → ℂ) (hp : p ∈ O) (ξ : ℂ) (hξ : ‖ξ‖ ≤ τ/4) :
      ‖K p ξ‖ ≤ M :=
    norm_mean_le ha (ha.trans hab) ht.1 ht.2 hw hord (realPart_le_half hw hν hp) hξ
  have hKneg {d : ℕ} (p : Fin (r+2) → ℂ) (hp : p ∈ O) (ξ : ℂ) (hξ : ‖ξ‖ ≤ τ/4)
      (i : PositiveAlphabet r d) : (ξ+complexColorLog p i).re < 0 :=
    colorArgument_re_neg hw hord (realPart_le_half hw hν hp) hξ i
  have hAbig (p : Fin (r+2) → ℂ) (hp : p ∈ O) (y : ℂ) (hy : y ∈ closedBall (s₀:ℂ) g) :
      AnalyticAt ℂ F (p,y) := by
    have hP : AnalyticAt ℂ (Prod.fst : (Fin (r+2) → ℂ) × ℂ → _) (p,y) := analyticAt_fst
    have hG : AnalyticAt ℂ (fun z : (Fin (r+2) → ℂ) × ℂ => G z.1 z.2) (p,y) :=
      analyticAt_tilt ((analyticAt_pi_iff.mp hP) 0) analyticAt_snd a b t
        (fun i _ => hArg p hp y hy b (Or.inr rfl) i) (fun i _ => hArg p hp y hy a (Or.inl rfl) i)
    have hξ : ‖G p y‖ ≤ τ/4 := (hTlt p hp y hy).trans (by linarith only [hsmall,hτ])
    exact analyticAt_mean hP hG a b t (hKneg p hp _ hξ) (hKneg p hp _ hξ)
  have hder (p : Fin (r+2) → ℂ) (hp : p ∈ O) (y : ℂ) (hy : y ∈ closedBall (s₀:ℂ) D) :
      ‖deriv (fun z => F (p,z)) y‖ ≤ 1/2 := by
    have hs' := mem_closedBall_iff_norm.mp hy
    have hin (z : ℂ) (hz : z ∈ closedBall y (g/2)) : z ∈ closedBall (s₀:ℂ) g := by
      rw [mem_closedBall_iff_norm] at hz ⊢
      have h := dist_triangle z y (s₀:ℂ)
      simp only [dist_eq_norm] at h
      linarith only [h,hz,hs',hDg]
    have hG (z : ℂ) (hz : z ∈ closedBall y (g/2)) : AnalyticAt ℂ (G p) z :=
      analyticAt_tilt analyticAt_const analyticAt_id a b t
        (fun i _ => hArg p hp z (hin z hz) b (Or.inr rfl) i)
        (fun i _ => hArg p hp z (hin z hz) a (Or.inl rfl) i)
    have hGder := norm_deriv_le (half_pos hg) hG (fun z hz => hTlt p hp z (hin z hz))
    have hG₀ := hG y (mem_closedBall_self (half_pos hg).le)
    have hGsmall := hTlt p hp y (hin y (mem_closedBall_self (half_pos hg).le))
    have hξ (ξ : ℂ) (hξ : ξ ∈ closedBall (G p y) (τ/8)) : ‖ξ‖ ≤ τ/4 := by
      rw [mem_closedBall_iff_norm] at hξ
      have h := dist_triangle ξ (G p y) 0
      simp only [dist_eq_norm,sub_zero] at h
      linarith only [h,hξ,hGsmall,hsmall]
    have hKA (ξ : ℂ) (hξ' : ξ ∈ closedBall (G p y) (τ/8)) : AnalyticAt ℂ (K p) ξ :=
      analyticAt_mean analyticAt_const analyticAt_id a b t
        (hKneg p hp ξ (hξ ξ hξ')) (hKneg p hp ξ (hξ ξ hξ'))
    have hKder := norm_deriv_le (show 0 < τ/8 by positivity) hKA (fun ξ he => hK p hp ξ (hξ ξ he))
    have hc := (hKA _ (mem_closedBall_self (show 0 ≤ τ/8 by positivity))).differentiableAt.hasDerivAt.comp y
      hG₀.differentiableAt.hasDerivAt
    change ‖deriv (K p ∘ G p) y‖ ≤ 1/2
    rw [hc.deriv,norm_mul]
    refine (mul_le_mul hKder hGder (norm_nonneg _) ((norm_nonneg _).trans hKder)).trans ?_
    rw [div_mul_div_comm,div_le_iff₀ (by positivity : 0 < (τ/8)*(g/2))]
    nlinarith only [hcontract]
  have hF₀ : F ((fun i => (ν i:ℂ)),(s₀:ℂ)) = s₀ := by simp only [F,update_ofReal,hs]
  have hM₀ (p : Fin (r+2) → ℂ) (hp : p ∈ O) : ‖F (p,(s₀:ℂ))‖ ≤ M :=
    hK p hp _ ((hTlt p hp (s₀:ℂ) (mem_closedBall_self hg.le)).trans (by linarith only [hsmall,hτ]))
  have hA₀ (p : Fin (r+2) → ℂ) (hp : p ∈ O) : AnalyticAt ℂ (fun q => F (q,(s₀:ℂ))) p := by
    have hPair : AnalyticAt ℂ (fun q : Fin (r+2) → ℂ => (q,(s₀:ℂ))) p :=
      analyticAt_id.prod analyticAt_const
    exact (hAbig p hp _ (mem_closedBall_self hg.le)).comp
      (f:=fun q : Fin (r+2) → ℂ => (q,(s₀:ℂ))) hPair
  have hO : actualDisk w ν ρ ⊆ O := actualDisk_subset_closedDisk hw (by linarith only [hρ'])
  obtain ⟨S,hS,hroot⟩ := exists_analytic_fixedPoint (isOpen_actualDisk w ν ρ) F hD
    (fun z hz => hAbig z.1 (hO hz.1) z.2 (closedBall_subset_closedBall (by linarith only [hDg,hg]) hz.2))
    (fun p hp => by
      have h := norm_sub_center_le hρ hρ' hA₀ hM₀ hp
      rw [hF₀] at h
      linarith only [h,hmove]) (fun p hp => hder p (hO hp))
  have hSg (p : Fin (r+2) → ℂ) (hp : p ∈ actualDisk w ν ρ) : S p ∈ closedBall (s₀:ℂ) g :=
    closedBall_subset_closedBall (by linarith only [hDg,hg]) (ball_subset_closedBall (hroot p hp).1)
  refine ⟨⟨S,fun p => G p (S p),hS,?_,fun p hp => (hroot p hp).1,
    fun p hp => hTlt p (hO hp) _ (hSg p hp),fun p hp => (hroot p hp).2.1.symm,
    fun _ _ => rfl,fun p hp => (hroot p hp).2.2⟩⟩
  intro p hp
  exact analyticAt_tilt ((analyticAt_pi_iff.mp analyticAt_id) 0) (hS p hp) a b t
    (fun i _ => hArg p (hO hp) _ (hSg p hp) b (Or.inr rfl) i)
    (fun i _ => hArg p (hO hp) _ (hSg p hp) a (Or.inl rfl) i)

end
end Foulkes.FixedScale.Transition.EmptyComplex
