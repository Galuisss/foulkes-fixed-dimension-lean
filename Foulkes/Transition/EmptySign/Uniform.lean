import Foulkes.Transition.EmptySign.Compare

namespace Foulkes.FixedScale.Transition.EmptySign

open Real Filter Topology Spatial
noncomputable section

variable {r : ℕ}

/-- The two-sided insertion estimate holds uniformly over any family of
interpolation parameters satisfying the common real saddle bounds. -/
theorem eventually_reference_insertion_uniform {I : Type*} (q : CaseSequence r)
    (ref : ∀ t, ActiveReal.Reference (q t)) (w : ℕ → I → Fin (r+2) → ℝ)
    (θ s ξ : ℕ → I → ℝ) {p η : ℝ} (hp : 0 < p) (hη : 0 < η)
    (ha : Tendsto (fun t => (q t).a) atTop atTop) (hn : ∀ t, (q t).Normal)
    (hm : Tendsto (fun t => (q t).m/((q t).a:ℝ)^2) atTop (𝓝 0))
    (hk : UpperBound (fun t => (q t).scale) (fun t => (q t).k))
    (hscale : UpperBound (fun t => (q t).scale) (fun t => (q t).a))
    (hH : UpperBound (fun t => (q t).hScale) (fun t => log (q t).a))
    (hξ : ∀ ε > (0:ℝ), ∀ᶠ t in atTop, ∀ i, |ξ t i| < ε)
    (hgap : ∀ᶠ t in atTop, (q t).a < (q t).b)
    (hpoint : ∀ᶠ t in atTop, ∀ i, CountPoint (q t) (w t i) (θ t i) (s t i) (ξ t i))
    (hclose : ∀ᶠ t in atTop, ∀ j i, |w t j i-(ref t).v i| * width (ref t).v i ≤ 1/4)
    (hcount : ∀ᶠ t in atTop, ∀ i, p*(q t).scale ≤ s t i ∧ s t i ≤ (1-η)*(q t).a) :
    ∃ L U P : ℝ, 0 < L ∧ 0 < U ∧ 0 < P ∧
      ∀ᶠ t in atTop, ∀ i,
        L*omega (q t) (w t i 0) (s t i) ≤ insertion (q t).a (q t).b (w t i) (s t i) (ξ t i) ∧
        insertion (q t).a (q t).b (w t i) (s t i) (ξ t i) ≤ U*omega (q t) (w t i 0) (s t i) ∧
        ((q t).a:ℝ)^(-P) ≤ omega (q t) (w t i 0) (s t i) := by
  classical
  let Good (n t : ℕ) (i : I) : Prop :=
    (1/((n:ℝ)+1))*omega (q t) (w t i 0) (s t i) ≤
      insertion (q t).a (q t).b (w t i) (s t i) (ξ t i) ∧
    insertion (q t).a (q t).b (w t i) (s t i) (ξ t i) ≤
      ((n:ℝ)+1)*omega (q t) (w t i 0) (s t i) ∧
    ((q t).a:ℝ)^(-((n:ℝ)+1)) ≤ omega (q t) (w t i 0) (s t i)
  by_cases hgood : ∃ n : ℕ, ∀ᶠ t in atTop, ∀ i, Good n t i
  · obtain ⟨n,hn⟩ := hgood
    exact ⟨1/((n:ℝ)+1),(n:ℝ)+1,(n:ℝ)+1,by positivity,by positivity,by positivity,hn⟩
  have hbad (n : ℕ) : ∃ᶠ t in atTop, ∃ i, ¬ Good n t i := by
    have h := not_eventually.mp (fun ht : ∀ᶠ t in atTop, ∀ i, Good n t i => hgood ⟨n,ht⟩)
    exact h.mono fun t ht => not_forall.mp ht
  obtain ⟨f,hf,hfail⟩ := extraction_forall_of_frequently hbad
  choose j hj using hfail
  have ht := hf.tendsto_atTop
  have hZ : Tendsto (fun t => ξ (f t) (j t)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [ht.eventually (hξ ε hε)] with t ht
    simpa only [dist_zero_right,Real.norm_eq_abs] using ht (j t)
  obtain ⟨L,U,P,hL,hU,hP,hcmp⟩ :=
    eventually_reference_insertion_compare_omega (q ∘ f) (fun t => ref (f t))
      (fun t => w (f t) (j t)) (fun t => θ (f t) (j t)) (fun t => s (f t) (j t))
      (fun t => ξ (f t) (j t)) hp hη (ha.comp ht) (fun t => hn (f t)) (hm.comp ht)
      (hk.comp ht) (hscale.comp ht) (hH.comp ht) hZ (ht.eventually hgap)
      ((ht.eventually hpoint).mono fun t hp => hp (j t))
      ((ht.eventually hclose).mono fun t hc => hc (j t))
      ((ht.eventually hcount).mono fun t hc => hc (j t))
  have hcast := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (max (1/L) (max U P))
  have hf' : ∀ᶠ (_ : ℕ) in atTop, False := by
    filter_upwards [hcmp,hcast] with t ht hx
    apply hj t
    change _ ∧ _ ∧ _ at ht
    let Ω := omega (q (f t)) (w (f t) (j t) 0) (s (f t) (j t))
    have ha₀ := (q (f t)).a_pos
    have ha₁ : (1:ℝ) ≤ ((q (f t)).a:ℝ) := by
      exact_mod_cast ((by decide : 1 ≤ 2).trans (q (f t)).a_ge_two)
    have hΩ : 0 ≤ Ω := (rpow_nonneg ha₀.le (-P)).trans ht.2.2
    have hmax : max (1/L) (max U P) ≤ (t:ℝ)+1 := hx.trans (le_add_of_nonneg_right zero_le_one)
    have hl : 1/((t:ℝ)+1) ≤ L := by
      rw [div_le_iff₀ (by positivity : 0 < (t:ℝ)+1),mul_comm,
        ← div_le_iff₀ hL]
      exact (le_max_left _ _).trans hmax
    have hu : U ≤ (t:ℝ)+1 := ((le_max_left U P).trans (le_max_right _ _)).trans hmax
    have hpp : P ≤ (t:ℝ)+1 := ((le_max_right U P).trans (le_max_right _ _)).trans hmax
    exact ⟨(mul_le_mul_of_nonneg_right hl hΩ).trans ht.1,
      ht.2.1.trans (mul_le_mul_of_nonneg_right hu hΩ),
      (rpow_le_rpow_of_exponent_le ha₁ (neg_le_neg hpp)).trans ht.2.2⟩
  obtain ⟨t, ht⟩ := hf'.exists
  exact ht.elim

end
end Foulkes.FixedScale.Transition.EmptySign
