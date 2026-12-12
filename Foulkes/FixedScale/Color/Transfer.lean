import Foulkes.FixedScale.Color.Slope

namespace Foulkes.FixedScale.Color
open Real Finset Foulkes.Finite LargeBox Filter Topology
noncomputable section
variable {r : ℕ} {s : CaseSequence r} {C ε : ℝ}

theorem exponent_gain (hC : 1 < C) (hε : 0 < ε)
    (ha : Tendsto (fun n => (s n).a) atTop atTop)
    (hlt : ∀ᶠ n in atTop, (s n).a < (s n).b)
    (hb : ∀ᶠ n in atTop, ((s n).b:ℝ) ≤ C*(s n).a)
    (hm : ∀ᶠ n in atTop, ε*((s n).a:ℝ)*(s n).b ≤ (s n).m ∧ ε*(s n).a ≤ (s n).k)
    (hk : UpperBound (fun n => (s n).k) (fun n => (s n).a)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
      c * (((s n).b:ℝ)-(s n).a) ≤ (tgt (s n)).exponent - (src (s n)).exponent := by
  obtain ⟨D,_,hD⟩ := hk
  let T := countBound r C D
  let Θ := slopeBound r C D ε
  obtain ⟨l,hl⟩ := exists_nat_gt (2*C/exp (-T-1-Θ))
  have hl' := (div_lt_iff₀ (exp_pos _)).mp hl
  have hc := zero_lt_one.trans hC
  have hlp : (0:ℝ) < l := pos_of_mul_pos_left (by linarith only [hc,hl']) (exp_pos _).le
  let δ := 1/(l:ℝ)
  have hδ : 0 < δ := by unfold δ; positivity
  let c := rate C T Θ δ / 2
  have hcp : 0 < c := half_pos (rate_pos _ _ _ hδ)
  let M := (1+Θ)*tailBound (r+1) δ
  have hreal := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp ha
  refine ⟨c,hcp,?_⟩
  filter_upwards [hlt,hb,hm,hD,ha.eventually (eventually_ge_atTop (r+3)),
    ha.eventually (eventually_ge_atTop (2*l)),hreal.eventually (eventually_ge_atTop (M/c))]
    with n hn hbn hmn hkn han hln hMn
  let x := s n
  obtain ⟨hu,ht,h₃⟩ := controls (D:=D) (tgt x) hC hε han hbn hbn hmn.1 hmn.2 hkn
  have hv := tail_separation (tgt x) hbn hu ht hl' hln
  have hp := pressure_gain hC hn hbn hδ hu ht h₃ hv
  have hgap : (x.a:ℝ) < x.b := by exact_mod_cast hn
  have he : ((x.b:ℝ)-x.a)/x.a*M ≤ c*((x.b:ℝ)-x.a) := by
    rw [div_mul_eq_mul_div,div_le_iff₀ x.a_pos]
    have h : M ≤ x.a*c := (div_le_iff₀ hcp).mp hMn
    linarith only [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hgap.le)]
  change rate C T Θ δ * ((x.b:ℝ)-x.a) ≤ (tgt x).exponent - (src x).exponent +
    ((x.b:ℝ)-x.a)/x.a*M at hp
  change c * ((x.b:ℝ)-x.a) ≤ (tgt x).exponent - (src x).exponent
  unfold c at *
  linarith only [he,hp]

def IntegralLimit (r : ℕ) : Prop :=
  ∀ (C ε : ℝ), 1 < C → 0 < ε → ∀ s : CaseSequence r,
    Tendsto (fun n => (s n).a) atTop atTop →
    (∀ᶠ n in atTop, (s n).a < (s n).b) →
    (∀ᶠ n in atTop, ((s n).b:ℝ) ≤ C*(s n).a) →
    (∀ᶠ n in atTop, ε*((s n).a:ℝ)*(s n).b ≤ (s n).m ∧ ε*(s n).a ≤ (s n).k) →
    UpperBound (fun n => (s n).k) (fun n => (s n).a) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ p : AbsoluteExpansion (fun n => (src (s (φ n))).mass) (fun n => (tgt (s (φ n))).mass) 0 0,
        ∀ ψ : ℕ → ℕ, StrictMono ψ →
          Tendsto (fun n => ((s (φ (ψ n))).b:ℝ)/(s (φ (ψ n))).a) atTop (𝓝 1) → p.c = p.d

theorem boundedThird (h : IntegralLimit r) :
    BoundedThirdSaddleInput (r:=r) Configuration.sourceMultiplicity Configuration.targetMultiplicity := by
  intro C ε hC hε s ha hlt hb hm hk
  obtain ⟨c,hc,hgap⟩ := exponent_gain hC hε ha hlt hb hm hk
  obtain ⟨φ,hφ,p,hp⟩ := h C ε hC hε s ha hlt hb hm hk
  let z := s ∘ φ
  refine ⟨φ,hφ,⟨{
    source := fun n => (src (z n)).exponent / (z n).a
    target := fun n => (tgt (z n)).exponent / (z n).a
    error := p.paired.error
    slope := c
    slope_pos := hc
    pressure_gain := ?_
    multiplicities := ?_
    error_bounded := ?_
    error_near_diagonal := ?_ }⟩⟩
  · filter_upwards [hφ.tendsto_atTop.eventually hgap] with n hn
    rw [← sub_div,mul_div_cancel₀ _ (z n).a_pos.ne']
    exact hn
  · filter_upwards [p.paired.logs] with n hn
    obtain ⟨h₁,h₂,he⟩ := hn
    simp only [Pi.zero_apply,sub_self,zero_sub] at he
    rw [← sub_div,mul_div_cancel₀ _ (z n).a_pos.ne']
    change 0 < (OAI.Problem346.FiniteCharacter.schurMultiplicity _ _ _:ℝ) ∧
      0 < (OAI.Problem346.FiniteCharacter.schurMultiplicity _ _ _:ℝ) ∧ _
    unfold Configuration.targetMultiplicity Configuration.sourceMultiplicity
    rw [(src (z n)).inversion,(tgt (z n)).inversion]
    refine ⟨mul_pos (exp_pos _) h₁,mul_pos (exp_pos _) h₂,?_⟩
    change 0 < (src (z n)).mass at h₁
    change 0 < (tgt (z n)).mass at h₂
    rw [log_mul (exp_pos _).ne' h₂.ne',log_mul (exp_pos _).ne' h₁.ne',log_exp,log_exp]
    change log (tgt (z n)).mass - log (src (z n)).mass = _ at he
    linarith only [he]
  · obtain ⟨K,hK,h⟩ := p.paired.bounded
    exact ⟨K,hK,h.mono fun _ hn => (le_abs_self _).trans hn⟩
  · intro ψ hψ ht
    have hl := p.paired.limit.comp hψ.tendsto_atTop
    have he : p.paired.c = p.paired.d := hp ψ hψ ht
    rwa [he,sub_self] at hl

end
end Foulkes.FixedScale.Color
