import Foulkes.FixedScale.Spatial.Cutoff

namespace Foulkes.FixedScale.Spatial
open Finset Real Filter Topology
noncomputable section

/-- A finite saddle with a prescribed count tilt and spatial loads. -/
structure Saddle {r : ℕ} (d : ℕ) (w : Fin (r+2) → ℝ) (u : ℝ) where
  v : Fin (r+2) → ℝ
  count : u ≤ 0
  neg : ∀ i, v i < 0
  strict : StrictAnti v
  fits : Fits v d
  eqs : ∀ i, load (parts (r+2) d 2) u v i = w i

variable {r d : ℕ} {u M : ℝ} {w : Fin (r+2) → ℝ}

theorem exists_saddle (hd : 2*buffer r ≤ (d:ℝ)) (hu : u ≤ 0) (hM : -M ≤ u)
    (hw : ∀ i, 0 < w i) (hs : StrictAnti w) (hcap : w 0 < endpointConstant r M*d^2) :
    Nonempty (Saddle d w u) := by
  have hd' : (0:ℝ) < d := by linarith only [hd,buffer_pos r]
  have hc : ceiling r d < 0 := neg_neg_of_pos (div_pos (buffer_pos _) hd')
  obtain ⟨v,hv,hm⟩ := objective_min (nonsingleton (r+2) d) hw hu hc
  have h₁ := sorted_of_min hs hv hm
  have h₂ := load_optimal (nonsingleton (r+2) d) hu hc hv hm
  have h₀ : v 0 < ceiling r d := lt_of_le_of_ne (hv 0)
    (fun he => hcap.not_ge ((endpoint_load hd hu hM hv he).trans (h₂ 0).1))
  have hl (i) : v i < ceiling r d := (h₁ (Fin.zero_le _)).trans_lt h₀
  have he (i) := (h₂ i).2 (hl i)
  exact ⟨⟨v,hu,fun i => (hl i).trans hc,strict_of_load hs h₁ he,cap_fits hd hv,he⟩⟩

theorem eventually_saddle {D : ℕ → ℕ} {W : ℕ → Fin (r+2) → ℝ}
    (hd : Tendsto D atTop atTop) (hsize : Tendsto (fun t => W t 0/(D t:ℝ)^2) atTop (𝓝 0))
    (hw : ∀ᶠ t in atTop, (∀ i, 0 < W t i) ∧ StrictAnti (W t)) (M : ℝ) :
    ∀ᶠ t in atTop, ∀ u ∈ Set.Icc (-M) (0:ℝ), Nonempty (Saddle (D t) (W t) u) := by
  filter_upwards [((tendsto_natCast_atTop_atTop (R:=ℝ)).comp hd).eventually
    (eventually_ge_atTop (2*buffer r)),hw,hsize.eventually (gt_mem_nhds (endpoint_pos r M))]
    with t ht he hs
  intro u hu
  have hp : (0:ℝ) < D t := lt_of_lt_of_le (mul_pos (by norm_num) (buffer_pos _)) ht
  exact exists_saddle ht hu.2 hu.1 he.1 he.2 ((div_lt_iff₀ (sq_pos_of_pos hp)).mp hs)

namespace Saddle
variable (z : Saddle d w u)

theorem upper (i) : w i ≤ 2*(width z.v i-1)*volume z.v := by
  rw [← z.eqs i]; exact load_width _ z.count z.neg _

theorem large_head (hw : 2^(r+3) < w 0) : -(1:ℝ) ≤ z.v 0 := by
  by_contra! he
  have hu (i) : width z.v i ≤ 2 := by
    have h' := width_upper z.neg i
    have ht : 1 ≤ -z.v i := by linarith only [he,z.strict.antitone (Fin.zero_le i)]
    linarith only [h',le_mul_of_one_le_left (sub_nonneg.mpr (width_ge z.neg i)) ht]
  have hV : volume z.v ≤ 2^(r+2) := by
    simpa only [prod_const,card_univ,Fintype.card_fin,volume] using
      prod_le_prod₀ (s:=univ) (fun i _ => zero_le_one.trans (width_ge z.neg i)) (fun i _ => hu i)
  have hc := mul_le_mul_of_nonneg_right (hu 0) (zero_le_one.trans (volume_ge z.neg))
  rw [pow_succ _ (r+2)] at hw
  linarith only [z.upper 0,hc,hw,hV]

def lowerConstant (r : ℕ) (M : ℝ) := 2^(r+3)/exp (-M-2-((r:ℝ)+3))

theorem lower (hw : 2^(r+3) < w 0) (hm : -M ≤ u) (i) :
    (width z.v i-1)*volume z.v ≤ lowerConstant r M * w i := by
  have hl := load_lower z.neg z.fits z.count i
  rw [z.eqs i] at hl
  have he := exp_le_exp.mpr (show -M-2-((r:ℝ)+3) ≤ u+2*z.v 0-((r:ℝ)+3) by
    linarith only [hm,z.large_head hw])
  rw [lowerConstant,div_mul_eq_mul_div,le_div_iff₀ (exp_pos _)]
  linarith only [hl,mul_le_mul_of_nonneg_right he
    (mul_nonneg (sub_nonneg.mpr (width_ge z.neg i)) (zero_le_one.trans (volume_ge z.neg)))]

end Saddle
end
end Foulkes.FixedScale.Spatial
