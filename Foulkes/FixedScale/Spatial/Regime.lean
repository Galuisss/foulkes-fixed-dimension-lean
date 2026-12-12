import Foulkes.FixedScale.Spatial.Taylor
import Foulkes.FixedScale.Poisson.Profile

namespace Foulkes.FixedScale.Spatial
open Finset Real Filter Topology Transition
open scoped Classical
noncomputable section
variable {r : ℕ}

/-- Shifted spatial extraction exponents and the finite geometric saddle. -/
structure Sample (r : ℕ) where
  d : ℕ
  L : Fin (r+2) → ℕ
  u : ℝ
  n : ℕ
  z : Saddle d (fun i => (L i:ℝ)+1) u

def Sample.w (x : Sample r) (i) := (x.L i:ℝ)+1

structure Regime (s : ℕ → Sample r) (M : ℝ) : Prop where
  large : Tendsto (fun t => (s t).w 0) atTop atTop
  tilt : ∀ᶠ t in atTop, -M ≤ (s t).u
  order : ∀ᶠ t in atTop, StrictAnti (s t).L

structure Profile (s : ℕ → Sample r) (B : Finset (Fin (r+2))) (L : Fin (r+2) → ℕ) : Prop where
  frozen : ∀ i ∈ B, ∀ t, (s t).L i = L i
  grows : ∀ i ∉ B, Tendsto (fun t => (s t).L i) atTop atTop

variable {s : ℕ → Sample r} {B : Finset (Fin (r+2))} {L : Fin (r+2) → ℕ}
    {i j : Fin (r+2)} {M : ℝ}

theorem Regime.comp (h : Regime s M) {φ : ℕ → ℕ} (hφ : StrictMono φ) : Regime (s ∘ φ) M :=
  ⟨h.large.comp hφ.tendsto_atTop,hφ.tendsto_atTop.eventually h.tilt,hφ.tendsto_atTop.eventually h.order⟩

theorem Profile.comp (h : Profile s B L) {φ : ℕ → ℕ} (hφ : StrictMono φ) : Profile (s ∘ φ) B L :=
  ⟨fun i hi _ => h.frozen i hi _,fun i hi => (h.grows i hi).comp hφ.tendsto_atTop⟩

theorem profile_subsequence (s : ℕ → Sample r) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ B L, Profile (s ∘ φ) B L := by
  have ht (P : Finset (Fin (r+2))) :
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i ∈ P, Tendsto (fun t => (s (φ t)).L i) atTop atTop ∨
          ∀ t, (s (φ t)).L i = (s (φ 0)).L i := by
    induction P using Finset.induction_on with
    | empty => exact ⟨id,strictMono_id,by simp⟩
    | @insert i P _ ih =>
      obtain ⟨φ,hφ,hh⟩ := ih
      rcases LargeBox.integer_dichotomy (fun t => (s (φ t)).L i) with he|⟨ψ,hψ,k,hk⟩
      · refine ⟨φ,hφ,fun j hj => ?_⟩
        rcases mem_insert.mp hj with rfl|hf
        · exact Or.inl he
        · exact hh j hf
      refine ⟨φ ∘ ψ,hφ.comp hψ,fun j hj => ?_⟩
      rcases mem_insert.mp hj with rfl|hf
      · exact Or.inr fun t => (hk t).trans (hk 0).symm
      rcases hh j hf with hg|hc
      · exact Or.inl (hg.comp hψ.tendsto_atTop)
      · exact Or.inr fun _ => (hc _).trans (hc _).symm
  obtain ⟨φ,hφ,h⟩ := ht univ
  let B := univ.filter fun i => ∀ t, (s (φ t)).L i = (s (φ 0)).L i
  exact ⟨φ,hφ,B,(s (φ 0)).L,⟨fun _ hi => (mem_filter.mp hi).2,
    fun i hi => (h i (mem_univ _)).resolve_right (fun hc => hi (mem_filter.mpr ⟨mem_univ _,hc⟩))⟩⟩

theorem Regime.regular (h : Regime s M) : ∀ᶠ t in atTop, 2^(r+3) < (s t).w 0 ∧ -M ≤ (s t).u :=
  (h.large.eventually (eventually_gt_atTop _)).and h.tilt

theorem Regime.volume_grows (h : Regime s M) :
    Tendsto (fun t => volume (s t).z.v) atTop atTop := by
  apply tendsto_atTop.mpr
  intro K
  filter_upwards [h.large.eventually (eventually_gt_atTop ((2^(r+2)*K)^2))] with t ht
  obtain ⟨R,hr⟩ := scale_exists (w:=(s t).w) fun i => by unfold Sample.w;positivity
  have hh := (s t).z.scale_le hr
  by_contra! hv
  exact ((hr.square 0).trans (pow_le_pow_left₀ hr.pos.le
    (hh.trans (mul_le_mul_of_nonneg_left hv.le (by positivity))) 2)).not_gt ht

theorem Regime.variance_grows (h : Regime s M) :
    Tendsto (fun t => (s t).z.variance) atTop atTop := by
  have hc := div_pos (Saddle.volumeConstant_pos r M) (Saddle.floorConstant_pos r M)
  apply tendsto_atTop_mono'
    (f₁:=fun t => volume (s t).z.v / (Saddle.volumeConstant r M/Saddle.floorConstant r M))
  · exact h.regular.mono fun t ht =>
      (div_le_iff₀ hc).mpr (by rw [mul_comm];exact (s t).z.volume_variance ht.1 ht.2)
  exact h.volume_grows.atTop_div_const hc

theorem Profile.strict (h : Profile s B L) (hr : Regime s M) : StrictAntiOn L (↑B) := by
  obtain ⟨t,ht⟩ := hr.order.exists
  intro i hi j hj hij
  rw [← h.frozen i hi t,← h.frozen j hj t]
  exact ht hij

theorem Profile.last (h : Profile s B L) (hr : Regime s M) (hi : i ∈ B) (hij : i ≤ j) : j ∈ B := by
  by_contra hj
  obtain ⟨t,ho,ht⟩ := (hr.order.and ((h.grows j hj).eventually (eventually_gt_atTop (L i)))).exists
  rw [← h.frozen i hi t] at ht
  exact ht.not_ge (ho.antitone hij)

theorem Profile.no_zero (h : Profile s B L) (hr : Regime s M) : 0 ∉ B := by
  intro hi
  obtain ⟨t,ht⟩ := (hr.large.eventually (eventually_gt_atTop ((L 0:ℝ)+1))).exists
  simp [Sample.w,h.frozen 0 hi] at ht

theorem Profile.weight_grows (h : Profile s B L) (hi : i ∉ B) :
    Tendsto (fun t => (s t).w i) atTop atTop :=
  tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one)
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp (h.grows i hi))

theorem Profile.mass_grows (h : Profile s B L) (hr : Regime s M) (hi : i ∉ B) :
    Tendsto (fun t => (s t).z.mass i) atTop atTop := by
  apply tendsto_atTop.mpr
  intro K
  let C := Saddle.lowerConstant r M
  have hc : 0 < C := Saddle.lowerConstant_pos _ _
  filter_upwards [hr.regular,(h.weight_grows hi).eventually (eventually_ge_atTop (2*K)),
    hr.volume_grows.eventually (eventually_ge_atTop (2*C*K))] with t ht hw hv
  let z := (s t).z
  change K ≤ z.mass i
  rcases le_total (width z.v i) 2 with he|he
  · rw [Saddle.mass,le_div_iff₀ (z.width_pos i)]
    change 2*K ≤ (s t).L i+1 at hw
    rcases le_total K 0 with hk|hk
    · exact (mul_nonpos_of_nonpos_of_nonneg hk (z.width_pos i).le).trans (z.weight_pos i).le
    linarith only [hw,mul_le_mul_of_nonneg_left he hk]
  have hl : 1/2 ≤ exp (z.v i) := by
    have hh := width_div z.neg i
    apply le_of_mul_le_mul_right _ (z.width_pos i)
    linarith only [he,hh]
  have hu : C*K ≤ amount z.v i := by
    unfold amount
    change 2*C*K ≤ volume z.v at hv
    linarith only [hv,mul_le_mul_of_nonneg_right hl z.volume_pos.le]
  exact le_of_mul_le_mul_left (hu.trans (z.amount_le ht.1 ht.2 i)) hc

theorem Profile.width_one (h : Profile s B L) (hr : Regime s M) (hi : i ∈ B) :
    Tendsto (fun t => width (s t).z.v i) atTop (𝓝 1) := by
  have ht := (tendsto_const_nhds (x:=Saddle.lowerConstant r M*((L i:ℝ)+1))).div_atTop hr.volume_grows
  rw [← tendsto_sub_nhds_zero_iff]
  apply squeeze_zero' (Eventually.of_forall fun t => sub_nonneg.mpr (width_ge (s t).z.neg i)) _ ht
  filter_upwards [hr.regular] with t ht
  rw [le_div_iff₀ (s t).z.volume_pos]
  simpa only [h.frozen i hi] using (s t).z.lower ht.1 ht.2 i

theorem Profile.mass_limit (h : Profile s B L) (hr : Regime s M) (hi : i ∈ B) :
    Tendsto (fun t => (s t).z.mass i) atTop (𝓝 ((L i:ℝ)+1)) := by
  simp only [Saddle.mass,h.frozen i hi]
  simpa using! (tendsto_const_nhds (x:=(L i:ℝ)+1)).div (h.width_one hr hi) one_ne_zero

end
end Foulkes.FixedScale.Spatial
