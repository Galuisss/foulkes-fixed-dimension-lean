import Foulkes.FixedScale.WallEstimate
import Foulkes.FixedScale.GainComparison
import Foulkes.FixedScale.DiscretePressure
import Foulkes.FixedScale.ContinuousGain

open Filter Topology

namespace Foulkes.FixedScale
noncomputable section
variable {r : ℕ} {F Q : Configuration r → ℝ} {s : CaseSequence r}

/-- A shared positive factor and two limiting constants in the paired
coefficient estimates. The common factor may include small Weyl gaps. -/
structure PairedEstimate (F Q S T : ℕ → ℝ) where
  common : ℕ → ℝ
  left : ℕ → ℝ
  right : ℕ → ℝ
  c : ℝ
  d : ℝ
  hc : 0 < c
  hd : 0 < d
  lc : Tendsto left atTop (𝓝 c)
  ld : Tendsto right atTop (𝓝 d)
  formula : ∀ᶠ n in atTop, 0 < common n ∧ F n = common n * Real.exp (S n) * left n ∧
    Q n = common n * Real.exp (T n) * right n

namespace PairedEstimate
variable {A B S T : ℕ → ℝ} (p : PairedEstimate A B S T)

def error (n : ℕ) : ℝ := Real.log (p.left n) - Real.log (p.right n)

theorem limit : Tendsto p.error atTop (𝓝 (Real.log p.c - Real.log p.d)) :=
  (p.lc.log p.hc.ne').sub (p.ld.log p.hd.ne')

theorem bounded : ∃ M : ℝ, 0 < M ∧ ∀ᶠ n in atTop, |p.error n| ≤ M := by
  let u := Real.log p.c - Real.log p.d
  exact ⟨|u|+1,by positivity,
    ((tendsto_order.1 p.limit.abs).2 _ (lt_add_one |u|)).mono fun _ h => h.le⟩

theorem logs : ∀ᶠ n in atTop, 0 < A n ∧ 0 < B n ∧
    Real.log (B n) - Real.log (A n) = T n - S n - p.error n := by
  filter_upwards [p.formula, p.lc.eventually (lt_mem_nhds p.hc),
    p.ld.eventually (lt_mem_nhds p.hd)] with n hn hl hr
  obtain ⟨h,hA,hB⟩ := hn
  change 0 < p.left n at hl
  change 0 < p.right n at hr
  rw [hA,hB]
  refine ⟨by positivity,by positivity,?_⟩
  rw [Real.log_mul (by positivity) hr.ne', Real.log_mul (by positivity) hl.ne',
    Real.log_mul h.ne' (Real.exp_pos _).ne',Real.log_mul h.ne' (Real.exp_pos _).ne',
    Real.log_exp,Real.log_exp,error]
  ring
end PairedEstimate

/-- An absolute error in a smooth alternating integral. The estimates
are on a fixed box before dividing out any of the row differences. -/
structure WallRemainder {l : ℕ} (P : Finset (Fin l × Fin l)) (x : ℕ → Fin l → ℝ) (B : ℝ) where
  f : ℕ → (Fin l → ℝ) → ℝ
  M : ℕ → ℝ
  walls : ∀ᶠ n in atTop, ∀ p ∈ P, ∀ y : Fin l → ℝ, y p.1 = y p.2 → f n y = 0
  smooth : ∀ᶠ n in atTop, ∀ v : Fin l → ℝ, (∀ i, |v i| ≤ 3^l) → ∀ j < P.card,
    ∀ t ∈ Set.Icc (0:ℝ) B, DifferentiableAt ℝ (iteratedDeriv j (along (f n) (x n) v)) t
  bound : ∀ᶠ n in atTop, ∀ v : Fin l → ℝ, (∀ i, |v i| ≤ 3^l) → ∀ t ∈ Set.Icc (0:ℝ) B,
    |iteratedDeriv P.card (along (f n) (x n) v) t| ≤ M n
  small : Tendsto M atTop (𝓝 0)

/-- Paired asymptotics with a common set of row walls. -/
structure AbsoluteExpansion (A B S T : ℕ → ℝ) where
  l : ℕ
  P : Finset (Fin l × Fin l)
  x : ℕ → Fin l → ℝ
  width : ℝ
  width_nonneg : 0 ≤ width
  gaps : ∀ᶠ n in atTop, ∀ p ∈ P,
    p.1 < p.2 ∧ x n p.2 < x n p.1 ∧ x n p.1-x n p.2 ≤ width
  left : WallRemainder P x width
  right : WallRemainder P x width
  common : ℕ → ℝ
  c : ℝ
  d : ℝ
  hc : 0 < c
  hd : 0 < d
  coeff : ∀ᶠ n in atTop, 0 < common n ∧
    A n = common n * Real.exp (S n) * (gapProduct P (x n)*c + left.f n (x n)) ∧
    B n = common n * Real.exp (T n) * (gapProduct P (x n)*d + right.f n (x n))

def AbsoluteExpansion.paired {A B S T : ℕ → ℝ} (p : AbsoluteExpansion A B S T) :
    PairedEstimate A B S T where
  common n := p.common n * gapProduct p.P (p.x n)
  left n := p.c + p.left.f n (p.x n) / gapProduct p.P (p.x n)
  right n := p.d + p.right.f n (p.x n) / gapProduct p.P (p.x n)
  c := p.c
  d := p.d
  hc := p.hc
  hd := p.hd
  lc := by
    simpa using (relative_wall_error p.P p.width_nonneg p.x p.left.f p.left.M p.gaps
      p.left.walls p.left.smooth p.left.bound p.left.small).const_add p.c
  ld := by
    simpa using (relative_wall_error p.P p.width_nonneg p.x p.right.f p.right.M p.gaps
      p.right.walls p.right.smooth p.right.bound p.right.small).const_add p.d
  formula := by
    filter_upwards [p.coeff,p.gaps] with n hn hgap
    have h : 0 < gapProduct p.P (p.x n) := Finset.prod_pos fun i hi => sub_pos.mpr (hgap i hi).2.1
    rw [hn.2.1,hn.2.2]
    refine ⟨mul_pos hn.1 h,?_,?_⟩ <;> field_simp

/-- Euler pressure evaluated at the count radius and the retained spatial radii.
The common spatial term is independent of the two degree assignments. -/
structure DiscretePoint (r : ℕ) where
  y : Fin (r+3) → ℝ
  t : ℝ

def DiscretePoint.objective (z : DiscretePoint r) (n d : ℕ) (weight : Fin (r+3) → ℝ) : ℝ :=
  discretePressure z.y d z.t - n * Real.log z.t - ∑ i, weight i * Real.log (z.y i)

def DiscretePoint.Control (z : DiscretePoint r) (x : Configuration r) (B K M L : ℝ) : Prop :=
  0 < z.t ∧ (∀ i, 0 ≤ z.y i) ∧ (∃ i, 1 ≤ z.y i) ∧
  (∀ i, z.y i ≤ Real.exp (B / x.a)) ∧
  (∀ u : Sym (Fin (r+3)) x.a, |z.t * multisetWeight z.y u| < 1) ∧
  (∀ u : Sym (Fin (r+3)) x.b, |z.t * multisetWeight z.y u| < 1) ∧
  (∀ j : ℕ, completeValue (fun i => z.y i ^ (j+1)) x.a ≤ x.box * K^(j+1)) ∧
  |Real.log z.t + Real.log (x.box / x.a)| ≤ L ∧
  x.box * (z.t * K * Real.exp ((B + Fintype.card (Fin (r+3))) *
    ((x.b:ℝ) - x.a) / x.a)) ≤ M * x.a

theorem DiscretePoint.difference {z : DiscretePoint r} {x : Configuration r} {B K M L : ℝ}
    (hz : z.Control x B K M L) (hB : 0 ≤ B) (hK : 0 ≤ K)
    (hbox : 2*M ≤ x.box/x.a) (weight : Fin (r+3) → ℝ) :
    |z.objective x.b x.a weight - z.objective x.a x.b weight +
      ((x.b:ℝ)-x.a)*Real.log z.t| ≤
      2 * M * (B + Fintype.card (Fin (r+3))) * ((x.b:ℝ)-x.a) := by
  obtain ⟨ht,hy,hl,hyB,hda,hdb,hsize,_,hq⟩ := hz
  have ha := x.a_pos
  have hb : 0 < x.box := Finset.prod_pos fun _ _ => by positivity
  let u := (B + Fintype.card (Fin (r+3))) * ((x.b:ℝ) - x.a) / x.a
  have hu : 0 ≤ u := div_nonneg (mul_nonneg (by positivity)
    (sub_nonneg.mpr (by exact_mod_cast x.a_le_b))) ha.le
  have small : z.t*K*Real.exp u ≤ 1/2 := by
    apply le_of_mul_le_mul_left _ hb
    exact hq.trans (by linarith only [(le_div_iff₀ ha).mp hbox])
  obtain ⟨h₁,h₂⟩ := discretePressure_difference_bound (show 0 < x.a by have := x.a_ge_two; omega)
    x.a_le_b ht.le hb.le hB hK hy hl hyB hda hdb hsize small
  unfold objective
  rw [show discretePressure z.y x.a z.t - _ - _ - (discretePressure z.y x.b z.t - _ - _) +
    ((x.b:ℝ)-x.a)*Real.log z.t = -(discretePressure z.y x.b z.t -
      discretePressure z.y x.a z.t) by ring,abs_neg,abs_of_nonneg h₁]
  refine h₂.trans ?_
  calc
    _ = 2*u*(x.box*(z.t*K*Real.exp u)) := by dsimp only [u]; ring
    _ ≤ 2*u*(M*x.a) := mul_le_mul_of_nonneg_left hq (by positivity)
    _ = _ := by dsimp [u]; field_simp

/-- Paired local asymptotics for the discrete Euler products in the
large-box regime. The two evaluations use the same shifted weights. -/
structure DiscreteExpansion (F Q : Configuration r → ℝ) (s : CaseSequence r) where
  z : ℕ → Bool → DiscretePoint r
  weight : ℕ → Fin (r+3) → ℝ
  B : ℝ
  K : ℝ
  M : ℝ
  L : ℝ
  hB : 0 ≤ B
  hK : 0 ≤ K
  radii : ∀ᶠ n in atTop, ∀ i, (z n i).Control (s n) B K M L
  minima : ∀ᶠ n in atTop,
    (z n false).objective (s n).a (s n).b (weight n) ≤
      (z n true).objective (s n).a (s n).b (weight n) ∧
    (z n true).objective (s n).b (s n).a (weight n) ≤
      (z n false).objective (s n).b (s n).a (weight n)
  coeff : AbsoluteExpansion (F ∘ s) (Q ∘ s)
    (fun n => (z n false).objective (s n).a (s n).b (weight n))
    (fun n => (z n true).objective (s n).b (s n).a (weight n))

theorem DiscreteExpansion.to_large (p : DiscreteExpansion F Q s)
    (hbox : Tendsto (fun n => (s n).box / (s n).a) atTop atTop) :
    Nonempty (LargeBoxSaddleBounds F Q s) := by
  obtain ⟨R,hR,herr⟩ := p.coeff.paired.bounded
  refine ⟨{
    source := fun n i => (p.z n i).objective (s n).a (s n).b (p.weight n)
    target := fun n i => (p.z n i).objective (s n).b (s n).a (p.weight n)
    ts := fun n => (p.z n false).t
    tt := fun n => (p.z n true).t
    saddleBound := p.L
    pressureBound := 2*p.M*(p.B+Fintype.card (Fin (r+3)))
    prefactorBound := R
    prefactor_nonneg := hR.le
    bounds := ?_ }⟩
  filter_upwards [p.coeff.paired.logs,herr,p.radii,p.minima,hbox.eventually
    (eventually_ge_atTop (2*p.M))] with n hlog he hr hm hh
  have hl (i : Bool) : |Real.log (p.z n i).t + Real.log ((s n).box / (s n).a)| ≤ p.L :=
    (hr i).2.2.2.2.2.2.2.1
  refine ⟨hlog.1,hlog.2.1,hm.1,hm.2,hl _,hl _,DiscretePoint.difference (hr _) p.hB p.hK hh _,
    DiscretePoint.difference (hr _) p.hB p.hK hh _,?_⟩
  simp only [Function.comp_apply] at hlog
  rw [hlog.2.2,sub_right_comm,sub_self,zero_sub,abs_neg]
  exact he

def DiscreteLocalInput (F Q : Configuration r → ℝ) : Prop :=
  ∀ C : ℝ, 1 < C → ∀ s : CaseSequence r, Tendsto (fun n ↦ (s n).a) atTop atTop →
    (∀ᶠ n in atTop, (s n).a < (s n).b) →
    (∀ᶠ n in atTop, ((s n).b : ℝ) ≤ C * (s n).a) →
    Tendsto (fun n ↦ (s n).box / (s n).a) atTop atTop →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Nonempty (DiscreteExpansion F Q (s ∘ φ))

theorem largeBox_of_discrete (h : DiscreteLocalInput F Q) : LargeBoxSaddleInput F Q := by
  intro C hC s ha hab hb hbox
  obtain ⟨φ,hφ,⟨p⟩⟩ := h C hC s ha hab hb hbox
  exact ⟨φ,hφ,p.to_large (hbox.comp hφ.tendsto_atTop)⟩

end
end Foulkes.FixedScale
