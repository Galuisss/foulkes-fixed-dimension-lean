import Foulkes.FixedScale.LargeBox.Control
import Foulkes.FixedScale.EulerFourier

namespace Foulkes.FixedScale.LargeBox
open Filter Topology Finset Foulkes.Finite Real MeasureTheory OAI.Problem346.FiniteCharacter
noncomputable section

variable {r n d : ℕ} {x : Configuration r}

namespace Saddle

def exponent (z : Saddle x n d) := z.radius.objective n d (weight x)
def logRadius (z : Saddle x n d) :=
  (n:ℝ)*z.u + ∑ i, ((x.rows i + weightStaircase (r+3) i:ℕ):ℝ) * z.v i

def integral (z : Saddle x n d) : ℂ :=
  ∫ p, eulerWeylIntegrand n d x.rows (fun i => (z.radius.y i : ℂ)) (z.radius.t:ℂ) p
    ∂eulerWeylMeasure (r+3)

/-- The normalized integral includes the Weyl shift and the difference
between the row lengths and the positive loads of the saddle. -/
def mass (z : Saddle x n d) : ℝ :=
  exp (-z.exponent-z.logRadius) * z.integral.re

theorem inversion (z : Saddle x n d) :
    (schurMultiplicity n d x.rows:ℝ) = exp z.exponent * z.mass := by
  have hc (α : InnerWeights (r+3) d) :
      ‖(z.radius.t:ℂ)‖ * (∏ i, ‖(z.radius.y i : ℂ)‖ ^ α.val i) < 1 := by
    have he := exp_lt_one_iff.mpr (z.eqs.2.1 α)
    rw [exp_weight] at he
    simp only [Complex.norm_real,norm_eq_abs,abs_of_pos (z.pos _),
      abs_of_pos (show 0 < z.radius.t from exp_pos _)]
    exact he
  have hr : ((schurMultiplicity n d x.rows:ℝ)*exp z.logRadius:ℝ) = z.integral.re := by
    apply Complex.ofReal_injective
    suffices h : (↑((schurMultiplicity n d x.rows:ℝ)*exp z.logRadius) : ℂ) = z.integral by
      exact congrArg Complex.ofReal (by simpa only [Complex.ofReal_re] using congrArg Complex.re h)
    rw [integral,← schurMultiplicity_mul_radii_eq_euler_product_integral _ _ _ _ _ hc]
    simp only [logRadius,exp_add,Real.exp_sum,Real.exp_nat_mul,Complex.ofReal_mul,
      Complex.ofReal_prod,Complex.ofReal_pow,Complex.ofReal_intCast,radius,point,mul_assoc]
  rw [mass,← hr, ← mul_assoc,← exp_add,show z.exponent + (-z.exponent-z.logRadius) =
    -z.logRadius by ring,exp_neg]
  field_simp

theorem minimal (z : Saddle x n d) {n' d' : ℕ} (z' : Saddle x n' d') :
    z.exponent ≤ z'.radius.objective n d (weight x) :=
  z.data.2.2 _ z'.data.1 _ z'.v_nonpos

end Saddle

def src (x : Configuration r) : Saddle x x.a x.b :=
  (exists_saddle x rfl le_rfl x.a_le_b).some

def tgt (x : Configuration r) : Saddle x x.b x.a :=
  (exists_saddle x (Nat.mul_comm _ _) x.a_le_b le_rfl).some

/-- Only the joint Euler integrals enter the remaining limit. Their
radii are fixed by the degree and shape, with the first letter equal to one. -/
def IntegralLimit (r : ℕ) : Prop :=
  ∀ C : ℝ, 1 < C → ∀ s : CaseSequence r, Tendsto (fun n => (s n).a) atTop atTop →
    (∀ᶠ n in atTop, (s n).a < (s n).b) →
    (∀ᶠ n in atTop, ((s n).b : ℝ) ≤ C * (s n).a) →
    Tendsto (fun n => (s n).volumeRatio) atTop atTop →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Nonempty (AbsoluteExpansion
      (fun n => (src (s (φ n))).mass) (fun n => (tgt (s (φ n))).mass) 0 0)

private def restore {s : CaseSequence r}
    (p : AbsoluteExpansion (fun n => (src (s n)).mass) (fun n => (tgt (s n)).mass) 0 0) :
    AbsoluteExpansion (Configuration.sourceMultiplicity ∘ s) (Configuration.targetMultiplicity ∘ s)
      (fun n => (src (s n)).exponent) (fun n => (tgt (s n)).exponent) where
  l := p.l
  P := p.P
  x := p.x
  width := p.width
  width_nonneg := p.width_nonneg
  gaps := p.gaps
  left := p.left
  right := p.right
  common := p.common
  c := p.c
  d := p.d
  hc := p.hc
  hd := p.hd
  coeff := by
    filter_upwards [p.coeff] with n hn
    refine ⟨hn.1,?_,?_⟩
    · change (schurMultiplicity _ _ _:ℝ) = _
      rw [(src (s n)).inversion,hn.2.1,Pi.zero_apply,exp_zero]; ring
    · change (schurMultiplicity _ _ _:ℝ) = _
      rw [(tgt (s n)).inversion,hn.2.2,Pi.zero_apply,exp_zero]; ring

theorem expansion_of_integral {C : ℝ} (hC : 1 < C) {s : CaseSequence r}
    (ha : Tendsto (fun n => (s n).a) atTop atTop)
    (hb : ∀ᶠ n in atTop, ((s n).b:ℝ) ≤ C*(s n).a)
    (hW : Tendsto (fun n => (s n).volumeRatio) atTop atTop)
    (p : AbsoluteExpansion (fun n => (src (s n)).mass) (fun n => (tgt (s n)).mass) 0 0) :
    Nonempty (DiscreteExpansion Configuration.sourceMultiplicity Configuration.targetMultiplicity s) := by
  let z := fun n (i : Bool) => if i then (tgt (s n)).radius else (src (s n)).radius
  refine ⟨{
    z := z
    weight := fun n => weight (s n)
    B := 0
    K := Saddle.K r C
    M := Saddle.M r C
    L := Saddle.gaugeBound r C
    hB := le_rfl
    hK := zero_le_one.trans (Saddle.K_ge hC.le)
    radii := ?_
    minima := Eventually.of_forall fun _ => ⟨(src _).minimal (tgt _),(tgt _).minimal (src _)⟩
    coeff := restore (s:=s) p }⟩
  filter_upwards [ha.eventually (eventually_ge_atTop (r+3)),hb,
    hW.eventually (eventually_ge_atTop 2)] with n h₁ h₂ h₃
  intro i
  cases i with
  | false =>
    exact (src _).control hC.le h₁ (le_mul_of_one_le_left (s n).a_pos.le hC.le) h₂ h₃
  | true => exact (tgt _).control hC.le h₁ h₂ h₂ h₃

theorem discrete_input (limit : IntegralLimit r) :
    DiscreteLocalInput (r:=r) Configuration.sourceMultiplicity Configuration.targetMultiplicity := by
  intro C hC s ha hlt hb hW
  obtain ⟨φ,hφ,⟨p⟩⟩ := limit C hC s ha hlt hb hW
  have ht := hφ.tendsto_atTop
  exact ⟨φ,hφ,expansion_of_integral hC (s:=s ∘ φ) (ha.comp ht) (ht.eventually hb) (hW.comp ht) p⟩

end
end Foulkes.FixedScale.LargeBox
