import Foulkes.Transition.ActiveReal.Basic
import Foulkes.Transition.ActiveGap

namespace Foulkes.FixedScale.Transition.ActiveGapReal

open Finset Real Spatial Foulkes.Finite
open scoped Classical
noncomputable section

variable {r a b : ℕ}

/-- The pressure uses the same nonsingleton atoms as the real saddle. -/
def finitePressure (d : ℕ) (u : ℝ) (v : Fin (r+2) → ℝ) :=
  pressure (parts (r+2) d 2) u v

def finiteAction (q : Configuration r) (n d : ℕ) (u : ℝ) (v : Fin (r+2) → ℝ) :=
  objective (parts (r+2) d 2) u (ActiveReal.loads q) v - (n:ℝ)*u

private def degree {k d : ℕ} (α : Spatial.Atom k d) := ∑ i, part α i

private def lowParts (r d : ℕ) : Finset (Spatial.Atom (r+2) d) :=
  univ.filter fun α => degree α < 2

private def lowSum (d : ℕ) (u : ℝ) (v : Fin (r+2) → ℝ) :=
  ∑ α ∈ lowParts r d, binaryPotential (logAt α u v)

private def complete {k d : ℕ} (p : Fin k → ℕ) (hp : ∑ i,p i ≤ d) : Spatial.Atom k d :=
  ⟨Fin.cons (d-∑ i,p i) p,mem_piAntidiag.mpr ⟨by
    rw [Fin.sum_univ_succ,Fin.cons_zero]
    simp only [Fin.cons_succ]
    exact Nat.sub_add_cancel hp,by simp⟩⟩

private theorem part_complete {k d : ℕ} (p : Fin k → ℕ) (hp : ∑ i,p i ≤ d) :
    part (complete p hp) = p := rfl

private theorem lowSum_eq (ha : 1 ≤ a) (hb : 1 ≤ b) (u : ℝ) (v : Fin (r+2) → ℝ) :
    lowSum a u v = lowSum b u v := by
  unfold lowSum
  let f (α : Spatial.Atom (r+2) a) (hα : α ∈ lowParts r a) : Spatial.Atom (r+2) b :=
    complete (part α) ((Nat.le_of_lt_succ (mem_filter.mp hα).2).trans hb)
  refine sum_bij f ?_ ?_ ?_ (fun _ _ => rfl)
  · intro α hα
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hα).2⟩
  · intro α _ β _ h
    exact part_injective (congrArg (fun β : Spatial.Atom (r+2) b => part β) h)
  · intro β hβ
    have hD := (mem_filter.mp hβ).2
    refine ⟨complete (part β) ((Nat.le_of_lt_succ hD).trans ha),
      mem_filter.mpr ⟨mem_univ _,hD⟩,?_⟩
    apply part_injective
    rfl

private theorem discrete_eq (d : ℕ) (u : ℝ) (v : Fin (r+2) → ℝ) :
    discretePressure (exp ∘ Fin.cons 0 v) d (exp u) = finitePressure d u v+lowSum d u v := by
  unfold discretePressure
  rw [LargeBox.sum_weight_eq (f:=fun z => -log (1-exp u*z))]
  have hh (α : Spatial.Atom (r+2) d) :
      -log (1-exp u*innerRealWeight (exp ∘ Fin.cons 0 v) α) =
        binaryPotential (logAt α u v) := by
    have he := logAt_exp α u v 0
    simp only [Nat.zero_add,pow_one] at he
    simp only [binaryPotential,he,innerRealWeight,Fin.prod_univ_succ (n:=r+2),
      Function.comp_apply,Fin.cons_zero,Fin.cons_succ,exp_zero,one_pow,one_mul,part]
  simp_rw [hh]
  unfold finitePressure pressure parts lowSum lowParts degree
  simpa only [not_le] using
    (sum_filter_add_sum_filter_not (univ : Finset (Spatial.Atom (r+2) d))
      (fun α => 2 ≤ ∑ i, part α i) (fun α => binaryPotential (logAt α u v))).symm

theorem finitePressure_degree_increment (ha : 1 ≤ a) (hab : a ≤ b)
    (u : ℝ) (v : Fin (r+2) → ℝ) :
    finitePressure b u v-finitePressure a u v =
      ∑ h ∈ Ico (a+1) (b+1),
        (axisShell (exp (v 0)) (exp u) h+
          positiveColorShell (exp (v 0)) (exp u)
            (fun i : Fin (r+1) => exp (v i.succ-v 0)) h) := by
  have hh := pressure_degree_increment (r:=r+1) hab u (Fin.cons 0 v) rfl
  rw [discrete_eq,discrete_eq,← lowSum_eq ha (ha.trans hab)] at hh
  have hc : colorRatios (Fin.cons 0 v) = fun i : Fin (r+1) => exp (v i.succ-v 0) := rfl
  simpa only [Fin.cons_succ,hc,add_sub_add_right_eq_sub] using hh

theorem finitePressure_degree_bound (ha : 1 ≤ a) (hab : a ≤ b)
    {u : ℝ} (hu : u ≤ 0) {v : Fin (r+2) → ℝ} (hv : v 0 < 0)
    (hc : ∀ i : Fin (r+1), v i.succ < v 0) :
    let x := exp (v 0)
    let z := exp u
    finitePressure b u v-finitePressure a u v ≤
      z*x^(a+1)*(1-x^(b-a))/((1-x)*(1-z*x^(a+1))) *
        ∏ i : Fin (r+1), (1-exp (v i.succ-v 0))⁻¹ := by
  have hh := pressure_degree_increment_bound (r:=r+1) hab hu (Fin.cons 0 v) rfl hv hc
  dsimp only at hh ⊢
  rw [discrete_eq,discrete_eq,← lowSum_eq ha (ha.trans hab)] at hh
  simpa only [Fin.cons_succ,colorRatios,add_sub_add_right_eq_sub] using hh

/-- The count and load equations certify a global minimum on the real
spatial domain. This includes the boundary u=0 for nonempty atoms. -/
theorem centered_min {q : Configuration r} {n d : ℕ} {x : Sample r}
    (hx : ActiveReal.Centered q n d x) {u : ℝ} (hu : u ≤ 0)
    {v : Fin (r+2) → ℝ} (hv : ∀ i,v i < 0) :
    finiteAction q n d x.u x.z.v ≤ finiteAction q n d u v := by
  have hd := hx.degree
  subst d
  let S := parts (r+2) x.d 2
  let f (α : Spatial.Atom (r+2) x.d) := binaryDensity (logAt α x.u x.z.v)
  have hterm (α : Spatial.Atom (r+2) x.d) :
      f α*(logAt α u v-logAt α x.u x.z.v) =
        (u-x.u)*f α + ∑ i, (part α i:ℝ)*f α*(v i-x.z.v i) := by
    rw [show logAt α u v-logAt α x.u x.z.v =
      (u-x.u)+∑ i,(part α i:ℝ)*(v i-x.z.v i) by
        simp only [logAt,mul_sub,sum_sub_distrib]; ring,mul_add,mul_sum]
    rw [mul_comm (f α) (u-x.u)]
    congr 1
    exact sum_congr rfl (fun _ _ => by ring)
  have hh := sum_le_sum (s:=S) (fun α hα =>
    binaryPotential_support (logAt_neg x.z.count x.z.neg (nonsingleton _ _ α hα))
      (logAt_neg hu hv (nonsingleton _ _ α hα)))
  change (∑ α ∈ S, (binaryPotential (logAt α x.u x.z.v) +
      f α*(logAt α u v-logAt α x.u x.z.v))) ≤ _ at hh
  simp_rw [hterm,sum_add_distrib,← mul_sum] at hh
  rw [sum_comm (s:=S)] at hh
  have hsum (i : Fin (r+2)) :
      (∑ α ∈ S,(part α i:ℝ)*f α*(v i-x.z.v i)) =
        ActiveReal.loads q i*(v i-x.z.v i) := by
    rw [← sum_mul,← hx.loads]
    exact congrArg (fun y : ℝ => y*(v i-x.z.v i)) (x.z.eqs i)
  simp_rw [hsum] at hh
  change pressure S x.u x.z.v+((u-x.u)*x.z.countMean+
    ∑ i, ActiveReal.loads q i*(v i-x.z.v i)) ≤ pressure S u v at hh
  rw [hx.mean] at hh
  simp only [mul_sub,sum_sub_distrib] at hh
  unfold finiteAction objective
  simp only [mul_neg,sum_neg_distrib]
  linarith only [hh]

theorem same_point_gain (q : Configuration r) (n a b : ℕ)
    (u : ℝ) (v : Fin (r+2) → ℝ) :
    finiteAction q n a u v-finiteAction q a b u v =
      ((n:ℝ)-a)*(-u) - (finitePressure b u v-finitePressure a u v) := by
  unfold finiteAction objective finitePressure
  ring

theorem centered_gain_of_shell {q : Configuration r} {n a b : ℕ} {x y : Sample r}
    (hy : ActiveReal.Centered q a b y) {D : ℝ}
    (hD : finitePressure b x.u x.z.v-finitePressure a x.u x.z.v+D ≤ ((n:ℝ)-a)*(-x.u)) :
    D ≤ finiteAction q n a x.u x.z.v-finiteAction q a b y.u y.z.v := by
  have hh := centered_min hy x.z.count x.z.neg
  have hg := same_point_gain q n a b x.u x.z.v
  linarith only [hD,hh,hg]

theorem adjacent_gain_of_shell {q : Configuration r} {j : ℕ}
    {newTarget oldTarget newSource oldSource : Sample r}
    (h₀ : ActiveReal.Centered q j q.a oldTarget)
    (h₃ : ActiveReal.Centered q q.a (j+1) newSource)
    {D : ℝ}
    (hD : finitePressure (j+1) oldSource.u oldSource.z.v-
      finitePressure j oldSource.u oldSource.z.v + D ≤ -newTarget.u) :
    D ≤ (finiteAction q (j+1) q.a newTarget.u newTarget.z.v-
      finiteAction q q.a (j+1) newSource.u newSource.z.v) -
      (finiteAction q j q.a oldTarget.u oldTarget.z.v-
      finiteAction q q.a j oldSource.u oldSource.z.v) := by
  have hT := centered_min h₀ newTarget.z.count newTarget.z.neg
  have hS := centered_min h₃ oldSource.z.count oldSource.z.neg
  unfold finiteAction objective finitePressure at *
  rw [Nat.cast_succ] at *
  linarith only [hT,hS,hD]

end
end Foulkes.FixedScale.Transition.ActiveGapReal
