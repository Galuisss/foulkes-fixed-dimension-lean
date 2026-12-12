import Foulkes.FixedScale.ShiftDense.LowGap
import Foulkes.FixedScale.ShiftDense.High
import Foulkes.FixedScale.ShiftSparse.Picked

namespace Foulkes.FixedScale.ShiftDense
open Finset Filter Topology Real Foulkes.Finite Parts Spatial ShiftSparse
noncomputable section
variable {r : ℕ}

def rows (x : Configuration r) := fun i : Fin (r+2) => x.rows i.succ

structure Route (x : Configuration r) where
  σ : Fin (r+2) → ℕ
  i : Fin (r+2)
  strip : Horizontal (rows x) σ (x.a+1)
  full : rowLift σ i (x.a+1) = rows x
  cap : x.a+1 ≤ rows x i-σ i
  near : x.second ≤ σ i+(r+2)*(x.a+1)

structure Room (x : Configuration r) : Prop where
  normal : x.Normal
  wide : 2*((r+2)*(x.a+1)) ≤ x.second
  size : 2*buffer r ≤ (x.a:ℝ)
  lower : 2^(r+3) < x.m/2
  upper : 2*x.m < endpointConstant r 1*(x.a:ℝ)^2
  tilt : 2*(r+3:ℝ)*log x.a ≤ x.aScale

variable {x : Configuration r}

def Room.route (h : Room x) : Route x :=
  let t := strip_near_top (μ:=rows x) (n:=x.a+1) (fun _ _ h => x.sorted (Fin.succ_le_succ_iff.mpr h))
    (show (r+2)*(x.a+1) ≤ x.second by have := h.wide;omega)
  ⟨t.choose,t.choose_spec.choose,t.choose_spec.choose_spec.1,t.choose_spec.choose_spec.2.1,
    t.choose_spec.choose_spec.2.2.1,t.choose_spec.choose_spec.2.2.2⟩

theorem A_pos (h : x.Normal) : 0 < x.aScale :=
  div_pos (x.a_pos.trans h.1) x.scale_pos

namespace Route
variable (p : Route x) {t : ℝ}

def W (t : ℝ) := lift (shiftedLoads p.σ) p.i t
def R (t : ℝ) := liftScale (shiftedLoads p.σ) p.i t
def A (t : ℝ) := p.W t 0/p.R t
def u := adaptiveTilt (shiftedLoads p.σ) p.i (log x.a)

theorem full_load : p.W (x.a+1:ℕ) = shiftedLoads (rows x) := by
  rw [W,← shiftedLoads_lift,p.full]

theorem scale (ht : 0 ≤ t) : Scale (p.W t) (p.R t) :=
  liftScale_spec_of_nonneg (shiftedLoads_pos _) _ ht

theorem tilt_eq (ht : 0 ≤ t) : p.u t = -(log x.a / p.A t) := by
  rw [u,adaptiveTilt_eq _ _ ht,neg_div];rfl

theorem cap_le (ht : t ≤ ((x.a+1:ℕ):ℝ)) : t ≤ (rows x p.i-p.σ p.i:ℕ) :=
  ht.trans (Nat.cast_le.mpr p.cap)

theorem bounds (ht : t ∈ Set.Icc (0:ℝ) ((x.a+1:ℕ):ℝ)) (j) :
    shiftedLoads p.σ j ≤ p.W t j ∧ p.W t j ≤ shiftedLoads (rows x) j :=
  shiftedLoads_real_lift_bounds p.strip _ ht.1 (p.cap_le ht.2) j

theorem position (h : Room x) : x.second ≤ 2*p.σ p.i := by
  have := h.wide
  have := p.near
  omega

theorem twice (h : Room x) (ht : t ∈ Set.Icc (0:ℝ) ((x.a+1:ℕ):ℝ)) (j) :
    (rows x j:ℝ) ≤ 2*p.W t j := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (p.bounds ht j).1 (by norm_num))
  have hs : rows x j ≤ 2*p.σ j := by
    by_cases hj : j=p.i
    · subst j
      exact (show rows x p.i ≤ x.second from x.sorted (Fin.succ_le_succ_iff.mpr
        (Fin.zero_le p.i))).trans (p.position h)
    have hh := congrFun p.full j
    simp only [rowLift,hj,ite_false,add_zero] at hh
    omega
  unfold shiftedLoads youngShifted
  exact_mod_cast hs.trans (Nat.mul_le_mul_left _ (by omega))

theorem scale_bounds (h : Room x) (ht : t ∈ Set.Icc (0:ℝ) ((x.a+1:ℕ):ℝ)) :
    x.scale ≤ 2*p.R t ∧ p.R t ≤ (r+3:ℝ)*x.scale := by
  have hr := p.scale ht.1
  exact ⟨(configuration_scale x).rel_le hr (by norm_num) (fun j =>
    zero_le_one.trans ((shiftedLoads_pos _ _).trans (p.bounds ht j).1)) (p.twice h ht),
    shiftedLoads_le_scale x hr (fun j => (p.bounds ht j).2)⟩

theorem head_gap (ht : t ∈ Set.Icc (0:ℝ) ((x.a+1:ℕ):ℝ)) :
    p.W t 0 - p.W t p.i ≤ (r+2:ℝ)*((x.a:ℝ)+2) := by
  have hl := (p.bounds ht p.i).1
  have hu := (p.bounds ht 0).2
  have he : (rows x 0:ℝ) ≤ (p.σ p.i:ℝ)+(r+2:ℝ)*((x.a:ℝ)+1) := by exact_mod_cast p.near
  have hn : (weightStaircase (r+2) 0:ℝ) ≤ r+2 := by
    exact_mod_cast (show weightStaircase (r+2) 0 ≤ r+2 by unfold weightStaircase;omega)
  unfold shiftedLoads youngShifted at hl hu
  push_cast at hl hu
  linarith only [he,hl,hu,hn,Nat.cast_nonneg (α:=ℝ) (weightStaircase (r+2) p.i)]

theorem head_bounds (h : Room x) (ht : t ∈ Set.Icc (0:ℝ) ((x.a+1:ℕ):ℝ)) :
    x.m/2 ≤ p.W t 0 ∧ p.W t 0 ≤ 2*x.m := by
  have he : x.m ≤ 2*p.W t 0 := p.twice h ht 0
  have hf : p.W t 0 ≤ x.m+(r+2:ℝ) :=
    (row_lift_geometry x p.strip p.i ht.1 (p.cap_le ht.2)).2.1
  have hh : (r+2:ℝ) ≤ x.m := by
    have ha := h.wide
    rw [Nat.mul_succ] at ha
    exact_mod_cast (show r+2 ≤ x.second by omega)
  constructor <;> linarith only [he,hf,hh]

theorem head_scale (h : Room x) (ht : t ∈ Set.Icc (0:ℝ) ((x.a+1:ℕ):ℝ)) :
    x.aScale ≤ 2*(r+3:ℝ)*p.A t ∧ p.A t ≤ 4*x.aScale := by
  have hs := p.scale_bounds h ht
  have hw := p.head_bounds h ht
  have hr := (p.scale ht.1).pos
  have hm := x.a_pos.trans h.normal.1
  have hl := x.scale_pos
  unfold A Configuration.aScale
  rw [← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ hl hr,div_le_div_iff₀ hr hl]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hs.2 hm.le,
      mul_le_mul_of_nonneg_right hw.1 (mul_nonneg (by positivity : (0:ℝ) ≤ r+3) hl.le)]
  linarith only [mul_le_mul_of_nonneg_left hs.1 hm.le,mul_le_mul_of_nonneg_right hw.2 hl.le]

theorem regular (h : Room x) (ht : t ∈ Set.Icc (0:ℝ) ((x.a+1:ℕ):ℝ)) :
    Regular x.a (p.W t) 1 := by
  have hw := p.head_bounds h ht
  exact ⟨h.size,fun j => (shiftedLoads_pos _ _).trans (p.bounds ht j).1,
    shiftedLoads_real_lift_strict p.strip p.i ht.1 (p.cap_le ht.2),
    h.lower.trans_le hw.1,hw.2.trans_lt h.upper⟩

theorem tilt (h : Room x) (ht : t ∈ Set.Icc (0:ℝ) ((x.a+1:ℕ):ℝ)) :
    p.u t ∈ Set.Icc (-1:ℝ) 0 := by
  have ht' := le_of_mul_le_mul_left (h.tilt.trans (p.head_scale h ht).1)
    (by positivity : 0 < 2*(r+3:ℝ))
  rw [p.tilt_eq ht.1]
  exact ⟨neg_le_neg ((div_le_one (x.log_a_pos.trans_le ht')).mpr ht'),
    neg_nonpos.mpr (div_nonneg x.log_a_pos.le (x.log_a_pos.trans_le ht').le)⟩

abbrev Pick := RoundedCount (d:=x.a) p.σ p.i (log x.a) 1 0 ((x.a+1:ℕ):ℝ)

def last {r : ℕ} {x : Configuration r} : ℝ := ((x.a+1:ℕ):ℝ)

theorem last_mem : last (x:=x) ∈ Set.Icc (0:ℝ) ((x.a+1:ℕ):ℝ) :=
  ⟨Nat.cast_nonneg _,le_rfl⟩

def base (h : Room x) : Sample r where
  d := x.a
  L := youngShifted (rows x)
  n := x.a+1
  u := p.u (last (x:=x))
  z := by
    let z := (p.regular h last_mem).solve (p.tilt h last_mem)
    exact ⟨z.v,z.count,z.neg,z.strict,z.fits,fun i => (z.eqs i).trans (by
      rw [last,p.full_load,shiftedLoads,Nat.cast_add,Nat.cast_one])⟩

theorem base_w (h : Room x) : (p.base h).w = p.W (last (x:=x)) := by
  rw [last,full_load]
  funext i
  simp [Sample.w,base,shiftedLoads]

theorem base_scale (h : Room x) : Scale (p.base h).w (p.R (last (x:=x))) := by
  rw [p.base_w h]
  exact p.scale last_mem.1

theorem pick (h : Room x) (hl : (p.base h).z.countMean ≤ last (x:=x)) :
    Nonempty p.Pick := by
  let m := last (x:=x)
  have hm : 0 ≤ m := last_mem.1
  let X := Set.Icc (0:ℝ) m
  let lo : X := ⟨0,Set.left_mem_Icc.mpr hm⟩
  let hi : X := ⟨m,Set.right_mem_Icc.mpr hm⟩
  have hw : Continuous (fun t : X => p.W t.val) := by
    apply continuous_pi
    intro j
    unfold W lift
    split_ifs <;> fun_prop
  have hu : Continuous (fun t : X => p.u t.val) :=
    (continuous_adaptiveTilt (shiftedLoads_pos p.σ) _ _).comp continuous_subtype_val
  let : PreconnectedSpace X := Subtype.preconnectedSpace isPreconnected_Icc
  have h₁ (y : Saddle x.a (p.W hi.val) (p.u hi.val)) : y.countMean ≤ hi.val := by
    rw [y.eq ((p.regular h hi.property).solve (p.tilt h hi.property)) (p.regular h hi.property).two]
    exact hl
  have h₀ (y : Saddle x.a (p.W lo.val) (p.u lo.val)) : lo.val ≤ y.countMean :=
    (mul_nonneg (Saddle.floorConstant_pos _ _).le (p.scale lo.property.1).pos.le).trans
      (y.count_lower (p.regular h lo.property).lower (p.tilt h lo.property).1 (p.scale lo.property.1))
  obtain ⟨t,y,he⟩ := crossing (p:=fun t : X => p.W t.val) (a:=fun t => p.u t.val)
    (f:=fun t => t.val) (lo:=hi) (hi:=lo) hw hu continuous_subtype_val
    (fun t => p.regular h t.property) (fun t => p.tilt h t.property) h₁ h₀
  have hr : Regular x.a (shiftedLoads (rowLift p.σ p.i ⌊t.val⌋₊)) 1 := by
    rw [shiftedLoads_lift]
    exact p.regular h ⟨Nat.cast_nonneg _,(Nat.floor_le t.property.1).trans t.property.2⟩
  exact ⟨⟨t.val,t.property,t.property.1,y,he,p.tilt h t.property,hr,hr.solve (p.tilt h t.property)⟩⟩

end Route
end
end Foulkes.FixedScale.ShiftDense
