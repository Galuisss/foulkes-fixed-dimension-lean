import Foulkes.FixedScale.Spatial.Wall
import Foulkes.Transition.Box.SaddleEnvelope

namespace Foulkes.FixedScale.Spatial
open Finset Real Filter Topology Saddle Transition
open LargeBox (Phases jump)
open LargeBox.Saddle (chord chord_zero norm_chord chord_bound)
open scoped Classical
noncomputable section
variable {r : ℕ} {s : ℕ → Sample r} {B : Finset (Fin (r+2))} {L : Fin (r+2) → ℕ}
    {i j : Fin (r+2)} {M : ℝ} {joint : Bool}
open Equiv Walls
namespace Sample
variable (x : Sample r) (joint : Bool) (σ : Perm (Fin (r+2))) (v : Phases r)

variable {δ : ℝ} {p : Fin (r+2) → ℂ}

def logKernel := complexCenter (parts (r+2) x.d 2) x.u (x.psi joint v) (x.phi joint v)

def padding (joint : Bool) (v : Phases r) : ℝ := if joint then 1 else exp (-(v 0)^2)

theorem padding_pos : 0 < padding joint v := by unfold padding;split <;> positivity

theorem orbit_log (p : Fin (r+2) → ℂ) :
    x.logKernel joint v p = x.logKernel joint (x.orbit joint σ v) (p ∘ σ.symm) := by
  simp only [logKernel,complexCenter,parts,sum_filter,orbit_psi,orbit_phi]
  apply Fintype.sum_equiv (relabel x.d σ.symm)
  intro α
  have he : deformed x.u (p ∘ σ.symm) (relabel x.d σ.symm α) = deformed x.u p α := by
    rw [deformed,part_relabel,deformed]
    exact congrArg (fun a => Complex.exp (x.u+a)) (Equiv.sum_comp σ.symm
      (fun i => (part α i:ℂ)*p i))
  rw [he,log_relabel,part_relabel]
  simp only [Function.comp_apply,Equiv.sum_comp]

theorem orbit_base :
    x.logKernel joint v (base x.z.v ∘ σ) = x.z.localLog joint (x.orbit joint σ v) := by
  rw [x.orbit_log joint σ,Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id,
    logKernel,center_base];rfl

theorem orbit_disk (hp : p ∈ disk (x.z.v ∘ σ) (slack x.z.v ∘ σ) δ) :
    p ∘ σ.symm ∈ disk x.z.v (slack x.z.v) δ := by
  intro i
  simpa using hp (σ.symm i)

theorem log_holo (hδ : δ ≤ 1/4) (hp : p ∈ disk (x.z.v ∘ σ) (slack x.z.v ∘ σ) δ) :
    DifferentiableAt ℂ (x.logKernel joint v) p :=
  center_holo (nonsingleton _ _) x.z.count (v:=x.z.v ∘ σ) (fun i => x.z.neg (σ i)) hδ hp _ _

theorem log_cost (hw : 2^(r+3) < x.w 0) (hm : -M ≤ x.u) :
    x.z.quadratic (inflate x.z.v) (x.psi joint v) (x.phi joint v) ≤
      spectralCost r M * ((r+3:ℝ)*‖v‖^2) := by
  refine (x.z.quadratic_upper hw hm (v:=inflate x.z.v) (fun _ => le_rfl) _ _).trans
    (mul_le_mul_of_nonneg_left ((x.z.diagonal_scale joint v).trans ?_) (upper_pos _ _).le)
  have hh := sum_le_sum (s:=univ) (fun i _ => show (v i)^2 ≤ ‖v‖^2 by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _)
      (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm v i) _)
  simpa using hh

def budget (r : ℕ) (M : ℝ) := 8*spectralCost r M*(r+3:ℝ)*orbitBound r M^2

theorem budget_pos (r : ℕ) (M : ℝ) : 0 < budget r M := by
  have := upper_pos r M
  have := zero_lt_one.trans_le (orbitBound_ge r M)
  unfold budget;positivity

theorem log_shift_bound (hw : 2^(r+3) < x.w 0) (hm : -M ≤ x.u)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/4) (hsmall : δ*budget r M ≤ 1)
    (hv : ‖x.orbit joint σ v‖ ≤ orbitBound r M*‖v‖)
    (hp : p ∈ disk (x.z.v ∘ σ) (slack x.z.v ∘ σ) (δ/(1+‖v‖^2))) :
    ‖Complex.exp (x.logKernel joint v p)‖ ≤
      exp 1 * ‖Complex.exp (x.z.localLog joint (x.orbit joint σ v))‖ := by
  let H := 1+‖v‖^2
  let w := x.orbit joint σ v
  have hd : δ/H ≤ 1/4 := (div_le_self hδ.le (le_add_of_nonneg_right (sq_nonneg _))).trans hδ'
  have hh := center_bound (nonsingleton (r+2) x.d) x.z.count x.z.neg
    (by unfold H;positivity : 0 ≤ δ/H) hd (x.orbit_disk σ hp) (x.psi joint w) (x.phi joint w)
  have he := (Complex.re_le_norm _).trans (hh.trans
    (mul_le_mul_of_nonneg_left (x.log_cost joint w hw hm) (by unfold H;positivity)))
  have hc : 8*(δ/H)*(spectralCost r M*((r+3:ℝ)*‖w‖^2)) ≤ 1 := by
    have hs := upper_pos r M
    have ht : 0 < H := by unfold H;positivity
    calc
      _ ≤ 8*(δ/H)*(spectralCost r M*((r+3:ℝ)*(orbitBound r M*‖v‖)^2)) := by
        gcongr
      _ = δ*budget r M*(‖v‖^2/H) := by unfold budget;ring
      _ ≤ 1 := (mul_le_of_le_one_left (by positivity) hsmall).trans
        ((div_le_one ht).mpr (le_add_of_nonneg_left zero_le_one))
  rw [x.orbit_log joint σ,Complex.norm_exp,Complex.norm_exp,← exp_add,exp_le_exp]
  exact sub_le_iff_le_add.mp (he.trans hc)

theorem domain_cube (h : v ∈ x.inversionDomain joint) : x.z.InAngleCube joint v :=
  ⟨abs_le.mpr ⟨h.1.1.le,h.1.2⟩,fun i => abs_le.mpr
    ⟨(h.2 i (Set.mem_univ _)).1.le,(h.2 i (Set.mem_univ _)).2⟩⟩

theorem envelope_pullback {K C : ℝ} (hK : 0 < K) (hC : 1 ≤ C)
    (hv : ‖v‖ ≤ C*‖x.orbit joint σ v‖) (N : ℕ)
    (hb : ‖Complex.exp (x.z.localLog joint (x.orbit joint σ v))‖ *
      padding joint (x.orbit joint σ v) ≤ K*(1+‖x.orbit joint σ v‖^2)^(-(N:ℝ))) :
    ‖Complex.exp (x.z.localLog joint (x.orbit joint σ v))‖ * padding joint v ≤
      K*(C^2)^N/(1+‖v‖^2)^N := by
  rw [padding,orbit_count,rpow_neg (by positivity),rpow_natCast,← div_eq_mul_inv] at hb
  refine hb.trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity),mul_assoc K,← mul_pow]
  have he := pow_le_pow_left₀ (norm_nonneg _) hv 2
  rw [mul_pow] at he
  have ht : 1+‖v‖^2 ≤ C^2*(1+‖x.orbit joint σ v‖^2) := by
    rw [mul_add,mul_one]
    exact add_le_add (one_le_pow₀ hC) he
  gcongr

end Sample

def HeadRoom (s : ℕ → Sample r) (joint : Bool) :=
  joint = true → ∀ᶠ t in atTop, (4*log 2)*width (s t).z.v 0 ≤ ((s t).d:ℝ)

theorem orbit_envelope (hr : Regime s M) (hc : CountWindow s joint) (hd : HeadRoom s joint)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1/4) (hsmall : δ*Sample.budget r M ≤ 1) (N : ℕ) :
    ∃ K > 0, ∀ᶠ t in atTop, ∀ (v : Phases r), v ∈ (s t).inversionDomain joint →
      ∀ σ : cluster s joint,
      ∀ p ∈ disk ((s t).z.v ∘ σ.val) (slack (s t).z.v ∘ σ.val) (δ/(1+‖v‖^2)),
        ‖Complex.exp ((s t).logKernel joint v p)‖ * Sample.padding joint v ≤ K/(1+‖v‖^2)^N := by
  obtain ⟨K,hK,he⟩ := eventually_localLog_polynomial_envelope
    (fun t => (s t).z) joint hr.large hr.tilt (fun hj => (hc.neg hj).and (hd hj)) hc.spread N
  have hb := orbitBound_ge r M
  have hb' := zero_lt_one.trans_le hb
  refine ⟨exp 1*(K*(orbitBound r M^2)^N),by positivity,?_⟩
  filter_upwards [he,hr.regular,orbit_both (joint:=joint) hr] with t he ht ho v hv σ p hp
  have hu := (s t).log_shift_bound joint σ.val v ht.1 ht.2 hδ hδ' hsmall (ho σ v).1 hp
  have hf := (s t).envelope_pullback joint σ.val v hK hb (ho σ v).2 N
    (he _ ((s t).domain_cube _ _ ((Sample.orbit_mem _ _ _ _).mpr hv)))
  rw [mul_div_assoc]
  exact (mul_le_mul_of_nonneg_right hu (Sample.padding_pos _ _).le).trans
    (by rw [mul_assoc];exact mul_le_mul_of_nonneg_left hf (exp_pos _).le)

theorem disk_inclusion {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1/4) :
    ∀ᶠ t in atTop, ∀ (v : Phases r) (σ : cluster s joint),
      disk ((s t).z.v ∘ σ.val) (slack (s t).z.v ∘ σ.val) (δ/(1+‖v‖^2)) ⊆
      disk (s t).z.v (slack (s t).z.v) 1 := by
  have ht := eventually_all.mpr fun σ : cluster s joint => eventually_all.mpr fun i =>
    ((σ.property.2 i).near (by norm_num : (0:ℝ)<1/2)).and (σ.property.2 i).compare
  filter_upwards [ht] with t ht v σ p hp i
  have he := hp i
  simp only [Function.comp_apply] at he
  have hu := (div_le_self hδ.le (le_add_of_nonneg_right (sq_nonneg ‖v‖))).trans hδ'
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((s t).z.v (σ.val i):ℂ) _).trans ?_
  rw [← Complex.ofReal_sub,Complex.norm_real,norm_eq_abs]
  linarith only [he,(ht σ i).1,(ht σ i).2.1,
    mul_le_mul_of_nonneg_right hu (slack_pos (s t).z.neg (σ.val i)).le]

end
end Foulkes.FixedScale.Spatial
