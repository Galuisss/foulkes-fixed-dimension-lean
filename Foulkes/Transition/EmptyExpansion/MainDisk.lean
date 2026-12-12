import Foulkes.Transition.EmptyExpansion.Amplitudes
import Foulkes.Transition.EmptyExpansion.Admissible
import Foulkes.Transition.EmptyExpansion.Change
import Foulkes.Transition.EmptyLocal.Assembly

namespace Foulkes.FixedScale.Transition.EmptyExpansion
open Filter Topology Finset Real CountCurve
noncomputable section
variable {r k : ℕ}
open Spatial EmptySign EmptyCenter EmptyMoments EmptyTaylor EmptyCurve EmptyLocal Walls Equiv
open LargeBox (Phases)
open LargeBox.Saddle (chord norm_chord)
variable {x : Sample r} {q : Configuration r} {ν : Fin (r+2) → ℝ}
    {t s ξ R δ ρ D T ε τ : ℝ} {G : Subgroup (Perm (Fin (r+2)))}

def decayOrder (r : ℕ) := (r+3)+2*wallDegree r+(r+2)

theorem in_central {V : Phases r} (hv : V ∈ centralDomain x G R) : ‖V‖ ≤ R := by
  have he : x.orbit false (1:G).val V = V := by
    funext i
    have hh : (Spatial.extend (1:G).val).symm i = i := by
      cases i using Fin.cases <;> simp [Spatial.extend]
      rfl
    rw [Sample.orbit,hh,Saddle.scale_eval,mul_div_cancel₀ _ (x.z.sizes_pos _ _).ne']
  simpa only [he] using hv 1

theorem open_disk {p : Fin (r+2) → ℂ} {σ : Perm (Fin (r+2))}
    {V : Phases r} (hd : 0 ≤ δ) (hlt : δ < ρ)
    (hp : p ∈ disk (ν ∘ σ) (slack x.z.v ∘ σ) (δ/(1+‖V‖^2))) :
    p ∈ EmptyComplex.actualDisk (x.z.v ∘ σ) (ν ∘ σ) ρ := by
  intro i
  exact (hp i).trans_lt (mul_lt_mul_of_pos_right
    ((div_le_self hd (le_add_of_nonneg_right (sq_nonneg _))).trans_lt hlt) (slack_pos x.z.neg _))

theorem shrink {δ' : ℝ} (hle : δ ≤ δ') {p : Fin (r+2) → ℂ} {σ : Perm (Fin (r+2))}
    {V : Phases r} (hp : p ∈ disk (ν ∘ σ) (slack x.z.v ∘ σ) (δ/(1+‖V‖^2))) :
    p ∈ disk (ν ∘ σ) (slack x.z.v ∘ σ) (δ'/(1+‖V‖^2)) :=
  fun i => (hp i).trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hle
    (by positivity)) (slack_pos x.z.neg _).le)

theorem padded_norm (x : Sample r) (q : Configuration r) (t : ℝ) (s ξ : ℂ)
    (p : Fin (r+2) → ℂ) (V : Phases r) :
    ‖carrier x q t s ξ p V*padding (V 0)‖ =
      ‖Complex.exp (mixedCenter q t s ξ p (x.phi false V))‖*Sample.padding false V := by
  simp only [carrier,norm_mul,norm_chord,mul_one,padding,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (exp_pos _),Sample.padding,Bool.false_eq_true,ite_false]

theorem primary_disk (hs : s < (q.a:ℝ)+1) (hξ : ξ ≤ 0)
    (hf : ∀ σ : G, σ.val 0 = 0)
    (hn : ∀ i, |ν i-x.z.v i| ≤ slack x.z.v i/4)
    (hd : 0 < δ) (hd' : δ ≤ 1/16)
    (he : ∀ V ∈ x.inversionDomain false, ‖V‖ ≤ R → ∀ σ : G,
      ∀ p ∈ disk (ν ∘ σ.val) (slack x.z.v ∘ σ.val) (δ/(1+‖V‖^2)),
      ‖Complex.exp (mixedCenter q t s ξ p (x.phi false V))‖ * Sample.padding false V ≤
        D/(1+‖V‖^2)^decayOrder r) :
    DiskAmplitude x ν G R δ D (primary x q t s ξ) := by
  refine ⟨fun v _ σ => primary_relabel x q t s ξ σ.val (hf σ) v _,?_⟩
  intro V hV σ p hp
  have hne : ∀ i, (p i).re < 0 := by
    have hρ : p ∈ EmptyComplex.actualDisk (x.z.v ∘ σ.val) (ν ∘ σ.val) (1/8) :=
      open_disk hd.le (hd'.trans_lt (by norm_num)) hp
    have hw : ∀ i, (x.z.v ∘ σ.val) i < 0 := fun i => x.z.neg (σ.val i)
    have ht := EmptyComplex.realPart_le_half hw (fun i => hn (σ.val i))
      (EmptyComplex.actualDisk_subset_closedDisk hw le_rfl hρ)
    exact fun i => (ht i).trans_lt (div_neg_of_neg_of_pos (hw i) (by norm_num))
  have ha {d : ℕ} (i : PositiveAlphabet r d) : ((ξ:ℂ)+spatialLog i p).re < 0 := by
    rw [Complex.add_re,Complex.ofReal_re,show (spatialLog i p).re = _ from EmptyComplex.colorLog_re p i]
    exact add_neg_of_nonpos_of_neg hξ (positiveSpatialLog_neg _ hne _)
  refine ⟨(analyticAt_primary x q t s ξ V (hne 0) hs ⟨ha,ha⟩).differentiableAt,?_⟩
  rw [primary,padded_norm]
  exact he V hV.1 (in_central hV.2) σ p hp

theorem move_change (q : Configuration r) (x : Sample r) (t : ℝ) (s ξ : ℂ)
    (σ : Perm (Fin (r+2))) (hσ : σ 0 = 0) (V : Phases r)
    (p : Fin (r+2) → ℂ) (k : ℕ) :
    change x q t s ξ p V k = change x q t s ξ (p ∘ σ.symm) (x.orbit false σ V) k := by
  have ha : σ.symm 0 = 0 := σ.symm_apply_eq.mpr hσ.symm
  rw [change,change,Sample.orbit_phi,show move (p ∘ σ.symm) (x.phi false V ∘ σ.symm) =
    move p (x.phi false V) ∘ σ.symm from rfl,inserted_perm q t s ξ _ ha,
    complexInsertion_perm _ _ _ ha]

end
end Foulkes.FixedScale.Transition.EmptyExpansion
