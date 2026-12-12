import Foulkes.Transition.EmptyExpansion.MainDisk

namespace Foulkes.FixedScale.Transition.EmptyExpansion
open Filter Topology Finset Real CountCurve
noncomputable section
variable {r k : ℕ}
open Spatial EmptySign EmptyCenter EmptyMoments EmptyTaylor EmptyCurve EmptyLocal Walls Equiv
open LargeBox (Phases)
open LargeBox.Saddle (chord norm_chord)
variable {x : Sample r} {q : Configuration r} {ν : Fin (r+2) → ℝ}
    {t s ξ R δ ρ D T ε τ : ℝ} {G : Subgroup (Perm (Fin (r+2)))}

def axisSafe (x : Sample r) (q : Configuration r) (ν : Fin (r+2) → ℝ) (s R : ℝ) :=
  ∀ ρ ≤ (1/16:ℝ), ∀ p ∈ EmptyComplex.orbitDisk x.z.v ν ρ, ∀ y : ℂ, ‖y-(s:ℂ)‖ ≤ q.aScale →
    ∀ V : Phases r, ‖V‖ ≤ R →
      AxisAdmissible q (p 0) y ∧ AxisAdmissible q (move p (x.phi false V) 0) y

def movingBound (x : Sample r) (q : Configuration r) (ν : Fin (r+2) → ℝ) (t s : ℝ)
    (G : Subgroup (Perm (Fin (r+2)))) (R δ T D : ℝ) :=
  ∀ V ∈ x.inversionDomain false, ‖V‖ ≤ R → ∀ σ : G, ∀ S Ξ : ℂ,
    ‖S-(s:ℂ)‖ ≤ q.aScale → ‖Ξ‖ ≤ T →
    ∀ p ∈ disk (ν ∘ σ.val) (slack x.z.v ∘ σ.val) (δ/(1+‖V‖^2)),
      ‖Complex.exp (mixedCenter q t S Ξ p (x.phi false V))‖*Sample.padding false V ≤
        D/(1+‖V‖^2)^decayOrder r

def AtCenter (x : Sample r) (q : Configuration r) (ν : Fin (r+2) → ℝ) (t s : ℝ) (k : ℕ)
    (F : ChamberAmplitude r) : Prop :=
  Measurable (fun V => F V (base ν)) ∧
    ∀ V, F V (base ν) = correctionTerm x q t s (tilt q ν s t) (base ν) V k
      (actualInsertion q ν s t)*padding (V 0)

theorem orbit_change (C : EmptyComplex.Center q.a q.b t x.z.v ν ρ s (1*q.aScale) T)
    (V : Phases r) (σ : Perm (Fin (r+2))) (hσ : σ 0 = 0) {p : Fin (r+2) → ℂ}
    (hp : p ∈ EmptyComplex.actualDisk (x.z.v ∘ σ) (ν ∘ σ) ρ) :
    change x q t (C.Sglob p) (C.Xiglob p) p V k =
      change x q t (C.s (p ∘ σ.symm)) (C.xi (p ∘ σ.symm)) (p ∘ σ.symm)
        (x.orbit false σ V) k := by
  have hh := C.glob_apply σ hσ hp
  rw [hh.1,hh.2,move_change q x t _ _ σ hσ]

theorem moving_disk {κ c e : ℝ} (h : PathPoint q x κ e t ν s) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hk : 0 < κ) (hc : 0 < c) (hA : 0 < q.aScale)
    (hf : ∀ σ : G, σ.val 0 = 0)
    (hn : ∀ i, |ν i-x.z.v i| ≤ slack x.z.v i/4)
    (hρ : c/(log q.a)^2 ≤ 1/16) (hτ : (q.a:ℝ)^(-τ) ≤ c/(log q.a)^2)
    (hg : EmptyComplex.tiltBound ν (κ*(q.a:ℝ)) ≤ slack x.z.v (Fin.succ 0)/4)
    (hb : EmptyComplex.tiltBound ν (κ*(q.a:ℝ)) ≤ T)
    (ha : axisSafe x q ν s ((q.a:ℝ)^τ))
    (he : movingBound x q ν t s G ((q.a:ℝ)^τ) ((q.a:ℝ)^(-τ)) T D)
    (hD : 0 < D) (hs : DiskSaving x q ν s t κ c ε τ k) :
    ∃ F : ChamberAmplitude r, AtCenter x q ν t s k F ∧
      DiskAmplitude x ν G ((q.a:ℝ)^τ) (((q.a:ℝ)^(-τ))/2) (D*(q.a:ℝ)^(-ε)) F := by
  obtain ⟨C,hs⟩ := hs
  let ω := actualInsertion q ν s t
  let ρ := c/(log q.a)^2
  have hρp : 0 < ρ := div_pos hc (sq_pos_of_pos q.log_a_pos)
  have hr : base ν ∈ EmptyComplex.orbitDisk x.z.v ν ρ :=
    EmptyComplex.actualDisk_subset_orbitDisk _ _ _ (EmptyComplex.real_mem_actualDisk x.z.neg hρp)
  have hu : s < (q.a:ℝ)+1 := by nlinarith only [h.count.2,mul_pos hk q.a_pos]
  refine ⟨secondary x q t C.Sglob C.Xiglob k ω,
    ⟨measurable_secondary_glob x C x.z.neg hρp (by positivity) h.mean k ω h.neg hu ht,
     secondary_glob_apply_base x C x.z.neg hρp (by positivity) h.mean k ω⟩,
    fun V _ σ => secondary_glob_relabel x C k ω σ.val (hf σ) V hr,?_⟩
  intro V hv σ p hp
  have hδ := rpow_pos_of_pos q.a_pos (-τ)
  have h1 := open_disk (half_pos hδ).le (half_lt_self hδ) hp
  have h2 := open_disk (half_pos hδ).le ((half_lt_self hδ).trans_le hτ) hp
  have ho : p ∈ EmptyComplex.orbitDisk x.z.v ν ρ := ⟨σ.val,hf σ,h2⟩
  obtain ⟨hm,hx,_⟩ := C.glob_spec ho
  rw [Metric.mem_ball,dist_eq_norm] at hm
  replace hm := hm.trans_eq (one_mul _)
  have hV := in_central hv.2
  have hax := ha ρ hρ p ho _ hm.le V hV
  have hcol := colorAdmissible_orbit (q:=q) x.z.neg x.z.strict.antitone hn
    (hρ.trans (by norm_num)) ho (hx.trans hg)
  refine ⟨(analyticAt_secondary_glob x C k ω V ho hax.1 hax.2 hcol).differentiableAt,?_⟩
  have he' := he V hv.1 hV σ _ _ hm.le (hx.trans hb) p (shrink (half_le_self hδ.le) hp)
  have hs' := hs (p ∘ σ.val.symm) (EmptyComplex.unperm_mem_actualDisk σ.val h1) _
    (hv.2 σ)
  rw [secondary,correctionTerm,mul_right_comm,norm_mul,padded_norm,orbit_change C V σ.val (hf σ) h2]
  exact (mul_le_mul he' hs' (norm_nonneg _) (by positivity)).trans_eq (div_mul_eq_mul_div _ _ _)
end
end Foulkes.FixedScale.Transition.EmptyExpansion
