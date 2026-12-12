import Foulkes.Transition.EmptyComplex.Center
import Mathlib.GroupTheory.Perm.Fin

namespace Foulkes.FixedScale.Transition.EmptyComplex

open Set Metric Filter Topology
noncomputable section

variable {r : ℕ}

/-- Every spatial permutation fixing the long axis extends a color permutation. -/
theorem exists_extend_eq (σ : Equiv.Perm (Fin (r+2))) (hσ : σ 0 = 0) :
    ∃ τ : Equiv.Perm (Fin (r+1)), Spatial.extend τ = σ := by
  let xy := Equiv.Perm.decomposeFin σ
  have hxy : Equiv.Perm.decomposeFin.symm (xy.1,xy.2) = σ :=
    Equiv.Perm.decomposeFin.symm_apply_apply σ
  have h₀ := congrArg (fun e : Equiv.Perm (Fin (r+2)) => e 0) hxy
  change Equiv.Perm.decomposeFin.symm (xy.1,xy.2) 0 = σ 0 at h₀
  rw [Equiv.Perm.decomposeFin_symm_apply_zero,hσ] at h₀
  rw [h₀] at hxy
  refine ⟨xy.2,?_⟩
  rw [← hxy]
  ext i
  cases i using Fin.cases with
  | zero => simp [Spatial.extend]
  | succ i => simp [Spatial.extend,Equiv.Perm.decomposeFin_symm_apply_succ]

theorem tilt_perm (a b : ℕ) (t : ℝ) (σ : Equiv.Perm (Fin (r+2))) (hσ : σ 0 = 0)
    (p : Fin (r+2) → ℂ) (s : ℂ) : tilt a b t ((p ∘ σ) 0) s = tilt a b t (p 0) s := by
  rw [Function.comp_apply,hσ]

theorem mean_perm (a b : ℕ) (t : ℝ) (σ : Equiv.Perm (Fin (r+2))) (hσ : σ 0 = 0)
    (p : Fin (r+2) → ℂ) (ξ : ℂ) : mean a b t (p ∘ σ) ξ = mean a b t p ξ := by
  obtain ⟨τ,rfl⟩ := exists_extend_eq σ hσ
  exact mean_relabel a b t τ p ξ

theorem update_perm (a b : ℕ) (t : ℝ) (σ : Equiv.Perm (Fin (r+2))) (hσ : σ 0 = 0)
    (p : Fin (r+2) → ℂ) (s : ℂ) : update a b t (p ∘ σ,s) = update a b t (p,s) := by
  obtain ⟨τ,rfl⟩ := exists_extend_eq σ hσ
  exact update_relabel a b t τ p s

theorem mem_actualDisk_perm_iff {w ν : Fin (r+2) → ℝ} {ρ : ℝ}
    (σ : Equiv.Perm (Fin (r+2))) (p : Fin (r+2) → ℂ) :
    p ∘ σ ∈ actualDisk (w ∘ σ) (ν ∘ σ) ρ ↔ p ∈ actualDisk w ν ρ := by
  constructor
  · intro h i
    have hi := h (σ.symm i)
    simpa only [Function.comp_apply,slack,Equiv.apply_symm_apply] using hi
  · intro h i
    exact h (σ i)

theorem unperm_mem_actualDisk {w ν : Fin (r+2) → ℝ} {ρ : ℝ}
    (σ : Equiv.Perm (Fin (r+2))) {p : Fin (r+2) → ℂ}
    (hp : p ∈ actualDisk (w ∘ σ) (ν ∘ σ) ρ) : p ∘ σ.symm ∈ actualDisk w ν ρ := by
  have h := (mem_actualDisk_perm_iff (w:=w) (ν:=ν) (ρ:=ρ) σ (p ∘ σ.symm)).mp
  apply h
  rwa [show (p ∘ σ.symm) ∘ σ = p by funext i; simp]

/-- Union of all actual polydiscs reached by permuting colors. -/
def orbitDisk (w ν : Fin (r+2) → ℝ) (ρ : ℝ) : Set (Fin (r+2) → ℂ) :=
  {p | ∃ σ : Equiv.Perm (Fin (r+2)), σ 0 = 0 ∧ p ∈ actualDisk (w ∘ σ) (ν ∘ σ) ρ}

theorem isOpen_orbitDisk (w ν : Fin (r+2) → ℝ) (ρ : ℝ) : IsOpen (orbitDisk w ν ρ) := by
  have he : orbitDisk w ν ρ = ⋃ σ : {σ : Equiv.Perm (Fin (r+2)) // σ 0 = 0},
      actualDisk (w ∘ σ.val) (ν ∘ σ.val) ρ := by
    ext p
    simp [orbitDisk]
  rw [he]
  exact isOpen_iUnion fun σ => isOpen_actualDisk _ _ _

theorem orbitDisk_perm {w ν : Fin (r+2) → ℝ} {ρ : ℝ}
    (σ : Equiv.Perm (Fin (r+2))) (hσ : σ 0 = 0) {p : Fin (r+2) → ℂ}
    (hp : p ∈ orbitDisk w ν ρ) : p ∘ σ ∈ orbitDisk w ν ρ := by
  obtain ⟨τ,hτ,hp⟩ := hp
  refine ⟨σ.trans τ,by simp [hσ,hτ],?_⟩
  exact (mem_actualDisk_perm_iff (w:=w ∘ τ) (ν:=ν ∘ τ) σ p).mpr hp

theorem actualDisk_subset_orbitDisk (w ν : Fin (r+2) → ℝ) (ρ : ℝ) :
    actualDisk w ν ρ ⊆ orbitDisk w ν ρ := fun _ hp => ⟨Equiv.refl _,rfl,hp⟩

namespace Center

variable {a b : ℕ} {t : ℝ} {w ν : Fin (r+2) → ℝ} {ρ s₀ D T : ℝ}
variable (C : Center a b t w ν ρ s₀ D T)

/-- Transport one center to a relabeled polydisc. -/
def relabel (σ : Equiv.Perm (Fin (r+2))) (hσ : σ 0 = 0) :
    Center a b t (w ∘ σ) (ν ∘ σ) ρ s₀ D T := by
  have hσ' : σ.symm 0 = 0 := σ.injective (by simpa only [Equiv.apply_symm_apply] using hσ.symm)
  have hA (p : Fin (r+2) → ℂ) : AnalyticAt ℂ (fun q : Fin (r+2) → ℂ => q ∘ σ.symm) p := by
    apply analyticAt_pi_iff.mpr
    intro i
    exact (analyticAt_pi_iff.mp analyticAt_id) (σ.symm i)
  refine ⟨fun p => C.s (p ∘ σ.symm),fun p => C.xi (p ∘ σ.symm),?_,?_,?_,?_,?_,?_,?_⟩
  · intro p hp
    exact (C.analytic_s _ (unperm_mem_actualDisk σ hp)).comp
      (f:=fun q : Fin (r+2) → ℂ => q ∘ σ.symm) (hA p)
  · intro p hp
    exact (C.analytic_xi _ (unperm_mem_actualDisk σ hp)).comp
      (f:=fun q : Fin (r+2) → ℂ => q ∘ σ.symm) (hA p)
  · exact fun p hp => C.s_mem _ (unperm_mem_actualDisk σ hp)
  · exact fun p hp => C.xi_bound _ (unperm_mem_actualDisk σ hp)
  · intro p hp
    simpa only [mean_perm a b t σ.symm hσ'] using C.count_eq _ (unperm_mem_actualDisk σ hp)
  · intro p hp
    simpa only [tilt_perm a b t σ.symm hσ'] using C.tilt_eq _ (unperm_mem_actualDisk σ hp)
  · intro p hp y hy he
    apply C.unique _ (unperm_mem_actualDisk σ hp) _ hy
    rwa [update_perm a b t σ.symm hσ']

/-- Two branches using the same closed count ball agree on their overlap. -/
theorem eq_on_overlap {w' ν' : Fin (r+2) → ℝ} {ρ' T' : ℝ}
    (C' : Center a b t w' ν' ρ' s₀ D T') {p : Fin (r+2) → ℂ}
    (hp : p ∈ actualDisk w ν ρ) (hp' : p ∈ actualDisk w' ν' ρ') :
    C.s p = C'.s p ∧ C.xi p = C'.xi p := by
  have hfix : update a b t (p,C.s p) = C.s p := by
    rw [update,← C.tilt_eq p hp,← C.count_eq p hp]
  have he := C'.unique _ hp' _ (ball_subset_closedBall (C.s_mem p hp)) hfix
  exact ⟨he,by rw [C.tilt_eq p hp,C'.tilt_eq p hp',he]⟩

open Classical in
private def orbitValues (p : Fin (r+2) → ℂ) : ℂ × ℂ :=
  if hp : p ∈ orbitDisk w ν ρ then
    let σ := hp.choose
    (C.s (p ∘ σ.symm),C.xi (p ∘ σ.symm))
  else (s₀,0)

/-- Count center on the union of the permuted actual discs. -/
def Sglob (p : Fin (r+2) → ℂ) : ℂ := (C.orbitValues p).1

/-- Count tilt on the union of the permuted actual discs. -/
def Xiglob (p : Fin (r+2) → ℂ) : ℂ := (C.orbitValues p).2

theorem glob_apply (σ : Equiv.Perm (Fin (r+2))) (hσ : σ 0 = 0) {p : Fin (r+2) → ℂ}
    (hp : p ∈ actualDisk (w ∘ σ) (ν ∘ σ) ρ) :
    C.Sglob p = C.s (p ∘ σ.symm) ∧ C.Xiglob p = C.xi (p ∘ σ.symm) := by
  have hOrb : p ∈ orbitDisk w ν ρ := ⟨σ,hσ,hp⟩
  simp only [Sglob,Xiglob,orbitValues,dite_eq_left hOrb]
  exact (C.relabel hOrb.choose hOrb.choose_spec.1).eq_on_overlap (C.relabel σ hσ)
    hOrb.choose_spec.2 hp

theorem analytic_Sglob : AnalyticOnNhd ℂ C.Sglob (orbitDisk w ν ρ) := by
  intro p hp
  obtain ⟨σ,hσ,hp⟩ := hp
  apply ((C.relabel σ hσ).analytic_s p hp).congr
  filter_upwards [(isOpen_actualDisk _ _ _).mem_nhds hp] with q hq
  exact (C.glob_apply σ hσ hq).1.symm

theorem analytic_Xiglob : AnalyticOnNhd ℂ C.Xiglob (orbitDisk w ν ρ) := by
  intro p hp
  obtain ⟨σ,hσ,hp⟩ := hp
  apply ((C.relabel σ hσ).analytic_xi p hp).congr
  filter_upwards [(isOpen_actualDisk _ _ _).mem_nhds hp] with q hq
  exact (C.glob_apply σ hσ hq).2.symm

theorem glob_spec {p : Fin (r+2) → ℂ} (hp : p ∈ orbitDisk w ν ρ) :
    C.Sglob p ∈ ball (s₀:ℂ) D ∧ ‖C.Xiglob p‖ ≤ T ∧
    C.Sglob p = mean a b t p (C.Xiglob p) ∧ C.Xiglob p = tilt a b t (p 0) (C.Sglob p) ∧
    ∀ y ∈ closedBall (s₀:ℂ) D, update a b t (p,y) = y → y = C.Sglob p := by
  obtain ⟨σ,hσ,hp⟩ := hp
  let C' := C.relabel σ hσ
  have he := C.glob_apply σ hσ hp
  change C.Sglob p = C'.s p ∧ C.Xiglob p = C'.xi p at he
  rw [he.1,he.2]
  exact ⟨C'.s_mem p hp,C'.xi_bound p hp,C'.count_eq p hp,C'.tilt_eq p hp,C'.unique p hp⟩

theorem glob_update_eq {p : Fin (r+2) → ℂ} (hp : p ∈ orbitDisk w ν ρ) :
    update a b t (p,C.Sglob p) = C.Sglob p := by
  have h := C.glob_spec hp
  rw [update,← h.2.2.2.1,← h.2.2.1]

theorem glob_relabel (σ : Equiv.Perm (Fin (r+2))) (hσ : σ 0 = 0) {p : Fin (r+2) → ℂ}
    (hp : p ∈ orbitDisk w ν ρ) : C.Sglob (p ∘ σ) = C.Sglob p ∧ C.Xiglob (p ∘ σ) = C.Xiglob p := by
  have h := C.glob_spec hp
  have h' := C.glob_spec (orbitDisk_perm σ hσ hp)
  have hfix : update a b t (p,C.Sglob (p ∘ σ)) = C.Sglob (p ∘ σ) := by
    rw [← update_perm a b t σ hσ]
    exact C.glob_update_eq (orbitDisk_perm σ hσ hp)
  have he := h.2.2.2.2 _ (ball_subset_closedBall h'.1) hfix
  exact ⟨he,by rw [h'.2.2.2.1,h.2.2.2.1,he,tilt_perm a b t σ hσ]⟩

theorem glob_atReal (σ : Equiv.Perm (Fin (r+2))) (hσ : σ 0 = 0)
    (hw : ∀ i, w i < 0) (hρ : 0 < ρ) (hD : 0 ≤ D)
    (hs : interpolatedCountMean a b (fun i => Real.exp (ν i)) t
      (interpolatedCountTilt a b (ν 0) t s₀) = s₀) :
    let p := fun i => (ν (σ i):ℂ)
    C.Sglob p = s₀ ∧ C.Xiglob p = (interpolatedCountTilt a b (ν 0) t s₀:ℂ) := by
  dsimp only
  have hp := real_mem_actualDisk (ν:=ν ∘ σ) (w:=w ∘ σ) (fun i => hw (σ i)) hρ
  have h := C.glob_apply σ hσ hp
  have he : (fun i => ((ν ∘ σ) i:ℂ)) ∘ σ.symm = fun i => (ν i:ℂ) := by
    funext i
    simp
  rw [he] at h
  exact ⟨h.1.trans (C.atReal hw hρ hD hs).1,h.2.trans (C.atReal hw hρ hD hs).2⟩

end Center
end
end Foulkes.FixedScale.Transition.EmptyComplex
