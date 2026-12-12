import Foulkes.MarkedBinary.AffineCech

namespace Foulkes.MarkedBinary.AffineCech

open Finset
open scoped BigOperators Classical

variable {V M : Type*} [AddCommGroup M]

theorem differential_sub {n : ℕ} (f g : (Fin n → V) → M) :
    differential (f-g) = differential f-differential g := by
  funext t
  simp only [differential,Pi.sub_apply,smul_sub,Finset.sum_sub_distrib]

theorem differential_comp {n : ℕ} {N : Type*} [AddCommGroup N]
    (L : M →+ N) (f : (Fin n → V) → M) :
    differential (L ∘ f) = L ∘ differential f := by
  funext t
  exact (differential_map L f t).symm

variable [Fintype V]

omit [Fintype V] in
theorem local_sub {n : ℕ} {f g : (Fin n → V) → Laurent V M}
    (hf : IsLocal f) (hg : IsLocal g) : IsLocal (f-g) := by
  intro t e h
  simp [hf t e h,hg t e h]

theorem degree_sub {n : ℕ} {d : ℤ} {f g : (Fin n → V) → Laurent V M}
    (hf : HasDegree f d) (hg : HasDegree g d) : HasDegree (f-g) d := by
  intro t e h
  simp [hf t e h,hg t e h]

omit [Fintype V] in
theorem differential_local {n : ℕ} {f : (Fin n → V) → Laurent V M}
    (hf : IsLocal f) : IsLocal (differential f) := by
  intro t e he
  simp only [differential,Finsupp.finsetSum_apply,Finsupp.smul_apply]
  apply Finset.sum_eq_zero
  intro i _
  have ht : ¬ Admissible (t ∘ i.succAbove) e := by
    intro h
    apply he
    intro k hk
    obtain ⟨j,hj⟩ := h k hk
    exact ⟨i.succAbove j,hj⟩
  rw [hf _ _ ht,smul_zero]

theorem differential_degree {n : ℕ} {d : ℤ} {f : (Fin n → V) → Laurent V M}
    (hf : HasDegree f d) : HasDegree (differential f) d := by
  intro t e he
  simp only [differential,Finsupp.finsetSum_apply,Finsupp.smul_apply,hf _ _ he,
    smul_zero,sum_const_zero]

/-- The homogeneous Laurent rows of a locally exact resolution. Each map
takes coefficients to the prescribed degree of the preceding object. -/
structure LaurentResolution (V : Type*) [Fintype V] (M : ℕ → Type*)
    [∀ j, AddCommGroup (M j)] where
  degree : ℕ → ℤ
  map : ∀ j, Laurent V (M (j+1)) →+ Laurent V (M j)
  local_map : ∀ j n (f : (Fin n → V) → Laurent V (M (j+1))), IsLocal f → IsLocal (map j ∘ f)
  degree_map : ∀ j n (f : (Fin n → V) → Laurent V (M (j+1))),
    HasDegree f (degree (j+1)) → HasDegree (map j ∘ f) (degree j)
  map_map_zero : ∀ j x, map j (map (j+1) x) = 0

variable {A : ℕ → Type*} [∀ j, AddCommGroup (A j)]

namespace LaurentResolution

/-- At this step, all local cocycle equations admit lifts of the same
localized degree. -/
def CanLift (R : LaurentResolution V A) (j : ℕ) : Prop :=
  ∀ n (f : (Fin n → V) → Laurent V (A (j+1))), 0 < n → IsLocal f → HasDegree f (R.degree (j+1)) →
    R.map j ∘ f = 0 → ∃ g : (Fin n → V) → Laurent V (A (j+2)),
      IsLocal g ∧ HasDegree g (R.degree (j+2)) ∧ R.map (j+1) ∘ g = f

/-- The last differential has zero kernel on the local degree pieces. -/
def EndsAt (R : LaurentResolution V A) (j : ℕ) : Prop :=
  ∀ n (f : (Fin n → V) → Laurent V (A (j+1))), 0 < n → IsLocal f → HasDegree f (R.degree (j+1)) →
    R.map j ∘ f = 0 → f = 0

/-- A representative whose image is a Čech cocycle can be made closed
without changing its image. The resolution may have any length below
the first top-degree cohomology of the coordinate cover. -/
theorem straighten_closed_image (R : LaurentResolution V A) (p : ℕ) :
    ∀ {j n : ℕ}, n+p < Fintype.card V →
    (∀ i, j ≤ i → i < j+p → R.CanLift i) → R.EndsAt (j+p) →
    ∀ f : (Fin n → V) → Laurent V (A (j+1)), IsLocal f → HasDegree f (R.degree (j+1)) →
    differential (R.map j ∘ f) = 0 →
    ∃ g : (Fin n → V) → Laurent V (A (j+1)),
      IsLocal g ∧ HasDegree g (R.degree (j+1)) ∧ differential g=0 ∧ R.map j ∘ g=R.map j ∘ f := by
  induction p with
  | zero =>
    intro j n _ _ hend f hloc hdeg hclosed
    rw [Nat.add_zero] at hend
    have hmap : R.map j ∘ differential f = 0 := by rwa [← differential_comp]
    exact ⟨f,hloc,hdeg,hend _ _ (by omega) (differential_local hloc) (differential_degree hdeg) hmap,rfl⟩
  | succ p ih =>
    intro j n hn hlift hend f hloc hdeg hclosed
    have hmap : R.map j ∘ differential f = 0 := by rwa [← differential_comp]
    obtain ⟨u,hu,hu_deg,hu_eq⟩ := hlift j le_rfl (by omega) _ _ (by omega)
      (differential_local hloc) (differential_degree hdeg) hmap
    have hclosed' : differential (R.map (j+1) ∘ u) = 0 := by
      rw [hu_eq,differential_squared]
    have hend' : R.EndsAt (j+1+p) := by
      rw [show j+1+p = j+(p+1) by omega]
      exact hend
    obtain ⟨u',hu',hu'_deg,hu'_closed,hu'_eq⟩ := ih (j:=j+1) (n:=n+1) (by omega)
      (fun i hi hi' => hlift i (by omega) (by omega)) hend'
      u hu hu_deg hclosed'
    obtain ⟨v,hv,hv_eq,hv_deg⟩ := exists_primitive (by omega : n+1 < Fintype.card V) u' hu' hu'_closed
    let g := f - R.map (j+1) ∘ v
    refine ⟨g,local_sub hloc (R.local_map _ _ _ hv),
      degree_sub hdeg (R.degree_map _ _ _ (hv_deg _ hu'_deg)), ?_, ?_⟩
    · change differential (f - R.map (j+1) ∘ v) = 0
      rw [differential_sub,differential_comp,hv_eq,hu'_eq,hu_eq,sub_self]
    · funext t
      change R.map j (f t - R.map (j+1) (v t)) = R.map j (f t)
      rw [map_sub,R.map_map_zero,sub_zero]

/-- A local resolution by negatively twisted objects has no closed image in
Čech degree zero below the top cohomological degree. -/
theorem closed_image_zero_of_negative (R : LaurentResolution V A) (p : ℕ)
    (hp : 1+p < Fintype.card V) (hneg : R.degree 1 < 0)
    (hlift : ∀ i < p, R.CanLift i) (hend : R.EndsAt p)
    (f : (Fin 1 → V) → Laurent V (A 1)) (hf : IsLocal f) (hdeg : HasDegree f (R.degree 1))
    (hclosed : differential (R.map 0 ∘ f) = 0) :
    R.map 0 ∘ f = 0 := by
  obtain ⟨g,hg,hg_deg,hg_closed,hg_eq⟩ := R.straighten_closed_image p (j:=0)
    hp (fun i _ hi => hlift i (by simpa using hi)) (by simpa using hend) f hf hdeg hclosed
  rw [← hg_eq,closed_negative_degree_zero (by omega) hneg g hg hg_deg hg_closed]
  funext t
  exact (R.map 0).map_zero

end LaurentResolution

end Foulkes.MarkedBinary.AffineCech
