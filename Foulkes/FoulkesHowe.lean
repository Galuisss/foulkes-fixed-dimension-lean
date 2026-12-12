import Foulkes.DiagonalKernel
import Foulkes.Upstream.Surjectivity
import Foulkes.Upstream.PairingConstruction

namespace Foulkes

open OAI.Problem346
open scoped BigOperators
noncomputable section

variable (V : Type*) [AddCommGroup V] [Module ℂ V]

/-- The canonical Foulkes–Howe map in the direction from outer degree a to outer degree b. -/
def foulkesHowe (a b : ℕ) : SymPow a (SymPow b V) →ₗ[ℂ] SymPow b (SymPow a V) :=
  (exists_foulkesMap_from_spanning b a V).choose

theorem foulkesHowe_spec (a b : ℕ) : IsFoulkesMap b a V (foulkesHowe V a b) :=
  (exists_foulkesMap_from_spanning b a V).choose_spec

/-- Products of independent inner pure powers determine a map out of the plethysm. -/
private theorem pure_rows_ext (a b : ℕ) {W : Type*} [AddCommGroup W] [Module ℂ W]
    (f g : SymPow a (SymPow b V) →ₗ[ℂ] W)
    (h : ∀ v : Fin a → V,
      f (symMonomial a _ (fun i => symMonomial b V (fun _ => v i))) =
      g (symMonomial a _ (fun i => symMonomial b V (fun _ => v i)))) : f = g := by
  apply sub_eq_zero.mp
  apply linearMap_eq_zero_of_symMonomial
  have hz := multilinear_eq_zero_of_pure_powers a b V
    ((f-g).compMultilinearMap (symMonomialMultilinear a (SymPow b V))) (fun v => sub_eq_zero.mpr (h v))
  intro q
  exact DFunLike.congr_fun hz q

/-- A functional kills the canonical image exactly when it vanishes on powers of split forms. -/
theorem comp_foulkesHowe_eq_zero_iff (a b : ℕ) (f : Module.Dual ℂ (SymPow a (SymPow b V))) :
    f.comp (foulkesHowe V b a) = 0 ↔
      ∀ v : Fin b → V, f (symMonomial a _ (fun _ => symMonomial b V v)) = 0 := by
  have hμ := foulkesHowe_spec V b a
  constructor
  · intro h v
    rw [← hμ.map_diagonal a b V _ v]
    exact LinearMap.congr_fun h _
  · intro h
    apply pure_rows_ext V b a
    intro v
    change f (foulkesHowe V b a _) = 0
    rw [hμ.map_diagonal a b V _ v]
    exact h v

/-- A vector belongs to the canonical image exactly when every functional that
vanishes on powers of split forms also vanishes on that vector. -/
theorem mem_canonicalImage_iff (a b : ℕ) (S : SymPow a (SymPow b V)) :
    S ∈ LinearMap.range (foulkesHowe V b a) ↔
    ∀ φ : Module.Dual ℂ (SymPow a (SymPow b V)),
      (∀ v : Fin b → V, φ (symMonomial a _ (fun _ => symMonomial b V v)) = 0) → φ S = 0 := by
  constructor
  · rintro ⟨s,rfl⟩ φ hd
    exact LinearMap.congr_fun ((comp_foulkesHowe_eq_zero_iff V a b φ).mpr hd) s
  · intro h
    apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp
    intro φ hφ
    apply h φ
    intro v
    exact (Submodule.mem_dualAnnihilator φ).mp hφ _
      ⟨_, (foulkesHowe_spec V b a).map_diagonal a b V _ v⟩

/-- Surjectivity of canonical multiplication is equivalent to detection on split forms. -/
theorem productDetection_iff_surjective (a b : ℕ) :
    ProductDetection V a b ↔ Function.Surjective (foulkesHowe V b a) := by
  let μ := foulkesHowe V b a
  have hμ := foulkesHowe_spec V b a
  refine ⟨hμ.surjective_of_vanishing a b V μ, ?_⟩
  intro hs T hT hd
  let f := symPowLift T hT
  have hcomp : f.comp μ = 0 := (comp_foulkesHowe_eq_zero_iff V a b f).mpr
    (fun v => (symPowLift_symMonomial T hT _).trans (hd v))
  ext q
  obtain ⟨y, hy⟩ := hs (symMonomial a _ q)
  calc
    T q = f (symMonomial a _ q) := (symPowLift_symMonomial T hT q).symm
    _ = 0 := by rw [← hy]; exact LinearMap.congr_fun hcomp y

variable [FiniteDimensional ℂ V]

/-- Perfect pairing of iterated symmetric powers induced by evaluation on V. -/
def plethysmPairing (a b : ℕ) :
    SymPow a (SymPow b (Module.Dual ℂ V)) ≃ₗ[ℂ] Module.Dual ℂ (SymPow a (SymPow b V)) :=
  PlethysmDual.plethysmDualEquivOf a b
    (PairingConstruction.dualEquiv V b) (PairingConstruction.dualEquiv (SymPow b V) a)

private theorem pairing_rows (a b : ℕ) (x : Fin a → SymPow b (Module.Dual ℂ V))
    (y : Fin a → SymPow b V) :
    plethysmPairing V a b (symMonomial a _ x) (symMonomial a _ y) =
      permanentPairing a (fun p q => PairingConstruction.dualMap V b p q) x y := by
  change PairingConstruction.dualMap (SymPow b V) a
    (symPowMap a (PairingConstruction.dualEquiv V b).toLinearMap (symMonomial a _ x)) _ = _
  rw [symPowMap_symMonomial, PairingConstruction.dualMap_monomials]
  rfl

/-- Adjointness of the two canonical maps under the normalized permanent pairing.
On independent pure powers both evaluations are the product of all grid entries. -/
theorem foulkesHowe_adjoint (a b : ℕ) :
    (plethysmPairing V a b).toLinearMap.comp (foulkesHowe (Module.Dual ℂ V) b a) =
      (foulkesHowe V a b).dualMap.comp (plethysmPairing V b a).toLinearMap := by
  apply pure_rows_ext (Module.Dual ℂ V) b a
  intro w
  apply pure_rows_ext V a b
  intro v
  change plethysmPairing V a b (foulkesHowe (Module.Dual ℂ V) b a _) _ =
    plethysmPairing V b a _ (foulkesHowe V a b _)
  rw [(foulkesHowe_spec (Module.Dual ℂ V) b a).map_diagonal a b _ _ w,
    (foulkesHowe_spec V a b).map_diagonal b a _ _ v]
  simp only [pairing_rows, permanentPairing_const_left, permanentPairing_const_right,
    PairingConstruction.dualMap_monomials]
  exact Finset.prod_comm

/-- The usual injective direction on V is equivalent to canonical surjectivity on its dual. -/
theorem foulkesHowe_injective_iff_surjective_dual (a b : ℕ) :
    Function.Injective (foulkesHowe V a b) ↔
      Function.Surjective (foulkesHowe (Module.Dual ℂ V) b a) := by
  rw [← LinearMap.dualMap_surjective_iff]
  have h (p : SymPow b (SymPow a (Module.Dual ℂ V))) :
      plethysmPairing V a b (foulkesHowe (Module.Dual ℂ V) b a p) =
      (foulkesHowe V a b).dualMap (plethysmPairing V b a p) :=
    LinearMap.congr_fun (foulkesHowe_adjoint V a b) p
  constructor
  · intro hs y
    obtain ⟨φ,hφ⟩ := hs (plethysmPairing V a b y)
    obtain ⟨p,rfl⟩ := (plethysmPairing V b a).surjective φ
    exact ⟨p, (plethysmPairing V a b).injective ((h p).trans hφ)⟩
  · intro hs φ
    obtain ⟨y,rfl⟩ := (plethysmPairing V a b).surjective φ
    obtain ⟨p,rfl⟩ := hs y
    exact ⟨plethysmPairing V b a p, (h p).symm⟩

end
end Foulkes
