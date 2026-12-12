import Foulkes.Highest.Join
import Foulkes.Highest.BlockProduct

namespace OAI.Problem346.FiniteCharacter.Highest
open Representation
open scoped Classical
noncomputable section
variable {n k d r : ℕ} {l m p : Fin r → ℕ}

theorem blockAverage_mem (v : Words (Fin n × Fin d) l)
    (hv : v ∈ (space (Fin n × Fin d) l).toSubmodule) :
    blockAverage n d l v ∈ (space (Fin n × Fin d) l).toSubmodule := by
  rw [blockAverage_apply]
  exact Submodule.sum_mem _ (fun g _ => (space _ l).apply_mem_toSubmodule g.val hv)

def raw (n d : ℕ) (l : Fin r → ℕ) :
    ↥(vectors n d l) →ₗ[ℂ] Words (Fin n × Fin d) l :=
  (space (Fin n × Fin d) l).toSubmodule.subtype.comp (vectors n d l).subtype

theorem code_ne_zero (v : ↥(vectors n d l)) (hv : v ≠ 0) :
    blockCode n d l (raw n d l v) ≠ 0 := by
  apply blockCode_ne_zero
  · intro g
    exact congrArg Subtype.val (v.property g)
  · exact fun h => hv (Subtype.ext (Subtype.ext h))

def multiply (h : l+m=p) (w : ↥(vectors k d m)) (n : ℕ) :
    ↥(vectors n d l) →ₗ[ℂ] ↥(vectors (n+k) d p) :=
  let e := gridSumEquiv n k d
  let L := (blockAverage (n+k) d p).comp
    (((join e h).flip (raw k d m w)).comp (raw n d l))
  let H := L.codRestrict (space (Fin (n+k) × Fin d) p).toSubmodule
    (fun v => blockAverage_mem _ (join_mem e h _ _ v.val.property w.val.property))
  H.codRestrict (vectors (n+k) d p) (fun _ g => Subtype.ext (blockAverage_fixed _ g))

theorem multiply_injective (h : l+m=p) (w : ↥(vectors k d m)) (hw : w ≠ 0) (n : ℕ) :
    Function.Injective (multiply h w n) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  by_contra hne
  have hz := congrArg (raw (n+k) d p) hv
  rw [map_zero] at hz
  refine blockAverage_ne_zero (join (gridSumEquiv n k d) h (raw n d l v) (raw k d m w)) ?_ hz
  rw [blockCode_join]
  exact mul_ne_zero (code_ne_zero v hne) (code_ne_zero w hw)

/-- Adding a partition occurring in a fixed-inner-degree plethysm
weakly increases the multiplicity. -/
theorem schur_add (hl : Antitone l) (hm : Antitone m) (sl : ∑ i, l i = n*d)
    (sm : ∑ i, m i = k*d) (pos : 0 < schurMultiplicity k d m) :
    schurMultiplicity n d l ≤ schurMultiplicity (n+k) d (l+m) := by
  have hs : ∑ i, (l+m) i = (n+k)*d := by simp [Finset.sum_add_distrib,sl,sm,add_mul]
  rw [schur_finrank k d m hm sm] at pos
  rw [schur_finrank n d l hl sl,schur_finrank (n+k) d (l+m) (hl.add hm) hs]
  have hp : 0 < Module.finrank ℂ (vectors k d m) := by exact_mod_cast pos
  obtain ⟨w,hw⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hp
  exact Int.ofNat_le.mpr (LinearMap.finrank_le_finrank_of_injective
    (f:=multiply (show l+m=l+m from rfl) w n) (multiply_injective _ w hw n))

end
end OAI.Problem346.FiniteCharacter.Highest
