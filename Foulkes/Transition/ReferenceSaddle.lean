import Foulkes.FixedScale.Spatial.Saddle
import Foulkes.FixedScale.Spatial.Upper

namespace Foulkes.FixedScale.Transition

open Finset Filter Real Topology Spatial
open scoped BigOperators Classical
noncomputable section

theorem load_parts_two_le_one {k d : ℕ} {w : Fin k → ℝ}
    (hw : ∀ i, w i < 0) (u : ℝ) (hu : u ≤ 0) (i : Fin k) :
    load (parts k d 2) u w i ≤ load (parts k d 1) u w i := by
  unfold load
  apply sum_le_sum_of_subset_of_nonneg
  · intro α hα
    apply mem_filter.mpr
    exact ⟨mem_univ _,(by decide : 1 ≤ 2).trans (mem_filter.mp hα).2⟩
  · intro α hα _
    exact mul_nonneg (Nat.cast_nonneg _) (Color.density_nonneg (logAt_neg hu hw (mem_filter.mp hα).2))

/-- There is an interior finite saddle for the reference pressure
including singleton parts, under the ordinary spatial load bound. -/
theorem exists_nonemptyReferenceSaddle {r d : ℕ} (hd : 2*buffer r ≤ (d:ℝ))
    (w : Fin (r+2) → ℝ) (hw : ∀ i, 0 < w i) (hanti : StrictAnti w)
    (hcap : w 0 < endpointConstant r 0 * d^2) :
    ∃ v : Fin (r+2) → ℝ, StrictAnti v ∧ (∀ i, v i < 0) ∧ Fits v d ∧
      ∀ i, load (parts (r+2) d 1) 0 v i = w i := by
  have hd' : (0:ℝ) < d := by linarith only [hd,buffer_pos r]
  have hc : ceiling r d < 0 := neg_neg_of_pos (div_pos (buffer_pos _) hd')
  have hs : NonemptyParts (parts (r+2) d 1) := fun _ hα => (mem_filter.mp hα).2
  obtain ⟨v,hv,hm⟩ := objective_min hs hw le_rfl hc
  have hv' (i : Fin (r+2)) : v i < 0 := (hv i).trans_lt hc
  have hsort := sorted_of_min hanti hv hm
  have hKKT := load_optimal hs le_rfl hc hv hm
  have h0 : v 0 < ceiling r d := lt_of_le_of_ne (hv 0) (fun he =>
    hcap.not_ge ((endpoint_load hd (u:=0) (M:=0) le_rfl (by simp) hv he).trans
      ((load_parts_two_le_one hv' 0 le_rfl 0).trans (hKKT 0).1)))
  have hlt (i : Fin (r+2)) : v i < ceiling r d :=
    (hsort (Fin.zero_le _)).trans_lt h0
  have he (i : Fin (r+2)) : load (parts (r+2) d 1) 0 v i = w i := (hKKT i).2 (hlt i)
  exact ⟨v,strict_of_load hanti hsort he,hv',cap_fits hd hv,he⟩

end
end Foulkes.FixedScale.Transition
