import Foulkes.Transition.Assembly.Cover
import Foulkes.Transition.ActiveGapReal.BoundedGain

namespace Foulkes.FixedScale.Transition.Assembly
open Finset Filter Topology Real Spatial ActiveReal ActiveGapReal
noncomputable section
variable {r : ℕ} {q : CaseSequence r} {n : ℕ → ℕ} {s : ℕ → Sample r} {M : ℝ}

theorem active_bounded (h : RangeData q) (ha : Active q) {B : ℝ}
    (hB : 0 < B) (hb : ∀ᶠ t in atTop, colorScale (q t) ≤ B) : Strict q := by
  obtain ⟨M,s,p,y⟩ := bounded_path h ha hb
  exact strict_full h y (bounded_active_gain q s h.large h.normal h.small h.horizon h.colors
    hB hb (zero_le_one.trans y.pos) p.span p.pole (y.hits.and y.tilt))

theorem active_strict (h : RangeData q) (ha : Active q) : Strict q := by
  unfold Strict
  apply eventually_of_subseq
  intro φ hφ
  have ht := hφ.tendsto_atTop
  rcases bounded_or_subseq_tendsto_atTop (fun t => colorScale (q (φ t))) with
    ⟨B,hB,hb⟩ | ⟨ψ,hψ,hu⟩
  · exact ⟨id,strictMono_id,active_bounded (h.comp ht) (ha.comp ht) hB hb⟩
  have hv := (hφ.comp hψ).tendsto_atTop
  exact ⟨ψ,hψ,active_unbounded (h.comp hv) (ha.comp hv) hu⟩

def EmptyComparison (r : ℕ) : Prop :=
  ∀ q : CaseSequence r, RangeData q → Empty q → Strict q

theorem transition_of_empty (he : EmptyComparison r) (h : RangeData q) : Strict q := by
  unfold Strict
  apply eventually_of_subseq
  intro φ hφ
  obtain ⟨ψ,hψ,hs⟩ := (h.comp hφ.tendsto_atTop).split
  have ht := h.comp (hφ.comp hψ).tendsto_atTop
  exact ⟨ψ,hψ,hs.elim (active_strict ht) (he _ ht)⟩

end
end Foulkes.FixedScale.Transition.Assembly
