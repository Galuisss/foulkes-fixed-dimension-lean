import Foulkes.FixedScale.Spatial.FrozenProduct
import Foulkes.FixedScale.Poisson.Tensor

namespace Foulkes.FixedScale.Spatial
open Finset Real Filter Topology Saddle Transition
open LargeBox (Phases jump)
open LargeBox.Saddle (chord chord_zero norm_chord chord_bound)
open scoped Classical
noncomputable section
variable {r : ℕ} {s : ℕ → Sample r} {B : Finset (Fin (r+2))} {L : Fin (r+2) → ℕ}
    {i j : Fin (r+2)} {M : ℝ} {joint : Bool}

open Diagonal Sample
open LargeBox (window atomPhase)

def offset (B : Finset (Fin (r+2))) := B.map (Fin.succEmb _)
def labels (L : Fin (r+2) → ℕ) : Fin (r+3) → ℕ := Fin.cons 0 L
theorem emb_succ (i : Fin (r+2)) : Fin.succEmb (r+2) i = i.succ := rfl

@[simp] theorem mem_offset : i.succ ∈ offset B ↔ i ∈ B := by simp [offset]
@[simp] theorem offset_ne : 0 ∉ offset B := by simp [offset]
@[simp] theorem label_succ : labels L i.succ = L i := by simp [labels]

theorem offset_strict (h : StrictAntiOn L (↑B)) :
    ∀ i ∈ offset B, ∀ j ∈ offset B, i < j → labels L j < labels L i := by
  intro i hi j hj hij
  cases i using Fin.cases with
  | zero => exact (offset_ne hi).elim
  | succ i =>
    cases j using Fin.cases with
    | zero => exact (offset_ne hj).elim
    | succ j =>
      rw [label_succ,label_succ]
      exact h (mem_offset.mp hi) (mem_offset.mp hj) (Fin.succ_lt_succ_iff.mp hij)

theorem product_pairs (B : Finset (Fin (r+2))) (L : Fin (r+2) → ℕ) (v : Phases r) :
    (∏ i : offset B, ∏ j ∈ univ.filter (fun j : offset B => i < j),
        (poissonPoint (labels L i) (v i) - poissonPoint (labels L j) (v j)) /
        ((poissonEta (labels L i):ℂ) - (poissonEta (labels L j):ℂ))) = endProduct B L v := by
  let f (i j : Fin (r+3)) := (poissonPoint (labels L i) (v i) - poissonPoint (labels L j) (v j)) /
        ((poissonEta (labels L i):ℂ) - (poissonEta (labels L j):ℂ))
  let g (i : Fin (r+3)) := ∏ j ∈ offset B, if i < j then f i j else 1
  trans ∏ i ∈ offset B, g i
  · rw [← prod_coe_sort (offset B) g]
    apply prod_congr rfl
    intro i _
    rw [prod_filter]
    exact prod_coe_sort (offset B) (fun j => if i.val < j then f i j else 1)
  simp only [g,offset,prod_map,emb_succ,Fin.succ_lt_succ_iff,f,label_succ]
  rfl

def limitKernel (joint : Bool) (B : Finset (Fin (r+2))) (q : Phases r → ℝ) (v : Phases r) :=
  (exp (-q (cut B v)):ℂ) * (padding joint v:ℂ)

def model (joint : Bool) (B : Finset (Fin (r+2))) (L : Fin (r+2) → ℕ)
    (q : Phases r → ℝ) (v : Phases r) :=
  limitKernel joint B q v * poissonWeyl (offset B) (labels L) v

theorem model_pos (joint : Bool) (h : StrictAntiOn L (↑B)) {q : Phases r → ℝ}
    (hi : MeasureTheory.Integrable (model joint B L q)) :
    ∃ c : ℝ, 0 < c ∧ (∫ v, model joint B L q v) = (c:ℂ) := by
  apply poissonWeyl_integral_real _ _ (offset_strict h) (limitKernel joint B q) _ _ hi
  · intro v
    have hh := padding_pos joint v
    rw [limitKernel,← Complex.ofReal_mul,Complex.ofReal_re,Complex.ofReal_im]
    exact ⟨by positivity,rfl⟩
  intro v
  have he : cut B (poissonBlank (offset B) v) = cut B v := by
    funext i
    cases i using Fin.cases with
    | zero => simp [cut,poissonBlank]
    | succ i => by_cases hi : i ∈ B <;> simp [cut,poissonBlank,blank,angle,hi]
  simp [limitKernel,he,padding,poissonBlank]

theorem Profile.exponential_limit (h : Profile s B L) (hr : Regime s M)
    (hc : CountWindow s joint) (v : Phases r) {q : ℝ}
    (hq : Tendsto (fun t => (s t).z.halfForm joint (cut B v)) atTop (𝓝 q)) :
    Tendsto (fun t => Complex.exp ((s t).z.localLog joint v)*chord ((s t).inversionPhase joint v))
      atTop (𝓝 ((exp (-q):ℂ)* ∏ i ∈ offset B, Complex.exp (atomPhase (labels L) v i))) := by
  have ha := h.local_limit hr hc v hq
  have hb := ((Complex.continuous_ofReal.tendsto _).comp
    (h.offset_limit hr hc v)).const_mul Complex.I
  have ht := (ha.add hb).cexp
  have he : jumpSum B L v + Complex.I*(∑ i ∈ B,tailPhase L v i:ℝ) =
      ∑ i ∈ offset B, atomPhase (labels L) v i := by
    rw [jumpSum,offset,sum_map,Complex.ofReal_sum,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    simp only [emb_succ,atomPhase,label_succ,LargeBox.tailPhase,tailPhase,jump]
    push_cast;ring
  rw [add_assoc,he,Complex.exp_add,Complex.exp_sum,← Complex.ofReal_neg,← Complex.ofReal_exp] at ht
  simp_rw [chord,← Complex.exp_add]
  exact ht

end
end Foulkes.FixedScale.Spatial
