import Foulkes.Highest.Triangular

namespace OAI.Problem346.FiniteCharacter.Highest
open Representation
open scoped Classical
noncomputable section
variable {I J K : Type} {r : ℕ} {l m p : Fin r → ℕ}
abbrev Word (I : Type) (l : Fin r → ℕ) := ContentColourings I (Fin r) l
abbrev Words (I : Type) (l : Fin r → ℕ) := Word I l →₀ ℂ

theorem content_sum [Fintype I] (c : PositionColourings I (Fin r)) :
    ∑ i, colouringContent c i = Fintype.card I := by
  rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv (c : I → Fin r)), Fintype.card_sigma]
  simp only [colouringContent,Nat.card_eq_fintype_card]

theorem word_sum [Fintype I] (c : Word I l) : ∑ i, l i = Fintype.card I := by
  simpa only [c.property] using content_sum c.val

theorem content_count [Fintype I] (c : PositionColourings I (Fin r)) (i : Fin r) :
    colouringContent c i = ∑ j, if c j = i then 1 else 0 := by
  rw [colouringContent,Nat.card_eq_fintype_card,Fintype.card_subtype]
  simp

variable [Fintype I] [Fintype J] [Fintype K]

theorem content_split (e : I ⊕ J ≃ K) (c : PositionColourings K (Fin r)) :
    colouringContent c = colouringContent (fun i => c (e (.inl i))) +
      colouringContent (fun j => c (e (.inr j))) := by
  funext k
  rw [Pi.add_apply,content_count,content_count,content_count,
    ← Equiv.sum_comp e (fun i => if c i = k then 1 else 0), Fintype.sum_sum_type]

def joinWord (e : I ⊕ J ≃ K) (h : l + m = p) (x : Word I l) (y : Word J m) : Word K p :=
  ⟨fun k => Sum.elim x.val y.val (e.symm k),by
    intro i
    rw [content_split e, ← h]
    simp only [Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr,Pi.add_apply]
    exact congrArg₂ (· + ·) (x.property i) (y.property i)⟩

@[simp] theorem joinWord_left (e : I ⊕ J ≃ K) (h : l + m = p)
    (x : Word I l) (y : Word J m) (i : I) :
    (joinWord e h x y).val (e (.inl i)) = x.val i := by simp [joinWord]

@[simp] theorem joinWord_right (e : I ⊕ J ≃ K) (h : l + m = p)
    (x : Word I l) (y : Word J m) (j : J) :
    (joinWord e h x y).val (e (.inr j)) = y.val j := by simp [joinWord]

theorem splitWord (e : I ⊕ J ≃ K) (z : Word K p) :
    ∃ (l m : Fin r → ℕ) (h : l+m=p) (x : Word I l) (y : Word J m), joinWord e h x y = z := by
  let x := fun i => z.val (e (.inl i))
  let y := fun j => z.val (e (.inr j))
  have h : colouringContent x + colouringContent y = p :=
    (content_split e z.val).symm.trans (funext z.property)
  refine ⟨_,_,h,⟨x,fun _ => rfl⟩,⟨y,fun _ => rfl⟩,Subtype.ext ?_⟩
  funext k
  obtain ⟨i|j,rfl⟩ := e.surjective k
  · simp [joinWord,x]
  · simp [joinWord,y]

def join (e : I ⊕ J ≃ K) (h : l+m=p) :
    Words I l →ₗ[ℂ] Words J m →ₗ[ℂ] Words K p :=
  Finsupp.linearCombination ℂ fun x => Finsupp.lmapDomain ℂ ℂ (joinWord e h x)

@[simp] theorem join_single (e : I ⊕ J ≃ K) (h : l+m=p) (x : Word I l) (y : Word J m)
    (c d : ℂ) : join e h (Finsupp.single x c) (Finsupp.single y d) =
      Finsupp.single (joinWord e h x y) (c*d) := by
  simp [join,Finsupp.lmapDomain_apply]

def extendLeft (e : I ⊕ J ≃ K) (g : Equiv.Perm I) : Equiv.Perm K :=
  (e.symm.trans (Equiv.sumCongr g (Equiv.refl J))).trans e

theorem joinWord_smul (e : I ⊕ J ≃ K) (h : l + m = p) (g : Equiv.Perm I)
    (x : Word I l) (y : Word J m) :
    joinWord e h (g • x) y = extendLeft e g • joinWord e h x y := by
  apply Subtype.ext
  funext k
  change _ = (joinWord e h x y).val ((extendLeft e g).symm k)
  obtain ⟨i|j,rfl⟩ := e.surjective k <;> simp [extendLeft]; rfl

omit [Fintype I] in
theorem Y_apply (g : Equiv.Perm I) (v : Words I l) (x : Word I l) :
    Y I l g v (g • x) = v x := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add _ _ ha hb => simp [ha,hb]
  | single y c => simp [Y,youngPermutationRep,Finsupp.single_apply]

def extract (e : I ⊕ J ≃ K) (h : l+m=p) (y : Word J m) :
    Words K p →ₗ[ℂ] Words I l :=
  (Finsupp.linearEquivFunOnFinite ℂ ℂ (Word I l)).symm.toLinearMap.comp
    (LinearMap.pi fun x => Finsupp.lapply (joinWord e h x y))

@[simp] theorem extract_apply (e : I ⊕ J ≃ K) (h : l+m=p) (y : Word J m)
    (v : Words K p) (x : Word I l) : extract e h y v x = v (joinWord e h x y) := by
  simp [extract]

end
end OAI.Problem346.FiniteCharacter.Highest
