import Foulkes.Highest.Words
import Foulkes.Highest.Space

namespace OAI.Problem346.FiniteCharacter.Highest
open Representation
open scoped Classical
noncomputable section
variable {I J K : Type} {r : ℕ} {l m p l' m' p' : Fin r → ℕ}
variable [Fintype I] [Fintype J] [Fintype K]

theorem join_equivariant (e : I ⊕ J ≃ K) (h : l + m = p) (g : Equiv.Perm I)
    (v : Words I l) (w : Words J m) :
    join e h (Y I l g v) w = Y K p (extendLeft e g) (join e h v w) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add _ _ ha hb => simp [ha,hb]
  | single x c =>
    induction w using Finsupp.induction_linear with
    | zero => simp
    | add _ _ ha hb => simp only [map_add, ha, hb]
    | single y d => simp only [Y,youngPermutationRep,permutationRep_single,join_single,joinWord_smul]

def slice (e : I ⊕ J ≃ K) (h : l+m=p) (h' : l'+m'=p')
    (f : IntertwiningMap (Y K p) (Y K p')) (w : Words J m) (y : Word J m') :
    IntertwiningMap (Y I l) (Y I l') where
  toLinearMap := (extract e h' y).comp (f.toLinearMap.comp ((join e h).flip w))
  isIntertwining' g := by
    apply LinearMap.ext
    intro v
    ext x : 1
    obtain ⟨x,rfl⟩ := (MulAction.bijective g).surjective x
    change extract e h' y (f (join e h (Y I l g v) w)) (g • x) =
      Y I l' g (extract e h' y (f (join e h v w))) (g • x)
    rw [Y_apply,extract_apply,extract_apply,join_equivariant,IntertwiningMap.isIntertwining,
      joinWord_smul,Y_apply]

theorem joinWord_swap (e : I ⊕ J ≃ K) (h : l+m=p) (x : Word I l) (y : Word J m) :
    joinWord e h x y =
      joinWord ((Equiv.sumComm J I).trans e) ((add_comm _ _).trans h) y x := by
  apply Subtype.ext
  funext k
  obtain ⟨i|j,rfl⟩ := e.surjective k <;> simp [joinWord]

theorem join_swap (e : I ⊕ J ≃ K) (h : l+m=p) (v : Words I l) (w : Words J m) :
    join e h v w = join ((Equiv.sumComm J I).trans e) ((add_comm _ _).trans h) w v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add _ _ ha hb => simp [ha,hb]
  | single x c =>
    induction w using Finsupp.induction_linear with
    | zero => simp
    | add _ _ ha hb => simp [ha,hb]
    | single y d => rw [join_single,join_single,joinWord_swap,mul_comm]

theorem join_left_lower (e : I ⊕ J ≃ K) (h : l+m=p) (h' : l'+m'=p')
    (f : IntertwiningMap (Y K p) (Y K p')) (v : Words I l) (w : Words J m)
    (hv : v ∈ (space I l).toSubmodule) (x : Word I l') (y : Word J m')
    (hlt : level l' < level l) :
    f (join e h v w) (joinWord e h' x y) = 0 := by
  by_cases hl : Nonempty (Word I l)
  · have hz := hv l' ((word_sum x).trans (word_sum hl.some).symm) hlt (slice e h h' f w y)
    have hv' : extract e h' y (f (join e h v w)) = 0 := hz
    rw [← extract_apply e h' y, hv',Finsupp.zero_apply]
  · let : IsEmpty (Word I l) := not_nonempty_iff.mp hl
    rw [show v = 0 by ext i; exact isEmptyElim i]
    simp

theorem level_add (u v : Fin r → ℕ) : level (u+v) = level u + level v := by
  simp [level,mul_add,Finset.sum_add_distrib]

/-- Concatenation of highest vectors stays highest. Any strictly lower
output has dropped in at least one of its two restrictions. -/
theorem join_mem (e : I ⊕ J ≃ K) (h : l+m=p) (v : Words I l) (w : Words J m)
    (hv : v ∈ (space I l).toSubmodule) (hw : w ∈ (space J m).toSubmodule) :
    join e h v w ∈ (space K p).toSubmodule := by
  intro p' _ hlt f
  ext z : 1
  obtain ⟨l',m',h',x,y,rfl⟩ := splitWord e z
  rw [← h,← h',level_add,level_add] at hlt
  by_cases he : level l' < level l
  · exact join_left_lower e h h' f v w hv x y he
  · rw [join_swap,joinWord_swap]
    exact join_left_lower _ _ _ f w v hw y x (by omega)

end
end OAI.Problem346.FiniteCharacter.Highest
