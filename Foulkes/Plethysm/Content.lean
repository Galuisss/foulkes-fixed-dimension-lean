import Foulkes.Finite.CharacterWeights

namespace Foulkes.FixedScale.Plethysm
open scoped BigOperators Classical
open OAI.Problem346.FiniteCharacter Foulkes.Finite Finset
noncomputable section

variable {A : Type} [Fintype A] [DecidableEq A] {n r s m v : ℕ}

abbrev Counts (A : Type) [Fintype A] [DecidableEq A] (n : ℕ) := ↥(piAntidiag (univ : Finset A) n)

def counts (f : Fin n → A) : Counts A n :=
  ⟨fun a => Nat.card {j // f j = a},mem_piAntidiag.mpr ⟨by
    simp only [Nat.card_eq_fintype_card,← Fintype.card_sigma]
    exact (Fintype.card_congr (Equiv.sigmaFiberEquiv f)).trans (Fintype.card_fin _),by simp⟩⟩

theorem counts_sum (f : Fin n → A) (g : A → ℕ) :
    ∑ a, (counts f).val a * g a = ∑ i, g (f i) := by
  simp only [counts,Nat.card_eq_fintype_card,Fintype.card_subtype,card_filter,sum_mul]
  rw [sum_comm]
  simp

theorem counts_permute (f : Fin n → A) (σ : Equiv.Perm (Fin n)) :
    counts (f ∘ σ) = counts f := by
  apply Subtype.ext
  funext i
  exact Nat.card_congr (Equiv.subtypeEquiv σ (fun _ => Iff.rfl))

theorem exists_reindex {f g : Fin n → A} (h : counts f = counts g) :
    ∃ σ : Equiv.Perm (Fin n), ∀ j, g (σ j) = f j := by
  have he (a : A) : Fintype.card {j // f j = a} = Fintype.card {j // g j = a} := by
    simpa only [counts,Nat.card_eq_fintype_card] using congrArg (fun c => c.val a) h
  let e (a : A) := Fintype.equivOfCardEq (he a)
  exact ⟨Equiv.ofFiberEquiv e,Equiv.ofFiberEquiv_map e⟩

def copyEquiv (c : Counts A n) (i : A) :
    {p : (Σ a, Fin (c.val a)) // p.1 = i} ≃ Fin (c.val i) where
  toFun p := by obtain ⟨⟨a,j⟩,h⟩ := p; change a=i at h; subst a; exact j
  invFun j := ⟨⟨i,j⟩,rfl⟩
  left_inv := by rintro ⟨⟨a,j⟩,h⟩; change a=i at h; subst a; rfl
  right_inv _ := rfl

theorem realize (c : Counts A n) : ∃ f : Fin n → A, counts f = c := by
  let e := Fintype.equivOfCardEq (show Fintype.card (Fin n) = Fintype.card (Σ a, Fin (c.val a)) by
    simp only [Fintype.card_fin,Fintype.card_sigma]
    exact (mem_piAntidiag.mp c.property).1.symm)
  refine ⟨fun j => (e j).1,Subtype.ext ?_⟩
  funext i
  change Nat.card {j // (e j).1 = i} = c.val i
  rw [Nat.card_congr ((e.subtypeEquiv (fun _ => Iff.rfl)).trans (copyEquiv c i))]
  simp

abbrev Letter (s r v : ℕ) := Fin s × InnerWeights r v
abbrev Table (s r v m : ℕ) := Counts (Letter s r v) m

def left (c : Table s r v m) (i : Fin s) := ∑ a, c.val a * (if a.1 = i then 1 else 0)
def right (c : Table s r v m) (i : Fin r) := ∑ a, c.val a * a.2.val i

abbrev Outer (m s : ℕ) := PositionColourings (Fin m) (Fin s)
abbrev Inner (m r v : ℕ) := PositionColourings (Fin m × Fin v) (Fin r)

def row (g : Inner m r v) (i : Fin m) : InnerWeights r v := counts (fun j => g (i,j))
def letter (f : Outer m s) (g : Inner m r v) (i : Fin m) : Letter s r v := (f i,row g i)
def table (f : Outer m s) (g : Inner m r v) : Table s r v m := counts (letter f g)

theorem left_table (f : Outer m s) (g : Inner m r v) (i : Fin s) :
    left (table f g) i = colouringContent f i := by
  rw [left,table,counts_sum]
  simp only [letter,colouringContent,Nat.card_eq_fintype_card,Fintype.card_subtype,card_filter]
  apply sum_congr rfl
  intro j _
  by_cases hj : f j = i <;> simp [hj]

theorem right_table (f : Outer m s) (g : Inner m r v) (i : Fin r) :
    right (table f g) i = colouringContent g i := by
  rw [right,table,counts_sum]
  simp only [letter,row,counts,colouringContent,Nat.card_eq_fintype_card,Fintype.card_subtype,
    card_filter,Fintype.sum_prod_type]

theorem realize_table (c : Table s r v m) : ∃ f g, table f g = c := by
  obtain ⟨w,hw⟩ := realize c
  choose u hu using fun j => realize (w j).2
  refine ⟨fun i => (w i).1,fun p => u p.1 p.2,?_⟩
  refine Eq.trans (congrArg counts ?_) hw
  funext i
  exact Prod.ext rfl (hu i)

end
end Foulkes.FixedScale.Plethysm
