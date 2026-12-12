import Foulkes.FixedDimension

/-! Recover the symmetric-group module as the multilinear part of the
tensor coinvariant functor on one coordinate space. -/
namespace OAI.Problem346.FiniteCharacter.Position
open scoped Classical TensorProduct
open Equiv Representation
noncomputable section

variable {I A B : Type} [Fintype I] [DecidableEq I] [AddCommGroup A] [Module ℂ A]
  [AddCommGroup B] [Module ℂ B]

abbrev V (I : Type) := I → ℂ
abbrev Words (I : Type) := ⨂[ℂ] _ : I, V I

def basis (I : Type) [Fintype I] [DecidableEq I] : Module.Basis (I → I) ℂ (Words I) :=
  Basis.piTensorProduct (fun _ : I => Pi.basisFun ℂ I)

theorem basis_word (w : I → I) :
    basis I w = PiTensorProduct.tprod ℂ (fun i => Pi.basisFun ℂ I (w i)) :=
  Basis.piTensorProduct_apply _ w

theorem permute_word (g : Perm I) (w : I → I) :
    tensorPermutationRep I (V I) g (basis I w) = basis I (w ∘ g.symm) := by
  rw [basis_word,basis_word,tensorPermutationRep_tprod]
  rfl

variable (ρ : Representation ℂ (Perm I) A)
abbrev Eval := Coinvariants (ρ.tprod (tensorPermutationRep I (V I)))

def mkWord (x : A) (w : I → I) : Eval ρ :=
  Coinvariants.mk _ (x ⊗ₜ[ℂ] basis I w)

def includeAll : A →ₗ[ℂ] Eval ρ :=
  (Coinvariants.mk _).comp ((TensorProduct.mk ℂ A (Words I)).flip (basis I id))

theorem perm_word_eq (x : A) (g : Perm I) : mkWord ρ x g = includeAll ρ (ρ g x) := by
  have h := Coinvariants.mk_self_apply (ρ.tprod (tensorPermutationRep I (V I))) g
    (x ⊗ₜ[ℂ] basis I g)
  change Coinvariants.mk _ (ρ g x ⊗ₜ[ℂ] tensorPermutationRep I (V I) g (basis I g)) = _ at h
  rw [permute_word,show (g ∘ g.symm : I → I) = id from funext g.apply_symm_apply] at h
  exact h.symm

def readWord (w : I → I) : A →ₗ[ℂ] A :=
  if hw : Function.Bijective w then ρ (Equiv.ofBijective w hw) else 0

theorem read_perm (g : Perm I) : readWord ρ g = ρ g := by
  rw [readWord,dite_eq_left g.bijective]
  exact congrArg ρ (Equiv.ext fun _ => rfl)

private theorem read_moved (g : Perm I) (w : I → I) (x : A) :
    readWord ρ (w ∘ g.symm) (ρ g x) = readWord ρ w x := by
  by_cases hw : Function.Bijective w
  · let σ : Perm I := Equiv.ofBijective w hw
    change readWord ρ (σ * g⁻¹) (ρ g x) = readWord ρ σ x
    rw [read_perm,read_perm,← Module.End.mul_apply,← map_mul,inv_mul_cancel_right]
  · have h' : ¬ Function.Bijective (w ∘ g.symm) := by
      intro hb
      apply hw
      simpa [Function.comp_def] using hb.comp g.bijective
    simp only [readWord,dite_eq_right hw,dite_eq_right h',LinearMap.zero_apply]

def readTensor : (A ⊗[ℂ] Words I) →ₗ[ℂ] A :=
  TensorProduct.lift (((basis I).constr ℂ (readWord ρ)).flip)

theorem read_tensor_word (x : A) (w : I → I) :
    readTensor ρ (x ⊗ₜ[ℂ] basis I w) = readWord ρ w x := by
  simp [readTensor]

def extract : Eval ρ →ₗ[ℂ] A :=
  Coinvariants.lift _ (readTensor ρ) (fun g => by
    apply TensorProduct.ext
    apply LinearMap.ext
    intro x
    apply (basis I).ext
    intro w
    change readTensor ρ (ρ g x ⊗ₜ[ℂ] tensorPermutationRep I (V I) g (basis I w)) = _
    rw [permute_word,read_tensor_word,read_moved]
    exact (read_tensor_word ρ x w).symm)

theorem extract_word (x : A) (w : I → I) : extract ρ (mkWord ρ x w) = readWord ρ w x :=
  read_tensor_word ρ x w

@[simp] theorem extract_include (x : A) : extract ρ (includeAll ρ x) = x := by
  change extract ρ (mkWord ρ x (1 : Perm I)) = _
  rw [extract_word,read_perm,map_one,Module.End.one_apply]

def act (f : V I →ₗ[ℂ] V I) : Module.End ℂ (Eval ρ) :=
  Coinvariants.map _ _ ((tensorMapIntertwining I f).lTensor ρ)

theorem act_word (f : V I →ₗ[ℂ] V I) (x : A) (w : I → I) :
    act ρ f (mkWord ρ x w) = Coinvariants.mk (ρ.tprod (tensorPermutationRep I (V I)))
      (x ⊗ₜ[ℂ] PiTensorProduct.tprod ℂ (fun i => f (Pi.basisFun ℂ I (w i)))) := by
  change Coinvariants.mk _ (x ⊗ₜ[ℂ] PiTensorProduct.map (fun _ : I => f) (basis I w)) = _
  rw [basis_word,PiTensorProduct.map_tprod]

def relabel (g : Perm I) : V I →ₗ[ℂ] V I :=
  (Pi.basisFun ℂ I).constr ℂ (fun j => Pi.basisFun ℂ I (g j))

theorem act_include (g : Perm I) (x : A) : act ρ (relabel g) (includeAll ρ x) = includeAll ρ (ρ g x) := by
  change act ρ (relabel g) (mkWord ρ x id) = _
  rw [act_word,← perm_word_eq]
  simp only [relabel,Module.Basis.constr_basis,id_eq,mkWord,basis_word]

def delete (i : I) : V I →ₗ[ℂ] V I :=
  (Pi.basisFun ℂ I).constr ℂ (fun j => if j=i then (0:V I) else Pi.basisFun ℂ I j)

theorem delete_word (i : I) (x : A) (w : I → I) :
    act ρ (delete i) (mkWord ρ x w) = if i ∈ Set.range w then 0 else mkWord ρ x w := by
  rw [act_word]
  simp only [delete,Module.Basis.constr_basis]
  split_ifs with hi
  · obtain ⟨k,hk⟩ := hi
    rw [MultilinearMap.map_coord_zero _ k (by simp [hk]),TensorProduct.tmul_zero,map_zero]
  · simp only [Set.mem_range,not_exists] at hi
    simp only [hi,ite_false,mkWord,basis_word]

def keep : List I → Module.End ℂ (Eval ρ)
  | [] => LinearMap.id
  | i :: is => (LinearMap.id - act ρ (delete i)).comp (keep is)

theorem keep_word (s : List I) (x : A) (w : I → I) :
    keep ρ s (mkWord ρ x w) =
      if ∀ i ∈ s, i ∈ Set.range w then mkWord ρ x w else 0 := by
  induction s with
  | nil => simp [keep]
  | cons i s ih =>
    rw [keep,LinearMap.comp_apply,ih]
    by_cases hs : ∀ j ∈ s, j ∈ Set.range w
    · rw [ite_eq_left hs,LinearMap.sub_apply,LinearMap.id_apply,delete_word]
      by_cases hi : i ∈ Set.range w
      · rw [ite_eq_left hi,ite_eq_left (List.forall_mem_cons.mpr ⟨hi,hs⟩),sub_zero]
      · rw [ite_eq_right hi,ite_eq_right (fun h => hi (h i List.mem_cons_self)),sub_self]
    · simp only [List.forall_mem_cons,hs,and_false,ite_false,map_zero]

theorem keep_all :
    keep ρ (Finset.univ : Finset I).toList = (includeAll ρ).comp (extract ρ) := by
  apply Coinvariants.hom_ext
  apply TensorProduct.ext
  apply LinearMap.ext
  intro x
  apply (basis I).ext
  intro w
  change keep ρ _ (mkWord ρ x w) = includeAll ρ (extract ρ (mkWord ρ x w))
  rw [keep_word,extract_word]
  have he : (∀ i ∈ (Finset.univ : Finset I).toList, i ∈ Set.range w) ↔
      Function.Bijective w := by
    simpa [Function.Surjective,Set.mem_range] using (Finite.surjective_iff_bijective (f:=w))
  by_cases hb : Function.Bijective w
  · rw [ite_eq_left (he.mpr hb),readWord,dite_eq_left hb]
    exact perm_word_eq ρ x (Equiv.ofBijective w hb)
  · rw [ite_eq_right (mt he.mp hb),readWord,dite_eq_right hb]; simp

theorem recover {z : Eval ρ} (hz : ∀ i, act ρ (delete i) z = 0) :
    includeAll ρ (extract ρ z) = z := by
  change ((includeAll ρ).comp (extract ρ)) z = _
  rw [← keep_all]
  suffices h : ∀ s : List I, keep ρ s z = z from h _
  intro s
  induction s with
  | nil => rfl
  | cons i s ih => simp only [keep,LinearMap.comp_apply,ih,LinearMap.sub_apply,
      LinearMap.id_apply,hz,sub_zero]

theorem recover_include (x : A) (i : I) : act ρ (delete i) (includeAll ρ x) = 0 := by
  change act ρ (delete i) (mkWord ρ x id) = _
  rw [delete_word,ite_eq_left ⟨i,rfl⟩]

/-- A natural injection on the coordinate space induces an actual injection
on the two position modules, by restricting to the multilinear summands. -/
theorem recover_embedding (σ : Representation ℂ (Perm I) B)
    (F : Eval ρ →ₗ[ℂ] Eval σ) (hf : Function.Injective F)
    (hnat : ∀ (f : V I →ₗ[ℂ] V I) (x : Eval ρ), F (act ρ f x) = act σ f (F x)) :
    ∃ L : IntertwiningMap ρ σ, Function.Injective L := by
  let g := (extract σ).comp (F.comp (includeAll ρ))
  have he (x : A) : includeAll σ (g x) = F (includeAll ρ x) := by
    apply recover
    intro i
    rw [LinearMap.comp_apply,← hnat,recover_include,map_zero]
  have hi : Function.Injective (includeAll σ) :=
    (show Function.LeftInverse (extract σ) (includeAll σ) from extract_include σ).injective
  refine ⟨⟨g,?_⟩,?_⟩
  · intro p
    apply LinearMap.ext
    intro x
    apply hi
    change includeAll σ (g (ρ p x)) = includeAll σ (σ p (g x))
    rw [he,← act_include,← act_include,he,hnat]
  · intro x y h
    have e : g x = g y := h
    have ex := congrArg (includeAll σ) e
    rw [he,he] at ex
    simpa using congrArg (extract ρ) (hf ex)

end
end OAI.Problem346.FiniteCharacter.Position
