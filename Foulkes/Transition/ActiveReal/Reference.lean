import Foulkes.Transition.ActiveReal.Geometry
import Foulkes.Transition.ReferenceLoadShell
import Foulkes.FixedScale.Spatial.Variance

namespace Foulkes.FixedScale.Transition.ActiveReal

open Finset Real Spatial

noncomputable section

variable {r a d : ℕ}

/-- A change of the degree cap leaves all non-first coordinates of the
old atoms intact. -/
private theorem sum_degree_le (a d : ℕ) (h : a ≤ d)
    (p : (Fin (r+2) → ℕ) → Prop) [DecidablePred p] (f : (Fin (r+2) → ℕ) → ℝ) :
    (∑ α : Atom (r+2) a with p (part α), f (part α)) =
      ∑ α : Atom (r+2) d with p (part α) ∧ (∑ i, part α i) ≤ a, f (part α) := by
  have htotal {b : ℕ} (α : Atom (r+2) b) : ∑ i, part α i ≤ b :=
    (Nat.le_add_left _ _).trans (part_total α).le
  let liftAtom (α : Atom (r+2) a) :=
    Box.Rectangle.complete (d:=d) (part α) ((htotal α).trans h)
  refine sum_bij (fun α _ => liftAtom α) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro α hα
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hα).2,htotal α⟩
  · intro α _ β _ he
    exact part_injective (congrArg (fun β : Atom (r+2) d => part β) he)
  · intro α hα
    obtain ⟨hp,hA⟩ := (mem_filter.mp hα).2
    let β := Box.Rectangle.complete (d:=a) (part α) hA
    exact ⟨β,mem_filter.mpr ⟨mem_univ _,hp⟩,part_injective rfl⟩

theorem positiveMean_degree_mono (h : a ≤ d) {u : ℝ} {v : Fin (r+2) → ℝ}
    (hu : u ≤ 0) (hv : ∀ i, v i < 0) :
    positiveMean a u v ≤ positiveMean d u v := by
  unfold positiveMean mean positiveParts parts
  simp_rw [filter_filter]
  let p (f : Fin (r+2) → ℕ) := (2 ≤ ∑ i, f i) ∧ ∃ i : Fin (r+1), 0 < f i.succ
  let f (g : Fin (r+2) → ℕ) := binaryDensity (u+∑ i, (g i:ℝ)*v i)
  change (∑ α : Atom (r+2) a with p (part α), f (part α)) ≤
    ∑ α : Atom (r+2) d with p (part α), f (part α)
  rw [sum_degree_le a d h p f]
  apply sum_le_sum_of_subset_of_nonneg
  · intro α hα
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hα).2.1⟩
  · intro α hα _
    exact Color.density_nonneg (logAt_neg hu hv
      ((by decide : 1 ≤ 2).trans (mem_filter.mp hα).2.1))

private theorem load_degree_increment_two (h : a ≤ d) (u : ℝ)
    (v : Fin (r+2) → ℝ) (i : Fin (r+2)) :
    load (parts (r+2) d 2) u v i - load (parts (r+2) a 2) u v i =
      load ((parts (r+2) d 2).filter fun α => a < ∑ j, part α j) u v i := by
  have hl : load (parts (r+2) a 2) u v i =
      load ((parts (r+2) d 2).filter fun α => (∑ j, part α j) ≤ a) u v i := by
    unfold load parts
    simp_rw [filter_filter]
    exact sum_degree_le a d h (fun g => 2 ≤ ∑ j, g j)
      (fun g => (g i:ℝ)*binaryDensity (u+∑ j, (g j:ℝ)*v j))
  rw [hl]
  unfold load
  simp_rw [← not_le]
  rw [← sum_filter_add_sum_filter_not (parts (r+2) d 2) (fun α => (∑ j,part α j) ≤ a)]
  abel

private theorem load_degree_increment_two_le (h : a ≤ d) {v : Fin (r+2) → ℝ}
    (hv : ∀ i, v i < 0) (i : Fin (r+2)) :
    let D := load (parts (r+2) d 2) 0 v i - load (parts (r+2) a 2) 0 v i
    0 ≤ D ∧ D ≤ load (parts (r+2) d 1) 0 v i - load (parts (r+2) a 1) 0 v i := by
  dsimp only
  rw [load_degree_increment_two h,referenceLoad_degree_increment h]
  constructor
  · exact sum_nonneg fun α hα => mul_nonneg (Nat.cast_nonneg _)
      (Color.density_nonneg (logAt_neg le_rfl hv (nonsingleton _ _ _ (mem_filter.mp hα).1)))
  · apply sum_le_sum_of_subset_of_nonneg
    · intro α hα
      obtain ⟨hp,ht⟩ := mem_filter.mp hα
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,nonsingleton _ _ _ hp⟩,ht⟩
    · intro α hα _
      exact mul_nonneg (Nat.cast_nonneg _) (Color.density_nonneg (logAt_neg le_rfl hv
        (mem_filter.mp (mem_filter.mp hα).1).2))

private theorem shifted_width_le {v : Fin (r+2) → ℝ} (hv : ∀ i, v i < 0)
    (hs : Antitone v) (i : Fin (r+2)) :
    width (fun j => v j-v 0/2) i ≤ 2*width v i := by
  have h := hs (Fin.zero_le i)
  have hhalf : v i-v 0/2 ≤ v i/2 := by linarith
  have hneg : v i-v 0/2 < 0 := hhalf.trans_lt (by linarith only [hv i])
  have hp : 0 < 1-exp (v i-v 0/2) := sub_pos.mpr (exp_lt_one_iff.mpr hneg)
  have hq : 0 < 1-exp (v i) := sub_pos.mpr (exp_lt_one_iff.mpr (hv i))
  have hsq : exp (v i) = exp (v i/2)^2 := by rw [pow_two,← exp_add];congr 1;ring
  change (1-exp (v i-v 0/2))⁻¹ ≤ 2*(1-exp (v i))⁻¹
  rw [← one_div,← one_div,mul_one_div,div_le_div_iff₀ hp hq]
  nlinarith only [hsq,sq_nonneg (1-exp (v i/2)),exp_le_exp.mpr hhalf]

theorem tail_load_bound (h : a ≤ d) {v : Fin (r+2) → ℝ}
    (hv : ∀ i, v i < 0) (hs : Antitone v) (hh : -1 ≤ v 0)
    (he : exp (v 0*(a:ℝ)) ≤ 1/2) (i : Fin (r+2)) :
    let D := load (parts (r+2) d 2) 0 v i - load (parts (r+2) a 2) 0 v i
    0 ≤ D ∧ D ≤ (2^(r+4)*exp (1/2))* exp ((v 0/2)*(a:ℝ)) * ((width v i-1)*volume v) := by
  dsimp only
  have hD := load_degree_increment_two_le h hv i
  have hB := (referenceLoad_degree_increment_le h (u:=0) le_rfl v hv hs he i).2
  simp only [zero_add] at hB
  refine ⟨hD.1,hD.2.trans (hB.trans ?_)⟩
  let v' (j : Fin (r+2)) := v j-v 0/2
  have hv' (j : Fin (r+2)) : v' j < 0 := by
    have h := hs (Fin.zero_le j)
    dsimp [v']
    linarith only [h,hv 0]
  have hw (j) : width v' j ≤ 2*width v j := shifted_width_le hv hs j
  have hV : volume v' ≤ 2^(r+2)*volume v := by
    have h := prod_le_prod₀ (s:=univ) (fun i _ => zero_le_one.trans (width_ge hv' i))
      (fun i _ => hw i)
    simpa only [volume,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin] using h
  have hE : exp (v' i) ≤ exp (1/2)*exp (v i) := by
    rw [← exp_add]
    apply exp_le_exp.mpr
    dsimp [v']
    linarith
  change 2*exp ((v 0/2)*(a:ℝ))*(exp (v' i)*width v' i*volume v') ≤ _
  have ha := mul_le_mul hE (hw i) (zero_le_one.trans (width_ge hv' i))
    (mul_nonneg (exp_pos _).le (exp_pos _).le)
  have ht := mul_le_mul ha hV (zero_le_one.trans (volume_ge hv'))
    (mul_nonneg (mul_nonneg (exp_pos _).le (exp_pos _).le)
      (mul_nonneg (by norm_num) (zero_le_one.trans (width_ge hv i))))
  refine (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 2*exp ((v 0/2)*(a:ℝ)))).trans_eq ?_
  rw [← width_div hv i]
  rw [show r+4 = (r+2)+2 by omega, pow_add]
  ring

theorem reference_width_distance {q : Configuration r} (v : Reference q) {u M : ℝ}
    (z : Saddle d (loads q) u) (hw : 2^(r+3) < loads q 0) (hM : 0 ≤ M) (hm : -M ≤ u)
    (i : Fin (r+2)) :
    |z.v i-v.v i| *(width v.v i-1) ≤
      1+2*(2^(r+2)*Saddle.lowerConstant r M)*(Saddle.volumeConstant r M*(r+3)) := by
  let D := 2^(r+2)*Saddle.lowerConstant r M
  let V := Saddle.volumeConstant r M*(r+3)
  have hD : 0 ≤ D := by unfold D; exact mul_nonneg (by positivity) (Saddle.lowerConstant_pos r M).le
  have hV : 0 ≤ V := by
    have := Saddle.lowerConstant_pos r M
    unfold V Saddle.volumeConstant
    positivity
  have hv := width_sub_one_le q v hw (show -M ≤ 0 by linarith) i
  have hz : loads q i/q.scale ≤ (2*V)*(width z.v i-1) := by
    rw [div_le_iff₀ q.scale_pos]
    have h := mul_le_mul_of_nonneg_left (volume_bounds q z hw hm).2
      (show 0 ≤ 2*(width z.v i-1) by linarith only [width_ge z.neg i])
    exact (z.upper i).trans (by linarith only [h])
  have h' : width v.v i-1 ≤ (2*D*V)*(width z.v i-1) := by
    exact (hv.trans (mul_le_mul_of_nonneg_left hz hD)).trans_eq (by ring)
  have hdist : |z.v i-v.v i| ≤ -z.v i + -v.v i := by
    have hh := abs_sub (z.v i) (v.v i)
    simpa only [abs_of_neg (z.neg i),abs_of_neg (v.neg i)] using hh
  have he := mul_le_mul_of_nonneg_left h' (neg_nonneg.mpr (z.neg i).le)
  have h₂ := mul_le_mul_of_nonneg_left (width_upper z.neg i)
    (show 0 ≤ 2*D*V from mul_nonneg (mul_nonneg (by norm_num) hD) hV)
  exact (mul_le_mul_of_nonneg_right hdist (sub_nonneg.mpr (width_ge v.neg i))).trans
    (by linarith only [he,h₂,width_upper v.neg i])

theorem reference_energy_le {q : Configuration r} (v : Reference q) {u M : ℝ}
    (z : Saddle d (loads q) u) (hd : q.a ≤ d) (hw : 2^(r+3) < loads q 0)
    (hM : 0 ≤ M) (hm : -M ≤ u) (he : exp (v.v 0*(q.a:ℝ)) ≤ 1/2) :
    let V := Saddle.volumeConstant r M*(r+3)
    let E := 1+2*(2^(r+2)*Saddle.lowerConstant r M)*V
    energy (parts (r+2) d 2) u z.v 0 v.v ≤
      (-u)*mean (parts (r+2) d 2) 0 v.v +
        ((r:ℝ)+2)*(2^(r+4)*exp (1/2))* E * V * q.scale * exp ((v.v 0/2)*(q.a:ℝ)) := by
  dsimp only
  rw [energy_eq,sub_zero]
  have hterm : u*(mean (parts (r+2) d 2) u z.v-mean (parts (r+2) d 2) 0 v.v) ≤
      (-u)*mean (parts (r+2) d 2) 0 v.v := by
    have h : 0 ≤ mean (parts (r+2) d 2) u z.v := sum_nonneg fun _ ha =>
      Color.density_nonneg (logAt_neg z.count z.neg (nonsingleton _ _ _ ha))
    linarith only [mul_nonpos_of_nonpos_of_nonneg z.count h]
  refine add_le_add hterm ?_
  let V := Saddle.volumeConstant r M*(r+3)
  let E := 1+2*(2^(r+2)*Saddle.lowerConstant r M)*V
  let C := 2^(r+4)*exp (1/2)
  let T := exp ((v.v 0/2)*(q.a:ℝ))
  have hP : 0 ≤ C*T := by dsimp [C,T]; positivity
  have hV := (volume_bounds q v hw (show -M ≤ 0 by linarith)).2
  change volume v.v ≤ V*q.scale at hV
  have hE : 0 ≤ E := by
    have hD : 0 < Saddle.lowerConstant r M := Saddle.lowerConstant_pos _ _
    unfold E V Saddle.volumeConstant
    positivity
  have h (i : Fin (r+2)) :
      (z.v i-v.v i)*(load (parts (r+2) d 2) u z.v i-load (parts (r+2) d 2) 0 v.v i) ≤
        C*T*(E*(V*q.scale)) := by
    let F := load (parts (r+2) d 2) 0 v.v i-load (parts (r+2) q.a 2) 0 v.v i
    have ht := tail_load_bound hd v.neg v.strict.antitone (v.large_head hw) he i
    change 0 ≤ F ∧ F ≤ C*T*((width v.v i-1)*volume v.v) at ht
    rw [z.eqs i,← v.eqs i]
    rw [show load (parts (r+2) q.a 2) 0 v.v i-load (parts (r+2) d 2) 0 v.v i = -F by
      unfold F; ring]
    calc
      _ ≤ |z.v i-v.v i| *F := by
        have h := le_abs_self ((z.v i-v.v i)*(-F))
        rwa [abs_mul,abs_neg,abs_of_nonneg ht.1] at h
      _ ≤ |z.v i-v.v i| *(C*T*((width v.v i-1)*volume v.v)) :=
        mul_le_mul_of_nonneg_left ht.2 (abs_nonneg _)
      _ = C*T*((|z.v i-v.v i| *(width v.v i-1))*volume v.v) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_right (reference_width_distance v z hw hM hm i) v.volume_pos.le).trans
          (mul_le_mul_of_nonneg_left hV hE)) hP
  refine (sum_le_sum (s:=univ) (fun i _ => h i)).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_ofNat]
  dsimp only [C,T,E,V]
  ring

end
end Foulkes.FixedScale.Transition.ActiveReal
