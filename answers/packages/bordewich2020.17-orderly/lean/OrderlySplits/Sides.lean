module
public import OrderlySplits.Defs
@[expose] public noncomputable section
namespace OrderlySplits
open scoped Classical
open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]
  {F : System α} {A B C D S T U : Finset α} {x y z : α}

omit [Fintype α] in
@[simp] theorem cut_same (A : Finset α) (x : α) : cut A x x = 0 := by simp [cut]

omit [Fintype α] in
@[simp] theorem cut_empty : cut (∅ : Finset α) = 0 := by
  funext a b;simp [cut]

@[simp] theorem cut_compl (A : Finset α) : cut Aᶜ = cut A := by
  funext a b;simp [cut,not_iff_not]

omit [Fintype α] in
theorem cut_symm (A : Finset α) (x y : α) : cut A x y = cut A y x := by
  simp only [cut,iff_comm]

omit [Fintype α] in
theorem cut_nonneg (A : Finset α) (x y : α) : 0 ≤ cut A x y := by
  unfold cut;split <;> norm_num

omit [Fintype α] in
theorem cut_zero : cut A x y = 0 ↔ (x ∈ A ↔ y ∈ A) := by simp [cut]

omit [Fintype α] in
theorem cut_one : cut A x y = 1 ↔ ¬(x ∈ A ↔ y ∈ A) := by simp [cut]

theorem cut_eq_iff : cut S = cut T ↔ S = T ∨ S = Tᶜ := by
  constructor
  · intro h
    by_cases k : S = T
    · exact .inl k
    have m : ∃ x, ¬(x ∈ S ↔ x ∈ T) := by
      by_contra! n;exact k (Finset.ext n)
    obtain ⟨x,i⟩ := m
    right
    ext y
    have e : cut S x y = 0 ↔ cut T x y = 0 := by rw [h]
    simp only [cut_zero] at e
    rw [mem_compl];tauto
  rintro (rfl|rfl) <;> simp

theorem hasSide.other (h : hasSide F S) : hasSide F Sᶜ := by
  change S ∈ F ∨ Sᶜ ∈ F at h
  change Sᶜ ∈ F ∨ (Sᶜ)ᶜ ∈ F
  rwa [compl_compl,or_comm]

@[simp] theorem side_compl : hasSide F Sᶜ ↔ hasSide F S :=
  ⟨fun h => by simpa using h.other,fun h => h.other⟩

theorem hasSide.column (h : hasSide F S) : ∃ i : F, cut i.val = cut S := by
  rcases h with a|b
  · exact ⟨⟨_,a⟩,rfl⟩
  exact ⟨⟨_,b⟩,cut_compl _⟩

theorem column_side (m : S ∈ F) (e : cut S = cut T) : hasSide F T := by
  rcases cut_eq_iff.mp e with rfl|rfl
  · exact .inl m
  exact .inr m

omit [Fintype α] in
theorem inCone.add {d e : α → α → ℝ} (h : inCone F d) (k : inCone F e) : inCone F (d+e) := by
  obtain ⟨w,i,rfl⟩ := h
  obtain ⟨u,j,rfl⟩ := k
  refine ⟨w+u,fun A m => add_nonneg (i A m) (j A m),?_⟩
  funext a b
  simp [weighted,add_mul,sum_add_distrib]

omit [Fintype α] in
theorem inCone.zero (F : System α) : inCone F 0 := by
  refine ⟨0,fun _ _ => le_rfl,?_⟩
  funext a b;simp [weighted]

theorem hasSide.cone (h : hasSide F A) : inCone F (cut A) := by
  obtain ⟨⟨S,m⟩,e⟩ := h.column
  refine ⟨fun T => if S = T then 1 else 0,fun _ _ => by dsimp;split <;>norm_num,?_⟩
  rw [← e]
  funext a b
  simp [weighted,ite_mul,m]

omit [Fintype α] in
theorem inCone.sum {ι : Type*} {f : ι → α → α → ℝ} {I : Finset ι}
    (h : ∀ i ∈ I, inCone F (f i)) : inCone F (∑ i ∈ I, f i) := by
  induction I using Finset.induction_on with
  | empty => rw [sum_empty];exact .zero _
  | @insert i I n ih =>
    rw [sum_insert n]
    exact (h i (mem_insert_self ..)).add (ih fun _ j => h _ (mem_insert_of_mem j))

theorem parts (p : partition4 A B C D) (x : α) :
    (x ∈ A ∧ x ∉ B ∧ x ∉ C ∧ x ∉ D) ∨ (x ∉ A ∧ x ∈ B ∧ x ∉ C ∧ x ∉ D) ∨
    (x ∉ A ∧ x ∉ B ∧ x ∈ C ∧ x ∉ D) ∨ (x ∉ A ∧ x ∉ B ∧ x ∉ C ∧ x ∈ D) := by
  obtain ⟨_,_,_,_,h,a,b,c,d,e,f⟩ := p
  have m : x ∈ A ∪ B ∪ C ∪ D := h.symm ▸ mem_univ x
  simp only [disjoint_left,mem_union] at *
  grind

theorem circuit (A B C D : Finset α) (hp : partition4 A B C D) :
    cut A + cut B + cut C + cut D = cut (A ∪ B) + cut (A ∪ C) + cut (B ∪ C) := by
  funext a b
  simp only [Pi.add_apply,cut,mem_union]
  have l := parts hp a
  have r := parts hp b
  grind

theorem part_flip (p : partition4 A B C D) : partition4 B A D C := by
  obtain ⟨a,b,c,d,e,f,g,h,i,j,k⟩ := p
  exact ⟨b,a,d,c,(by ac_rfl : B ∪ A ∪ D ∪ C = A ∪ B ∪ C ∪ D).trans e,
    f.symm,j,i,h,g,k.symm⟩

theorem part_swap (p : partition4 A B C D) : partition4 A C B D := by
  obtain ⟨a,b,c,d,e,f,g,h,i,j,k⟩ := p
  exact ⟨a,c,b,d,(by ac_rfl : A ∪ C ∪ B ∪ D = A ∪ B ∪ C ∪ D).trans e,
    g,f,h,i.symm,k,j⟩

theorem part_turn (p : partition4 A B C D) : partition4 A B D C := by
  obtain ⟨a,b,c,d,e,f,g,h,i,j,k⟩ := p
  exact ⟨a,b,d,c,(by ac_rfl : A ∪ B ∪ D ∪ C = A ∪ B ∪ C ∪ D).trans e,
    f,h,g,j,i,k.symm⟩

theorem part_compl (p : partition4 A B C D) : (A ∪ B)ᶜ = C ∪ D := by
  ext x
  have := parts p x
  simp only [mem_compl,mem_union];tauto

theorem part_unique (p : partition4 A B C D) (a : x ∈ A) :
    x ∉ B ∧ x ∉ C ∧ x ∉ D := by have := parts p x;tauto

end OrderlySplits
