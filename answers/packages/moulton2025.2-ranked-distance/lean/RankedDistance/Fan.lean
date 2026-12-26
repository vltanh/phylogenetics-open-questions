module
public import RankedDistance.Blocks
@[expose] public noncomputable section
namespace RankedDistance
open scoped Classical
open Finset
variable {n : ℕ} {X Y : Chain n} {C D P Q : Cover n} {A B H : Cluster n} {a b c : Fin n}

def markers (C : Cover n) : Prop :=
  ∀ A ∈ C, ∃ a ∈ A, ∀ H ∈ C, a ∈ H → H = A

def start (n : ℕ) : Cover n := univ.image fun a : Fin n => {a}

theorem start_proper (n : ℕ) : proper (start n) := by
  refine ⟨⟨?_,?_⟩,fun x => ⟨{x},mem_image_of_mem _ (mem_univ x),by simp⟩⟩
  · intro A a B b ne
    obtain ⟨x,_,rfl⟩ := mem_image.mp a
    obtain ⟨y,_,rfl⟩ := mem_image.mp b
    simpa using ne
  intro A a
  obtain ⟨x,_,rfl⟩ := mem_image.mp a
  exact singleton_nonempty _

theorem start_card (n : ℕ) : (start n).card = n := by
  unfold start
  rw [card_image_of_injective _ (by intro i j e;simpa using e)]
  simp

theorem packed.markers (p : packed C) : RankedDistance.markers C := by
  intro A a
  obtain ⟨x,m⟩ := p.2 A a
  exact ⟨x,m,fun H i j => p.1.eq i a j m⟩

def fan (B : Cluster n) (F : Cover n) (V : Cluster n) :=
  if V ∈ F then V ∪ B else V

def fans (C D : Cover n) (B : Cluster n) (F : Cover n) : Prop :=
  B ∈ C ∧ F.Nonempty ∧ F ⊆ C.erase B ∧ D = (C.erase B).image (fan B F)

theorem fan_mem {F : Cover n} :
    a ∈ fan B F A ↔ a ∈ A ∨ A ∈ F ∧ a ∈ B := by
  by_cases h : A ∈ F <;> simp [fan,h]

theorem Step.fans (s : Step C D) : ∃ B F, RankedDistance.fans C D B F := by
  rcases s with ⟨A,p,B,q,e,rfl⟩|⟨A,p,B,q,H,r,u,v,w,rfl⟩
  · refine ⟨B,{A},q,singleton_nonempty _,singleton_subset_iff.mpr (mem_erase.mpr ⟨e,p⟩),?_⟩
    ext V
    rw [mem_merge,mem_image]
    constructor
    · rintro (rfl|⟨b,a,j⟩)
      · exact ⟨A,mem_erase.mpr ⟨e,p⟩,by simp [fan]⟩
      exact ⟨V,mem_erase.mpr ⟨b,j⟩,by simp [fan,a]⟩
    rintro ⟨U,i,rfl⟩
    by_cases z : U = A
    · simp [fan,z]
    simp [fan,z,(mem_erase.mp i).1,(mem_erase.mp i).2]
  refine ⟨B,{A,H},q,⟨A,by simp⟩,insert_subset (mem_erase.mpr ⟨u,p⟩)
    (singleton_subset_iff.mpr (mem_erase.mpr ⟨v.symm,r⟩)),?_⟩
  ext V
  simp only [ternary,mem_insert,mem_erase,mem_image]
  constructor
  · rintro (rfl|rfl|⟨a,b,c,j⟩)
    · exact ⟨A,⟨u,p⟩,by simp [fan]⟩
    · exact ⟨H,⟨v.symm,r⟩,by simp [fan,union_comm]⟩
    exact ⟨V,⟨b,j⟩,by simp [fan,a,c]⟩
  rintro ⟨V,⟨b,j⟩,rfl⟩
  by_cases t : V = A
  · exact .inl (by simp [t,fan])
  by_cases e : V = H
  · exact .inr (.inl (by simp [e,fan,union_comm]))
  simp [fan,t,e,b,j]

variable {F : Cover n}

theorem markers.detect (m : markers C) (t : fans C D B F) (j : A ∈ C.erase B) :
    ∃ x ∈ fan B F A, ∀ U ∈ C.erase B, x ∈ fan B F U → U = A := by
  obtain ⟨a,p,l⟩ := m A (mem_erase.mp j).2
  refine ⟨a,fan_mem.mpr (.inl p),?_⟩
  intro U i h
  rcases fan_mem.mp h with e|e
  · exact l _ (mem_erase.mp i).2 e
  exact ((mem_erase.mp j).1 (l B t.1 e.2).symm).elim

theorem markers.inj (m : markers C) (t : fans C D B F) :
    Set.InjOn (fan B F) ↑(C.erase B) := by
  intro U i V j e
  obtain ⟨a,h,l⟩ := m.detect t j
  exact l U i (e.symm ▸ h)

theorem markers.step (m : markers C) (s : Step C D) : markers D := by
  obtain ⟨B,F,t⟩ := s.fans
  intro V i
  rw [t.2.2.2] at i
  obtain ⟨U,j,rfl⟩ := mem_image.mp i
  obtain ⟨a,h,l⟩ := m.detect t j
  refine ⟨a,h,?_⟩
  intro H k z
  rw [t.2.2.2] at k
  obtain ⟨G,r,rfl⟩ := mem_image.mp k
  exact congrArg (fan B F) (l G r z)

theorem markers.card_step (m : markers C) (s : Step C D) : D.card+1 = C.card := by
  obtain ⟨B,F,t⟩ := s.fans
  rw [t.2.2.2,card_image_iff.mpr (m.inj t),card_erase_add_one t.1]

theorem full.step (p : full C) (s : Step C D) : full D := by
  obtain ⟨B,F,t⟩ := s.fans
  rw [t.2.2.2]
  intro x
  obtain ⟨A,j,a⟩ := p x
  by_cases e : A = B
  · obtain ⟨H,i⟩ := t.2.1
    exact ⟨_,mem_image_of_mem _ (t.2.2.1 i),fan_mem.mpr (.inr ⟨i,e ▸ a⟩)⟩
  exact ⟨_,mem_image_of_mem _ (mem_erase.mpr ⟨e,j⟩),fan_mem.mpr (.inl a)⟩

theorem valid.layer (v : valid X) (i : Fin n) :
    markers (X i) ∧ full (X i) ∧ (X i).card + i.val = n := by
  induction i using WellFounded.induction (wellFounded_lt (α := Fin n)) with
  | h i ih =>
    by_cases z : i.val = 0
    · rw [v.1 _ z,z,add_zero]
      exact ⟨(start_proper n).1.markers,(start_proper n).2,start_card n⟩
    let j : Fin n := ⟨i.val-1,by omega⟩
    have k : i.val = j.val+1 := by unfold j;dsimp;omega
    obtain ⟨m,p,h⟩ := ih j (show j < i by omega)
    have s := v.2.2 j i k
    exact ⟨m.step s,p.step s,by have := m.card_step s;omega⟩

theorem tree.layer (v : tree X) (i : Fin n) : proper (X i) := by
  obtain ⟨m,p,_⟩ := v.1.layer i
  exact ⟨⟨v.2 i,fun A a => by obtain ⟨x,j,_⟩ := m _ a;exact ⟨x,j⟩⟩,p⟩

end RankedDistance
