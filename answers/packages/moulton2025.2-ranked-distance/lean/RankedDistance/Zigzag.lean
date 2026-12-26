module
public import RankedDistance.Signals
@[expose] public noncomputable section
namespace RankedDistance
open scoped Classical
open Finset
variable {n : ℕ} {X Y : Chain n} {C D P Q : Cover n} {A B H : Cluster n} {a b c : Fin n}

variable {F : Cover n} {k : ℕ}

theorem fan_signal (t : fans C D B F) (f g : Signal n)
    (r : ∀ A ∈ C.erase B, g (fan B F A) = f A)
    (s : f B ⊆ H ↔ ∀ A ∈ F, f A ⊆ H) : reads C f H ↔ reads D g H := by
  have w (x : Fin n) : (∀ A ∈ C, x ∈ A → f A ⊆ H) ↔ ∀ A ∈ D, x ∈ A → g A ⊆ H := by
    rw [t.2.2.2]
    constructor
    · intro u V i j
      obtain ⟨A,a,rfl⟩ := mem_image.mp i
      rw [r _ a]
      rcases fan_mem.mp j with h|⟨l,m⟩
      · exact u _ (mem_erase.mp a).2 h
      exact s.mp (u B t.1 m) A l
    intro u A i j
    by_cases e : A = B
    · subst A
      apply s.mpr
      intro V v
      have a := t.2.2.1 v
      rw [← r _ a]
      exact u _ (mem_image_of_mem _ a) (fan_mem.mpr (.inr ⟨v,j⟩))
    have a := mem_erase.mpr ⟨e,i⟩
    rw [← r _ a]
    exact u _ (mem_image_of_mem _ a) (fan_mem.mpr (.inl j))
  simp only [reads,w]

theorem cert.up (z : cert P C k) (m : markers C) (s : Step C D) : cert P D (k+1) := by
  obtain ⟨E,b,p,f,l,w⟩ := z
  obtain ⟨B,F,t⟩ := s.fans
  let e := (f B, F.biUnion f)
  have a : e.1.Nonempty ∧ e.2.Nonempty := by
    obtain ⟨U,i⟩ := t.2.1
    exact ⟨l B t.1,biUnion_nonempty.mpr ⟨U,i,l U (mem_erase.mp (t.2.2.1 i)).2⟩⟩
  let g := f ∘ Function.invFunOn (fan B F) ↑(C.erase B)
  have r : ∀ A ∈ C.erase B, g (fan B F A) = f A :=
    fun _ i => congrArg f ((m.inj t).leftInvOn_invFunOn i)
  refine ⟨insert e E,(card_insert_le _ _).trans (by omega),?_,g,?_,?_⟩
  · intro y j
    rcases mem_insert.mp j with rfl|h
    · exact a
    exact p _ h
  · intro V i
    rw [t.2.2.2] at i
    obtain ⟨A,j,rfl⟩ := mem_image.mp i
    rw [r _ j]
    exact l _ (mem_erase.mp j).2
  intro U i
  obtain ⟨h,v⟩ := w U (fun _ j => i _ (mem_insert_of_mem j))
  have y : f B ⊆ U ↔ F.biUnion f ⊆ U := i e (mem_insert_self _ _)
  exact ⟨h,(fan_signal t f g r (y.trans biUnion_subset_iff_forall_subset)).mp v⟩

theorem cert.down (z : cert P D k) (s : Step C D) : cert P C k := by
  obtain ⟨E,b,p,g,l,w⟩ := z
  obtain ⟨B,F,t⟩ := s.fans
  let f : Signal n := fun A => if A = B then F.biUnion (g ∘ fan B F) else g (fan B F A)
  have r : ∀ A ∈ C.erase B, g (fan B F A) = f A := by
    intro A i
    simp [f,(mem_erase.mp i).1]
  have y : ∀ A ∈ C.erase B, (g (fan B F A)).Nonempty := by
    intro A i
    exact l _ (t.2.2.2.symm ▸ mem_image_of_mem _ i)
  refine ⟨E,b,p,f,?_,?_⟩
  · intro V i
    by_cases e : V = B
    · obtain ⟨A,a⟩ := t.2.1
      simp only [f,e,ite_true]
      exact biUnion_nonempty.mpr ⟨A,a,y _ (t.2.2.1 a)⟩
    rw [← r _ (mem_erase.mpr ⟨e,i⟩)]
    exact y _ (mem_erase.mpr ⟨e,i⟩)
  intro U i
  obtain ⟨h,v⟩ := w U i
  refine ⟨h,(fan_signal t f g r ?_).mpr v⟩
  have d : f B = F.biUnion (g ∘ fan B F) := by simp [f]
  rw [d,biUnion_subset_iff_forall_subset]
  exact forall_congr' fun A => forall_congr' fun a =>
    by simp only [Function.comp_apply,r A (t.2.2.1 a)]

theorem cert.witness (z : cert P C k) (m : partition C) :
    ∃ D : Cover n, packed D ∧ n ≤ D.card + k ∧ ∀ U ∈ D, uniform P U ∧ uniform C U := by
  obtain ⟨E,b,p,f,l,w⟩ := z
  obtain ⟨D,d,t,h⟩ := test_bound E p _ (start_proper n).1
  rw [start_card] at t
  exact ⟨D,d,by omega,fun U i => ⟨(w U (h _ i).2).1,((w U (h _ i).2).2.uniform m)⟩⟩

end RankedDistance
