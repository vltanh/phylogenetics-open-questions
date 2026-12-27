module

public import ReflectiveLevel.Circuit
public import ReflectiveLevel.Scaffold
public import ReflectiveLevel.Signals

set_option autoImplicit false

@[expose] public section

namespace ReflectiveLevel.Hard

open Finset Relation

open Sum

variable {V D X Y Z W : Type} {n b k : ℕ} {G : D → Bool → V}
    {U : Profile (Block V)} {d : V} {T : Profile (Label V D n)}
variable {J : Type} {F : J → Label V D n → Slot V n}
  {m y r : Mob V D} {x z : Fixed V n} {i j l : Label V D n}

lemma Wide.swap {i j k : X} {A : Profile X} (w : WellFormed A) (h : Wide A i j k) :
    Wide A j i k := by
  rcases h with ⟨rfl,c⟩|h
  · exact .inl ⟨rfl,c⟩
  exact .inr ((w.1 _ _ _).mp h)

lemma branch {A : Profile X} {a b c : Bool × X} (same : a.1 = b.1) (diff : a.1 ≠ c.1) :
    Wide (split A) a b c := by
  by_cases eq : a = b
  · exact .inl ⟨eq,fun h => diff (congrArg Prod.fst h)⟩
  have t : b.1 ≠ c.1 := fun h => diff (same.trans h)
  exact .inr ⟨⟨eq,fun h => diff (congrArg Prod.fst h),fun h => t (congrArg Prod.fst h)⟩,
    by rw [ite_eq_right (fun p => diff p.2)]; exact .inl same⟩

lemma deeper {A : Profile X} {a b c : Bool × X} (same : a.1 = b.1) (all : a.1 = c.1)
    (w : ∀ i j k, A i j k → DistinctTriple i j k) (h : Wide A a.2 b.2 c.2) : Wide (split A) a b c := by
  rcases h with ⟨r,n⟩|h
  · exact .inl ⟨Prod.ext same r,fun t => n (congrArg Prod.snd t)⟩
  have d := w _ _ _ h
  exact .inr ⟨⟨fun e => d.1 (congrArg Prod.snd e),fun e => d.2.1 (congrArg Prod.snd e),
    fun e => d.2.2 (congrArg Prod.snd e)⟩,by rw [ite_eq_left ⟨same,all⟩];exact h⟩

lemma by_side {a b c : Slot V n} (p : a.1 = b.1) (q : a.1 = c.1)
    (s : a.2.1 = b.2.1) (t : a.2.1 ≠ c.2.1) :
    Wide (skeleton U n) a b c :=
  deeper p q (fun _ _ _ h => h.1) (branch s t)

structure Serves (G : D → Bool → V) (d : V) (U : Profile (Block V))
    (F : J → Label V D n → Slot V n) : Prop where
  fixed_slot : ∀ p t, F p (inl t) = fixed d t
  access : ∀ m z, allowed G m z → ∃ p, F p (inr m) = port d n z
  double : ∀ x y t, x ≠ y → ∃ p, Wide (skeleton U n) (F p (inr x)) (F p (inr y)) (F p (inl t))
  arm : ∀ x y t, x ≠ y → ∃ p, Wide (skeleton U n) (F p (inr x)) (F p (inl t)) (F p (inr y))
  triple : ∀ x y z, x ≠ z → y ≠ z → ∃ p, Wide (skeleton U n) (F p (inr x)) (F p (inr y)) (F p (inr z))

lemma Serves.mask (s : Serves G d U F) (wf : WellFormed (skeleton U n))
    (h : Input G d U n i j l) :
    ∃ p, Wide (skeleton U n) (F p i) (F p j) (F p l) := by
  obtain ⟨dt,q⟩ := h
  have nonempty : Nonempty J := by
    obtain ⟨p,_⟩ := s.access (inl (true,0,d)) _ (.inl rfl)
    exact ⟨p⟩
  rcases i with x|x <;> rcases j with y|y <;> rcases l with z|z
  · obtain ⟨σ,_,a⟩ := q.resolve_left (by simp [crowded])
    exact ⟨Classical.choice nonempty,by rw [s.fixed_slot,s.fixed_slot,s.fixed_slot];exact .inr a⟩
  · obtain ⟨σ,u,a⟩ := q.resolve_left (by simp [crowded])
    obtain ⟨p,r⟩ := s.access _ _ (u z)
    exact ⟨p,by rw [s.fixed_slot,s.fixed_slot,r];exact .inr a⟩
  · obtain ⟨σ,u,a⟩ := q.resolve_left (by simp [crowded])
    obtain ⟨p,r⟩ := s.access _ _ (u y)
    exact ⟨p,by rw [s.fixed_slot,s.fixed_slot,r];exact .inr a⟩
  · obtain ⟨p,r⟩ := s.arm y z x (fun h => dt.2.2 (congrArg inr h))
    exact ⟨p,r.swap wf⟩
  · obtain ⟨σ,u,a⟩ := q.resolve_left (by simp [crowded])
    obtain ⟨p,r⟩ := s.access _ _ (u x)
    exact ⟨p,by rw [s.fixed_slot,s.fixed_slot,r];exact .inr a⟩
  · exact s.arm x z y (fun h => dt.2.1 (congrArg inr h))
  · exact s.double x y z (fun h => dt.1 (congrArg inr h))
  exact s.triple x y z (fun h => dt.2.1 (congrArg inr h)) (fun h => dt.2.2 (congrArg inr h))

lemma by_bundle {a b c : Slot V n} (p : a.1 = b.1) (q : a.1 = c.1)
    (s : a.2.1 = b.2.1) (t : a.2.1 = c.2.1)
    (r : a.2.2.1 = b.2.2.1) (z : a.2.2.1 ≠ c.2.2.1) :
    Wide (skeleton U n) a b c :=
  deeper p q (fun _ _ _ h => h.1) (deeper s t (fun _ _ _ h => h.1) (branch r z))

lemma Serves.top [Fintype V] [Fintype D] (s : Serves G d U F) (tree : ReflectCap U 0)
    (c : Circuit (skeleton U n) F k) : Budget (Input G d U n) k := by
  obtain ⟨W,fi,E,ρ,L,g,cost,a,_⟩ := c.build
  have : Nonempty (Label V D n) := ⟨inr (inl (true,0,d))⟩
  apply budget_of_real g cost
  intro i j l t
  obtain ⟨p,w⟩ := s.mask (show Reflective (skeleton U n) from ⟨_,tree_skeleton tree n⟩).data.2.1 t
  exact ⟨t.1,a _ _ _ _ w⟩

lemma image_collision {σ : Mob V D → Zone V}
    (h : project d σ i = project d σ j) (ne : i ≠ j) : crowded i j l := by
  rcases i with ⟨x,a⟩|m <;> rcases j with ⟨y,b⟩|r
  · have e := anchor_equal.mp h
    exact (ne (congrArg inl (Prod.ext e.1 (Fin.castSucc_injective _ e.2)))).elim
  · exact ((Fin.castSucc_lt_last a).ne (anchor_equal.mp h).2).elim
  · exact ((Fin.castSucc_lt_last b).ne' (anchor_equal.mp h).2).elim
  exact trivial

lemma Serves.exact [Fintype V] [Fintype D] (s : Serves G d U F) (tree : ReflectCap U 0)
    (c : Circuit (skeleton U n) F k)
    (maps : ∀ p, ∃ σ, (∀ m, allowed G m (σ m)) ∧ F p = project d σ) :
    ReflectCap (Input G d U n) k := by
  obtain ⟨W,fi,E,ρ,L,g,cost,a,b⟩ := c.build
  have : Nonempty (Label V D n) := ⟨inr (inl (true,0,d))⟩
  obtain ⟨r,M,bm,cap,_,eq⟩ := realize g (cap_of_mass cost)
  refine ⟨r,M,bm,cap,?_⟩
  rw [eq]
  funext i j l
  apply propext
  constructor
  · rintro ⟨dt,t⟩
    obtain ⟨p,h⟩ := b _ _ _ t
    obtain ⟨σ,ok,e⟩ := maps p
    rw [e] at h
    exact ⟨dt,h.imp (fun x => image_collision x dt.1) (fun x => ⟨σ,ok,x⟩)⟩
  intro t
  obtain ⟨p,w⟩ := s.mask (show Reflective (skeleton U n) from ⟨_,tree_skeleton tree n⟩).data.2.1 t
  exact ⟨t.1,a _ _ _ _ w⟩

end ReflectiveLevel.Hard
