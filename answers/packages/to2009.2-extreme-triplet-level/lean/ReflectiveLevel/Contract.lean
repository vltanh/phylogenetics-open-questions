module

public import ReflectiveLevel.Graft

set_option autoImplicit false

@[expose] public section

namespace ReflectiveLevel

open Finset Relation

variable {V X Y : Type} {E F R S : V → V → Prop} {a b c x y z u v w ρ : V}
    {L : X → V} {T : Profile X} {k r s : ℕ} {N : Network X s}
variable {U : Profile X} {e : Bool} {p q : Prop}

def Covers (e : Bool) (p q : Prop) := (p → q) ∧ (e = true → q → p)
def Fits (e : Bool) (T U : Profile X) := ∀ a b c, Covers e (T a b c) (U a b c)
def Goal (e : Bool) (T : Profile X) (k : ℕ) :=
  ∃ s, ∃ N : Network X s, Binary N ∧ LevelAtMost N k ∧ Fits e T (Displays N)

lemma Covers.self (e : Bool) (p : Prop) : Covers e p p := ⟨id,fun _ => id⟩

lemma Covers.transport {p' q'} (c : Covers e p q) (hp : p' ↔ p) (hq : q' ↔ q) :
    Covers e p' q' :=
  ⟨fun x => hq.mpr (c.1 (hp.mp x)),fun y x => hp.mpr (c.2 y (hq.mp x))⟩

lemma Goal.consistent : Goal false T k ↔ ConsistentCap T k := by
  constructor
  · rintro ⟨s,N,b,c,h⟩
    exact ⟨s,N,b,c,fun i j l => (h i j l).1⟩
  rintro ⟨s,N,b,c,h⟩
  exact ⟨s,N,b,c,fun i j l => ⟨h i j l,by simp⟩⟩

lemma Goal.reflect : Goal true T k ↔ ReflectCap T k := by
  constructor
  · rintro ⟨s,N,b,c,h⟩
    refine ⟨s,N,b,c,?_⟩
    funext i j l
    exact propext ⟨(h i j l).2 rfl,(h i j l).1⟩
  rintro ⟨s,N,b,c,rfl⟩
  exact ⟨s,N,b,c,fun _ _ _ => Covers.self _ _⟩

lemma Goal.pull [Nonempty Y] (h : Goal e T k)
    {f : Y → X} (inj : Function.Injective f) : Goal e (Pull T f) k := by
  obtain ⟨s,N,b,c,t⟩ := h
  obtain ⟨n,M,bm,cm,p⟩ := restriction b c inj
  refine ⟨n,M,bm,cm,?_⟩
  rw [p]
  exact fun _ _ _ => t _ _ _

lemma Goal.of_real [Fintype V] [Nonempty X] (g : Real E ρ L) (c : Cap E k)
    (t : Fits e T (Shown E L)) : Goal e T k := by
  obtain ⟨s,N,b,u,_,p⟩ := realize g c
  exact ⟨s,N,b,u,by rw [p];exact t⟩

lemma Goal.of_reflect (h : ReflectCap T k) : Goal e T k := by
  obtain ⟨s,N,b,c,rfl⟩ := h
  exact ⟨s,N,b,c,fun _ _ _ => Covers.self _ _⟩

lemma goal_congr (h : Goal e T k) (eq : T = U) : Goal e U k := eq ▸ h

variable {f : X → Y} {Q : Profile Y}

def Across (T : Profile X) (Q : Profile Y) (f : X → Y) : Prop :=
  ∀ i j l, DistinctTriple i j l → ¬ (f i = f j ∧ f i = f l) →
    (T i j l ↔ f i = f j ∨ Q (f i) (f j) (f l))

lemma pull_close [Fintype V] (g : Real E ρ L) {i j l : X} (ne : ¬ (i = j ∧ i = l)) :
    (∃ S, Sel E S ∧ Close S (L i) (L j) (L l)) ↔ i = j ∨ Shown E L i j l := by
  constructor
  · rintro ⟨S,s,u,a,b,c⟩
    by_cases ij : i = j
    · exact .inl ij
    exact .inr ⟨⟨ij,fun z => c (z ▸ a),fun z => c (z ▸ b)⟩,S,s,u,a,b,c⟩
  rintro (rfl|t)
  · obtain ⟨S,s⟩ := exists_sel E
    exact ⟨S,s,_,.refl,.refl,fun p => g.incomparable (fun z => ne ⟨rfl,z⟩) (path_sub s.sub p)⟩
  exact t.2

lemma Across.ports [Fintype V] {M : Y → V} (g : Real E ρ M) (cross : Across T Q f)
    (fit : Fits e Q (Shown E M)) {i j l} (dt : DistinctTriple i j l)
    (diff : ¬ (f i = f j ∧ f i = f l)) :
    Covers e (T i j l) (Shown E (M ∘ f) i j l) := by
  have eq : Shown E (M ∘ f) i j l ↔ f i = f j ∨ Shown E M (f i) (f j) (f l) :=
    (and_iff_right dt).trans (pull_close g diff)
  have h := fit (f i) (f j) (f l)
  exact Covers.transport ⟨Or.imp_right h.1,fun b => Or.imp_right (h.2 b)⟩
    (cross _ _ _ dt diff) eq

end ReflectiveLevel
