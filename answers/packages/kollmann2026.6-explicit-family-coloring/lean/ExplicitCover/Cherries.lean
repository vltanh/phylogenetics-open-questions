module

public import ExplicitCover.Directions

set_option autoImplicit false

@[expose] public section

namespace ExplicitCover
open ExplicitCover.Tree Finset

variable {T U V W : Tree} {p q : Pick} {A X Y : Finset ℕ} {x y z : ℕ}
    {S L R : List Pick} {b d : Bool}

abbrev Profile := List (Position × Bool)

def glue (d m : Bool) (l r : Profile) : Profile :=
  (if m then [([],d)] else []) ++ (l.map (tag [false]) ++ r.map (tag [true]))

lemma tag_at (p : Position) (a b s : Bool) (l : Profile) :
    (a::p,s) ∈ l.map (tag [b]) ↔ a = b ∧ (p,s) ∈ l := by
  constructor
  · intro h
    obtain ⟨⟨t,d⟩,m,e⟩ := List.mem_map.mp h
    simp [tag] at e
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := e
    exact ⟨rfl,m⟩
  rintro ⟨rfl,k⟩
  exact List.mem_map.mpr ⟨_,k,rfl⟩

lemma tag_nil (b s : Bool) (l : Profile) : ([],s) ∉ l.map (tag [b]) := by
  intro h
  obtain ⟨⟨t,d⟩,_,e⟩ := List.mem_map.mp h
  simp [tag] at e

lemma glue_at (p : Position) (d m s a : Bool) (l r : Profile) :
    (a::p,s) ∈ glue d m l r ↔ (p,s) ∈ if a then r else l := by
  cases m <;> cases a <;> simp [glue,tag_at]

lemma glue_nil (d m s : Bool) (l r : Profile) :
    ([],s) ∈ glue d m l r ↔ m = true ∧ s = d := by
  cases m <;> simp [glue,tag_nil]

lemma glue_rule (d a b : Bool) (l r u v : Profile) :
    Opposed (glue d a l r) (glue d b u v) ↔ Opposed l u ∨ Opposed r v := by
  constructor
  · rintro ⟨_|⟨x,p⟩,s,h,k⟩
    · rw [glue_nil] at h k
      cases s <;> grind
    rw [glue_at] at h k
    cases x
    · exact .inl ⟨p,s,h,k⟩
    exact .inr ⟨p,s,h,k⟩
  rintro (⟨p,s,h,k⟩|⟨p,s,h,k⟩)
  · exact ⟨false::p,s,(glue_at ..).mpr h,(glue_at ..).mpr k⟩
  exact ⟨true::p,s,(glue_at ..).mpr h,(glue_at ..).mpr k⟩

abbrev EmptyAt (U : Tree) (A : Finset ℕ) := U.leaves ∩ A = ∅

def localReq (U : Tree) (A : Finset ℕ) : Profile :=
  if EmptyAt U A then [] else U.profile A true

def nextMode (U : Tree) (A : Finset ℕ) (b : Bool) : Bool :=
  if EmptyAt U A then b else true

lemma fork_right_profile (e : ¬EmptyAt V A) (U : Tree) (b : Bool) :
    (fork U V).profile A b = glue true (if EmptyAt U A then b else false)
      (localReq U A) (V.profile A (nextMode U A b)) := by
  rw [profile,profileFrom]
  by_cases f : EmptyAt U A
  · rw [ite_eq_left f, profile_shift]
    simp [glue,localReq,nextMode,EmptyAt] at f ⊢
    simp [f]
  rw [ite_eq_right f,ite_eq_right e,profile_shift,profile_shift]
  simp [glue,localReq,nextMode,f]

lemma fork_left_profile (e : ¬EmptyAt U A) (V : Tree) (b : Bool) :
    (fork U V).profile A b = glue false (if EmptyAt V A then b else false)
      (U.profile A (nextMode V A b)) (localReq V A) := by
  rw [profile,profileFrom,ite_eq_right e]
  by_cases f : EmptyAt V A
  · rw [ite_eq_left f, profile_shift]
    simp [glue,localReq,nextMode,EmptyAt] at f ⊢
    simp [f]
  rw [ite_eq_right f,profile_shift,profile_shift]
  simp [glue,localReq,nextMode,f]

lemma occupied (x : ℕ) (a : x ∈ A) (b : x ∈ T.leaves) : ¬EmptyAt T A :=
  (show (T.leaves ∩ A).Nonempty from ⟨_,mem_inter.mpr ⟨b,a⟩⟩).ne_empty

def bitCherry (x y : ℕ) := fork (tip x) (tip y)

def opposite (x y : ℕ) (A B : Finset ℕ) :=
  (x ∈ A ∧ y ∉ A ∧ x ∉ B ∧ y ∈ B) ∨ (x ∉ A ∧ y ∈ A ∧ x ∈ B ∧ y ∉ B)

lemma bit_hits {p : Position} {s : Bool} :
    (p,s) ∈ localReq (bitCherry x y) A ↔
      p = [] ∧ ((s = false ∧ x ∈ A ∧ y ∉ A) ∨ (s = true ∧ y ∈ A ∧ x ∉ A)) := by
  have h : EmptyAt (tip x) A ↔ x ∉ A := by simp [EmptyAt,Finset.ext_iff]
  have k : EmptyAt (tip y) A ↔ y ∉ A := by simp [EmptyAt,Finset.ext_iff]
  have e : EmptyAt (bitCherry x y) A ↔ x ∉ A ∧ y ∉ A := by
    unfold EmptyAt bitCherry
    rw [fork_leaves,union_inter_distrib_right,union_eq_empty]
    exact and_congr h k
  unfold EmptyAt at h k
  rw [localReq, if_congr e rfl rfl]
  simp only [bitCherry,profile,profileFrom,h,k]
  by_cases a : x ∈ A <;> by_cases b : y ∈ A <;> simp [a,b]

lemma bit_opposite {B : Finset ℕ} :
    Opposed (localReq (bitCherry x y) A) (localReq (bitCherry x y) B) ↔ opposite x y A B := by
  simp [Opposed,bit_hits,opposite]
  grind

lemma bit_same {B : Finset ℕ} (a : x ∈ A) (b : x ∈ B) (y : ℕ) :
    ¬Opposed ((bitCherry x y).profile A true) ((bitCherry x y).profile B true) := by
  have mem : x ∈ (bitCherry x y).leaves := by simp [bitCherry]
  have h := bit_opposite (x := x) (y := y) (A := A) (B := B)
  rw [localReq,localReq,ite_eq_right (occupied x a mem),ite_eq_right (occupied x b mem)] at h
  simp [h,opposite,a,b]

end ExplicitCover
