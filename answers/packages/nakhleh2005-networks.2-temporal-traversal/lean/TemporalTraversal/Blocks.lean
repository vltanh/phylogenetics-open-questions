module

public import TemporalTraversal.Profile
public import TemporalTraversal.BlockDefs

set_option autoImplicit false

@[expose] public section

namespace TemporalTraversal
open Finset Relation


variable {X : Type} [DecidableEq X] {A B S T U V : Family X}
    {d j : Block X} {u v : Cluster X} {x : X}
    {allow : Block X → Prop} {key : Block X → ℕ} {ds es : List (Block X)}
    {limit k m n : ℕ}

def Tracked (S A : Family X) := ∀ u ∈ S, ∃ v ∈ A, u ⊆ v

lemma Block.base (h : d.inputs ⊆ A) : d.pivot ∈ A :=
  h (by simp [Block.inputs])

lemma Block.kept (d : Block X) (x : Cluster X) : x ⊆ d.lift x := by
  unfold Block.lift; split
  · exact subset_union_left
  exact Subset.refl _

lemma Block.remains (d : Block X) (r : d.inputs ⊆ A) (g : Tag x u A)
    (i : u ∈ A.erase d.pivot) (j : v ∈ A.erase d.pivot) (m : x ∈ d.lift v) : v = u := by
  have h := (mem_erase.mp j).2
  have q : x ∉ d.pivot := fun p => (mem_erase.mp i).1 (g.2.2 _ (Block.base r) p).symm
  unfold Block.lift at m
  split at m
  · exact g.2.2 v h ((mem_union.mp m).resolve_right q)
  exact g.2.2 v h m

lemma block_state (p : Private A) (r : d.inputs ⊆ A) :
    Private (d.fire A) ∧ A.card = (d.fire A).card + 1 := by
  constructor
  · intro b h
    obtain ⟨u,i,rfl⟩ := mem_image.mp h
    obtain ⟨x,hx,q⟩ := p _ (mem_erase.mp i).2
    refine ⟨x,d.kept _ hx,?_⟩
    intro c m e
    obtain ⟨v,j,rfl⟩ := mem_image.mp m
    exact congrArg d.lift (d.remains r ⟨(mem_erase.mp i).2,hx,q⟩ i j e)
  have inj : Set.InjOn d.lift ↑(A.erase d.pivot) := by
    intro u i v j eq
    obtain ⟨x,hx,q⟩ := p _ (mem_erase.mp i).2
    have f : x ∈ d.lift v := eq ▸ d.kept u hx
    exact (d.remains r ⟨(mem_erase.mp i).2,hx,q⟩ i j f).symm
  have pos := card_pos.mpr (show A.Nonempty from ⟨_,Block.base r⟩)
  rw [Block.fire,card_image_iff.mpr inj,card_erase_of_mem (Block.base r)]
  omega

lemma block_trace (p : Private A) (tr : Tracked S A) (g : d.Proper) (r : d.inputs ⊆ A) :
    Tracked (S ∪ A) (d.fire A) ∧ ∃ y ∈ d.fire A, y ∉ S ∪ A := by
  obtain ⟨a,ma⟩ := g.1
  have i : a ∈ A := r (by simp [Block.inputs,ma])
  have ne : a ≠ d.pivot := fun e => g.2 (e ▸ ma)
  have f : d.lift a ∈ d.fire A := mem_image_of_mem _ (mem_erase.mpr ⟨ne,i⟩)
  have u : Tracked (S ∪ A) A := by
    intro b h
    rcases mem_union.mp h with k | k
    · exact tr b k
    exact ⟨b,k,Subset.refl _⟩
  have eq : d.lift a = a ∪ d.pivot := by simp [Block.lift,ma]
  constructor
  · intro b h
    obtain ⟨v,j,s⟩ := u b h
    by_cases e : v = d.pivot
    · exact ⟨_,f,s.trans (by rw [e,eq];exact subset_union_right)⟩
    exact ⟨_,mem_image_of_mem _ (mem_erase.mpr ⟨e,j⟩),s.trans (d.kept _)⟩
  refine ⟨_,f,fun z => ?_⟩
  obtain ⟨b,j,s⟩ := u _ z
  rw [eq] at s
  exact (minimal p (Subset.refl A)).fuse i (Block.base r) ne b j s

namespace Proof

/-- A block drops width by one, preserves privacy and creates a fresh cluster (`lem:block`). -/
theorem block_progress {X : Type} [DecidableEq X] (A S : Family X) (d : Block X)
    (p : Private A) (tr : ∀ u ∈ S, ∃ v ∈ A, u ⊆ v) (g : d.Proper) (r : d.inputs ⊆ A) :
    Private (d.fire A) ∧ A.card = (d.fire A).card + 1 ∧
    (∀ u ∈ S ∪ A, ∃ v ∈ d.fire A, u ⊆ v) ∧ ∃ v ∈ d.fire A, v ∉ S ∪ A := by
  exact ⟨(block_state p r).1,(block_state p r).2,block_trace p tr g r⟩

end Proof

lemma Schedule.trace (h : Schedule allow key S A ds T B) (p : Private A) (tr : Tracked S A)
    (f : ∃ y ∈ A, y ∉ S) : Private B ∧ Tracked T B ∧ ∃ y ∈ B, y ∉ T := by
  induction h with
  | done => exact ⟨p,tr,f⟩
  | cons _ g r _ _ ih =>
    obtain ⟨v,_,t,x⟩ := Proof.block_progress _ _ _ p tr g r
    exact ih v t x

lemma Schedule.seen (h : Schedule allow key S A ds T B) : S ⊆ T := by
  induction h with
  | done => exact Subset.refl _
  | cons _ _ _ _ _ ih => exact subset_union_left.trans ih

lemma Schedule.attach (h : Schedule allow key S A ds T B)
    (a : allow d) (g : d.Proper) (r : d.inputs ⊆ B) (f : ¬ d.inputs ⊆ T) :
    Schedule allow key S A (ds ++ [d]) (T ∪ B) (d.fire B) := by
  induction h with
  | done => exact .cons a g r (by simp) (.done ..)
  | cons i j l q u ih =>
    refine .cons i j l ?_ (ih r f)
    intro t m n
    rcases List.mem_append.mp m with b|b
    · exact q t b n
    rw [List.mem_singleton.mp b] at n
    exact (f (n.trans (subset_union_right.trans u.seen))).elim

lemma Schedule.identical (h : Schedule allow key S A ds T B)
    (g : Schedule allow key S A es U V) (eq : ds.Perm es) : ds = es := by
  induction h generalizing U V es with
  | done => exact eq.symm.eq_nil.symm
  | @cons d S A T B ds a b r l q ih =>
    cases g with
    | done => exact eq.eq_nil
    | @cons j _ _ _ _ es _ _ t z w =>
      have e : d = j := by
        by_contra ne
        have md := eq.mem_iff.mp (List.mem_cons_self (a:=d) (l:=ds))
        have mj := eq.mem_iff.mpr (List.mem_cons_self (a:=j) (l:=es))
        exact Nat.lt_asymm (l _ ((List.mem_cons.mp mj).resolve_left (Ne.symm ne)) t)
          (z _ ((List.mem_cons.mp md).resolve_left ne) r)
      subst j
      rw [ih w eq.cons_inv]
end TemporalTraversal
