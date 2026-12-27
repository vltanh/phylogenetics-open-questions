module

public import CuttableEncoding.OpenWord
public import CuttableEncoding.Alignment

set_option autoImplicit false

@[expose] public section

namespace CuttableEncodingProof

open CuttableEncoding

namespace Parse

open Kernel Poles

variable {V W X I : Type} {K : Kernel V I} {J : Kernel W I}
  {P Q : Poles X} {tag : X → I}

def ordered (P : Poles X) (tag : X → I) (i : I) :=
  ∃ a b, tag a = i ∧ tag b = i ∧ P.Compare a b

structure Pointer (P Q : Poles X) (tag : X → I) (i : I) (a b : X) (s : Bool) : Prop where
  first : tag a = i
  last : tag b = i
  chosen : ordered P tag i → P.Compare a b
  compare : P.Trace Q s a b

lemma choose_pointer (h : P.ClosedCards Q K J tag) (all : Function.Surjective tag) (i : I) :
    ∃ a b s, Pointer P Q tag i a b s := by
  have e : ∃ a b, tag a = i ∧ tag b = i ∧ (ordered P tag i → P.Compare a b) := by
    by_cases q : ordered P tag i
    · obtain ⟨a,b,ha,hb,w⟩ := q
      exact ⟨a,b,ha,hb,fun _ => w⟩
    obtain ⟨a,ha⟩ := all i
    exact ⟨a,a,ha,ha,fun f => (q f).elim⟩
  obtain ⟨a,b,ha,hb,hc⟩ := e
  obtain ⟨_,_,_,_,g⟩ := h a b a b
  exact ⟨a,b,_,ha,hb,hc,g a (by simp) b (by simp) (ha.trans hb.symm)⟩

def reindex (J : Kernel W I) (s : I → Bool) : Kernel W I :=
  ⟨J.rest,fun i b => J.pin i (Flip (s i) b)⟩

lemma reindex_regular (s : I → Bool) (h : J.Regular) : (reindex J s).Regular := by
  refine ⟨fun i => ?_,h.2.1,fun x => ?_⟩
  · cases hs : s i <;> simp [reindex,hs,Flip,h.1 i,(h.1 i).symm]
  rcases h.2.2 x with ⟨i,b,rfl⟩|h
  · exact Or.inl ⟨i,Flip (s i) b,by simp [reindex,Probe.flip_flip]⟩
  exact Or.inr h

lemma reindex_whole (J : Kernel W I) (s : I → Bool) : (reindex J s).whole = J.whole := by
  ext u v
  cases u <;> cases v <;> simp [whole,link,reindex]
  all_goals rename_i a b
  all_goals first | cases e : s a | cases e : s b
  all_goals simp [Flip,or_comm]

lemma reindex_place {e : V ⊕ I ≃ W ⊕ I} {r : I → Bool} {i : I} (s : I → Bool)
    (h : K.Place J e r i) :
    K.Place (reindex J s) e (fun j => Flip (s j) (r j)) i := by
  refine ⟨h.1,fun b => ?_⟩
  rw [h.2]
  have eq (u v b : Bool) : Flip u (Flip (Flip u v) b) = Flip v b := by
    cases u <;> cases v <;> cases b <;> rfl
  simp only [reindex,eq]

variable {a b : I → X} {s : I → Bool}

open Classical in
noncomputable def select (a b : I → X) (i j : I) := if i = j then b j else a j

lemma selected (p : ∀ i, Pointer P Q tag i (a i) (b i) (s i)) (i j : I) :
    tag (select a b i j) = j := by
  unfold select
  split
  · exact (p j).last
  exact (p j).first

lemma read_pointers (h : P.ClosedCards Q K J tag)
    (p : ∀ i, Pointer P Q tag i (a i) (b i) (s i)) :
    K.Reads (reindex J s) (ordered P tag) := by
  intro i j k l
  obtain ⟨e,f,eq,pl,query⟩ := h (a i) (select a b i j) (a k) (select a b k l)
  have ok {x : X} {i' : I}
      (hx : x = a i ∨ x = select a b i j ∨ x = a k ∨ x = select a b k l)
      (ex : tag x = i') : K.Place (reindex J s) e (fun t => Flip (s t) (f t)) i' :=
    ex ▸ reindex_place s (pl x hx)
  have sign (t : I)
      (ht : a t = a i ∨ a t = select a b i j ∨ a t = a k ∨ a t = select a b k l)
      (ht' : b t = a i ∨ b t = select a b i j ∨ b t = a k ∨ b t = select a b k l)
      (ho : ordered P tag t) : Flip (s t) (f t) = false := by
    have v := p t
    have m := query (a t) ht (b t) ht' (v.first.trans v.last.symm)
    rw [v.first] at m
    rw [unique (v.chosen ho) v.compare m]
    simp [Flip]
  refine ⟨e,_,by rw [reindex_whole];exact eq,ok (by left; rfl) (p i).first,
    ok (by right; left;rfl) (selected p i j),ok (by simp) (p k).first,
    ok (by simp) (selected p k l),?_,?_⟩
  · rintro rfl ho
    exact sign i (by simp) (by simp [select]) ho
  rintro rfl ho
  exact sign k (by simp) (by simp [select]) ho

lemma complete_trace (h : P.ClosedCards Q K J tag)
    (p : ∀ i, Pointer P Q tag i (a i) (b i) (s i))
    {f : I → Bool} (fixed : ∀ i, ordered P tag i → f i = false)
    (x y : X) (same : tag x = tag y) : P.Trace Q (Flip (s (tag x)) (f (tag x))) x y := by
  obtain ⟨_,r,_,_,g⟩ := h x y (a (tag x)) (b (tag x))
  have tr := g x (by simp) y (by simp) same
  by_cases cmp : P.Compare x y
  · have high : ordered P tag (tag x) := ⟨x,y,rfl,same.symm,cmp⟩
    have v := p (tag x)
    have q := g (a (tag x)) (by simp) (b (tag x)) (by simp) (v.first.trans v.last.symm)
    rw [v.first] at q
    rw [fixed _ high,unique (v.chosen high) v.compare q]
    simpa [Flip] using tr
  exact any cmp tr _

end Parse

open Parse in
theorem decorated_kernel_encoding {V W I X : Type} [Fintype V] [Fintype W] [Fintype I]
    (K : Kernel V I) (J : Kernel W I) (P Q : Poles X) (tag : X → I)
    (cover : Function.Surjective tag) (p : K.Regular) (q : J.Regular)
    (h : P.ClosedCards Q K J tag) : P.Joined Q K J tag := by
  choose a b s ref using choose_pointer h cover
  obtain ⟨e,f,he,matchPins,hf⟩ := kernel_alignment K (reindex J s) (ordered P tag) p
    (reindex_regular s q) (read_pointers h ref)
  refine ⟨e,fun i => Kernel.Flip (s i) (f i),he,?_,complete_trace h ref hf⟩
  intro i x
  rw [matchPins]
  have eq (a b c : Bool) : Kernel.Flip a (Kernel.Flip b c) =
      Kernel.Flip (Kernel.Flip a b) c := by cases a <;> cases b <;> cases c <;> rfl
  simp [reindex,eq]

end CuttableEncodingProof
