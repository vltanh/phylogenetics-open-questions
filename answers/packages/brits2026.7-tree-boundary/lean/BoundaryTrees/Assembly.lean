module

public import BoundaryTrees.Replace

set_option autoImplicit false

@[expose] public section

namespace BoundaryTrees
noncomputable section
open Finset

variable {X : Type} [Fintype X] [DecidableEq X] {C C' : Cycle X} {D : Law}
variable {b : CycleData C} {x y z w o : X} {i j : Fin C.n} {I : Finset (Fin C.n)}
variable {H : Layout X o} {c : H.Data} {a : Finset X → Spectrum} {g h : X → Character}
variable {p q r t : Character} {s : Finset X}

variable {k : H.Choice}

lemma normalized_product {Y : Type} (I : Finset Y) (f : Y → Spectrum)
    (z : ∀ i ∈ I, positiveNormalized (f i)) :
    positiveNormalized (fun h => ∏ i ∈ I, f i h) :=
  ⟨prod_eq_one fun i hi => (z i hi).1,fun _ => prod_pos (fun i hi => (z i hi).2 _)⟩

/-- `prop:assemble` The joint spectrum on each resulting split is the product
of the surviving edge and connector contributions there. -/
theorem Proof.assembly {X : Type} [Fintype X] [DecidableEq X] {o : X}
    (H : Layout X o) (D : Law) (c : H.Data) (a : Finset X → Spectrum)
    (h : H.legal D c a) (k : H.Choice) (m : ∀ i, (c i).reduced (k i)) :
    ∃ T : TreeSplits X o, trimmed T.sides (H.joined c a k) ∧
      H.signal c a = extend one T.sides (H.joined c a k) := by
  obtain ⟨T,n,v⟩ := H.refine k
  have t (i) := CycleData.reduced.insert_trimmed (T := T) (h.2 i) (m i) (v i).1 (v i).2
    (n (H.hubs i))
  have e (i) := CycleData.reduced.inserted (T := T) (h.2 i) (m i) (v i).1 (v i).2 (n (H.hubs i))
  have f := h.1.trimmed H.base.nonempty
  refine ⟨T,⟨T.nonempty,fun s y => ?_,fun s => normalized_mul (f.2.2 s)
    (normalized_product _ (fun i => (c i).insert o (k i) s) (fun i _ => (t i).2.2 s))⟩,?_⟩
  · funext x
    have z : s ∉ H.base.sides := fun g => y (n g)
    simp [Layout.joined,f.2.1 _ z,fun i => (t i).2.1 _ y,identity]
  funext g
  have q : ∏ s ∈ H.base.sides, factor s (a s) g = ∏ s ∈ T.sides, factor s (a s) g := by
    refine prod_subset n (fun s _ z => ?_)
    rw [f.2.1 _ z];rfl
  rw [Layout.signal,extend,extend,one,one_mul,one_mul,q]
  simp only [← e,factor,Layout.joined,prod_mul_distrib]
  rw [prod_comm (s := T.sides) (t := univ)]

lemma forced_tree {S T : TreeSplits X o} {f g : Finset X → Spectrum} (u : trimmed S.sides f)
    (v : trimmed T.sides g) (e : extend one S.sides f = extend one T.sides g) : f = g := by
  funext s
  by_cases m : s.Nonempty
  · rw [← split_one_ext u m,← split_one_ext v m,e]
  rw [u.2.1 _ (fun b => m (S.nonempty _ b)),v.2.1 _ (fun b => m (T.nonempty _ b))]

lemma Layout.legal.forced {T : TreeSplits X o} (h : H.legal D c a) (m : ∀ i, (c i).reduced (k i))
    {Q : Law} (t : H.signal c a ∈ Q.slice T.sides one) : Q.channels T.sides (H.joined c a k) := by
  obtain ⟨S,p,e⟩ := Proof.assembly _ _ _ _ h k m
  obtain ⟨g,n,w⟩ := t
  rw [forced_tree (S := S) (T := T) p (n.trimmed T.nonempty) (e.symm.trans w)]
  exact n

/-- `thm:specified` A cycle test followed by split-wise tests on a specified tree,
with arbitrary target law. -/
theorem Proof.specified {X : Type} [Fintype X] [DecidableEq X] {o : X}
    (H : Layout X o) (D Q : Law) (c : H.Data) (a : Finset X → Spectrum)
    (h : H.legal D c a) (T : TreeSplits X o) :
    H.signal c a ∈ Q.slice T.sides one ↔ ∃ k : H.Choice, (∀ i, (c i).reduced (k i)) ∧
    Q.channels T.sides (H.joined c a k) := by
  constructor
  · intro m
    obtain ⟨k,f⟩ := Proof.reduces H D Q c a h ⟨T,m⟩
    exact ⟨k,f,h.forced f m⟩
  rintro ⟨k,f,n⟩
  obtain ⟨S,p,e⟩ := Proof.assembly _ _ _ _ h k f
  refine ⟨_,n,e.trans ?_⟩
  funext g
  rw [extend,extend]
  have l (C : TreeSplits X o) (u : trimmed C.sides (H.joined c a k)) :
      ∏ s ∈ C.sides, factor s (H.joined c a k s) g = ∏ s, factor s (H.joined c a k s) g := by
    refine prod_subset (subset_univ _) (fun s _ z => ?_)
    rw [u.2.1 _ z];rfl
  rw [l S p,l T (n.trimmed T.nonempty)]

/-- `thm:criterion` The cycle test for existence of any boundary tree. -/
theorem Proof.criterion {X : Type} [Fintype X] [DecidableEq X] {o : X}
    (H : Layout X o) (D Q : Law) (z : Q.strict = false) (c : H.Data) (a : Finset X → Spectrum)
    (h : H.legal D c a) :
    singleTree o Q (H.signal c a) ↔ ∃ k : H.Choice, (∀ i, (c i).reduced (k i)) ∧
    ∀ s, Q.accepts (H.joined c a k s) := by
  constructor
  · rintro ⟨T,v⟩
    obtain ⟨k,f,n⟩ := (Proof.specified H D Q c a h T).mp v
    refine ⟨k,f,fun s => ?_⟩
    by_cases m : s ∈ T.sides
    · exact (n s).in m
    rw [(n s).out m]
    exact Law.accept_id z
  rintro ⟨k,f,n⟩
  obtain ⟨T,p,e⟩ := Proof.assembly _ _ _ _ h k f
  refine ⟨T,H.joined c a k,fun s => ?_,e⟩
  unfold Law.admits
  split
  · exact n s
  next y => exact p.2.1 _ y

end
end BoundaryTrees
