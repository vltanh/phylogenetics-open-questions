module

public import DiscoErrors.Certificate

@[expose] public noncomputable section

namespace DiscoErrors
open DiscoErrors.Tree
variable {A B : Type*} {f : B → A} {x y z w : Tree B} {t u v r : Tree A}
local notation "S" => speciesSet id

/-- An unchanged subtree, allowing independent orders within each copy. -/
inductive Models (f : B → A) : Tree A → Tree B → Prop
  | copy (g : B) : Models f (.leaf (f g)) (.leaf g)
  | dup {t : Tree A} {x y : Tree B} : Models f t x → Models f t y → Models f t (.node x y)
  | spec {u v t : Tree A} {x y : Tree B} : Reorder (.node u v) t → Models f u x → Models f v y → Models f t (.node x y)

lemma NoLoss.models (p : NoLoss f t x) : Models f t x := by
  induction p with
  | copy g => exact .copy g
  | speciation _ _ l r => exact .spec (.rfl _) l r
  | duplication _ _ l r => exact .dup l r

lemma Models.order (p : Models f t x) (h : Reorder x y) : Models f t y := by
  induction p generalizing y with
  | copy g => cases h; exact .copy _
  | dup _ _ l r =>
    cases h with
    | join a b => exact .dup (l a) (r b)
    | swap a b => exact .dup (r b) (l a)
  | spec k _ _ l r =>
    cases h with
    | join a b => exact .spec k (l a) (r b)
    | swap a b => exact .spec ((Reorder.swap (.rfl _) (.rfl _)).trans k) (r b) (l a)

variable [DecidableEq A]

structure Full (t u : Tree A) : Prop extends Good t u where
  covers : S u = S t

lemma Full.order (h : Full t u) (p : Reorder u v) : Full t v :=
  ⟨h.toGood.order p, (p.supp id).symm.trans h.covers⟩

lemma Full.rotate (h : Full t (node (node u v) r)) : Full t (node u (node v r)) :=
  ⟨h.toGood.rotate, by rw [← h.covers]; simp [Finset.union_assoc]⟩

/-- Postorder pruning retains the entire input support in the active component. -/
structure Reduced (f : B → A) (t u : Tree A) (x : Tree B) : Prop where
  shape : Reorder u (mapTree f (process f x).1)
  supp : speciesSet f x = S u
  done : ∀ w ∈ (process f x).2, Good t (mapTree f w)

def Complete (f : B → A) (t : Tree A) (x : Tree B) :=
  ∃ u, Full t u ∧ Reduced f t u x

lemma Reduced.active (p : Reduced f t u x) : speciesSet f (process f x).1 = S u := by
  simpa only [support_map] using (p.shape.supp id).symm

lemma Reduced.order (p : Reduced f t u x) (h : Reorder u v) : Reduced f t v x :=
  ⟨h.symm.trans p.shape, p.supp.trans (h.supp id), p.done⟩

lemma Reduced.join (p : Reduced f t u x) (q : Reduced f t v y)
    (g : Good t (node u v)) : Reduced f t (node u v) (node x y) := by
  have d : Disjoint (speciesSet f x) (speciesSet f y) := by
    rw [p.supp, q.supp]; exact leaf_disjoint g.nd
  refine ⟨?_, by rw [support_node, p.supp, q.supp, support_node], ?_⟩
  · simp only [process, ite_eq_left d, mapTree]
    exact .join p.shape q.shape
  · simp only [process, ite_eq_left d, List.mem_append]
    exact fun w h => h.elim (p.done w) (q.done w)

/-- An overlapping pair with nested supports returns one of the largest children. -/
lemma Reduced.overlap (p : Reduced f t u x) (q : Reduced f t v y) (gu : Good t u)
    (gv : Good t v) (d : ¬Disjoint (S u) (S v)) :
    ((S u).card ≤ (S v).card ∧ S u ⊆ S v → Reduced f t v (node x y)) ∧
    ((S v).card < (S u).card ∧ S v ⊆ S u → Reduced f t u (node x y)) := by
  have h : ¬Disjoint (speciesSet f x) (speciesSet f y) := by rw [p.supp,q.supp]; exact d
  constructor
  · rintro ⟨a,b⟩
    refine ⟨?_, by rw [support_node,p.supp,q.supp,Finset.union_eq_right.mpr b], ?_⟩
    · simpa only [process, ite_eq_right h, p.active, q.active, ite_eq_left a] using q.shape
    · simp only [process, ite_eq_right h, p.active, q.active, ite_eq_left a, List.mem_cons, List.mem_append]
      rintro w (rfl|l|r)
      · exact gu.order p.shape
      · exact p.done _ l
      · exact q.done _ r
  · rintro ⟨a,b⟩
    refine ⟨?_, by rw [support_node,p.supp,q.supp,Finset.union_eq_left.mpr b], ?_⟩
    · simpa only [process, ite_eq_right h, p.active, q.active, ite_eq_right (not_le.mpr a)] using p.shape
    · simp only [process, ite_eq_right h, p.active, q.active, ite_eq_right (not_le.mpr a),
        List.mem_cons, List.mem_append]
      rintro w (rfl|l|r)
      · exact gv.order q.shape
      · exact p.done _ l
      · exact q.done _ r

lemma overlap_of_sub (h : S u ⊆ S v) : ¬Disjoint (S u) (S v) := by
  obtain ⟨i,hi⟩ := support_ne id u
  exact fun d => Finset.disjoint_left.mp d hi (h hi)

lemma Models.reduce (p : Models f u x) (h : Good t u) : Reduced f t u x := by
  induction p with
  | copy g =>
    exact ⟨.leaf _, by simp [speciesSet, leaves], by simp [process]⟩
  | dup _ _ l r =>
    exact ((l h).overlap (r h) h h (overlap_of_sub (Finset.Subset.refl _))).1 ⟨le_rfl,Finset.Subset.refl _⟩
  | spec k _ _ l r =>
    have g := h.order k.symm
    exact ((l g.left).join (r g.right) g).order k

def Together (x y z : Tree B) := z = node x y ∨ z = node y x

lemma Reduced.combine (p : Reduced f t u x) (q : Reduced f t v y)
    (g : Good t (node u v)) (o : Together x y z) : Reduced f t (node u v) z := by
  rcases o with rfl | rfl
  · exact p.join q g
  · exact (q.join p (g.order (.swap (.rfl _) (.rfl _)))).order (.swap (.rfl _) (.rfl _))

lemma Complete.add (p : Reduced f t u x) (gu : Good t u) (q : Complete f t y)
    (o : Together x y z) : Complete f t z := by
  obtain ⟨v,h,b⟩ := q
  have sub : S u ⊆ S v := h.covers.symm ▸ gu.sub
  have le := Finset.card_le_card sub
  rcases o with rfl | rfl
  · exact ⟨v,h,(p.overlap b gu h.toGood (overlap_of_sub sub)).1 ⟨le,sub⟩⟩
  · have alt := b.overlap p h.toGood gu (fun d => overlap_of_sub sub d.symm)
    rcases lt_or_ge (S u).card (S v).card with lt|ge
    · exact ⟨v,h,alt.2 ⟨lt,sub⟩⟩
    · have eq := Finset.eq_of_subset_of_card_le sub ge
      exact ⟨u,⟨gu,eq.trans h.covers⟩,alt.1 ⟨ge,eq.ge⟩⟩

end DiscoErrors
