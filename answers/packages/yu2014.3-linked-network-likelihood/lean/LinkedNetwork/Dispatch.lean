module

public import LinkedNetwork.Network
public import LinkedNetwork.Lineages

set_option autoImplicit false

@[expose] public section

namespace LinkedNetwork
noncomputable section
open Finset
open scoped Classical

variable {n b v : ℕ} {S : State n}

lemma separate_merge (hs : separate S) (f : Place → Prop) (i j : Fin n) (h : eligible f S i j) :
    separate (fuse S i j) := by
  intro a c e
  change S.place a = S.place c
  change (if same S j a then S.family i else S.family a) =
    (if same S j c then S.family i else S.family c) at e
  split_ifs at e with m u u
  · exact m.2.trans u.2.symm
  · exact m.2.trans (h.2.2.2.2.trans (hs i c e))
  · exact (hs a i e).trans (h.2.2.2.2.symm.trans u.2.symm)
  · exact hs a c e

lemma separate_cut (hs : separate S) (D : Scheme n b) (i : Fin n) (g : Fin b) :
    separate (cut D S i g) := by
  intro a c e
  change S.place a = S.place c
  simp only [cut] at e
  split_ifs at e with m u u
  · exact m.1.2.trans u.1.2.symm
  · exact (fresh_disjoint S c e.symm).elim
  · exact (fresh_disjoint S a e).elim
  · exact hs a c e

lemma separate_fill (hs : separate S) (D : Scheme n b) (i : Fin n) (a : Letter) :
    separate (fill D S i a) := by
  exact hs

lemma separate_board (hs : separate S) (i : Fin v) (p : Vertex v) (j : Fin n) :
    separate (board i p j S) := by
  unfold board
  split
  · intro a c e
    change S.family a = S.family c at e
    have q : same S j a ↔ same S j c := by simp [same,e,hs a c e]
    by_cases h : same S j a
    · simp only [h,q.mp h,ite_true]
    · simp only [h,mt q.mpr h,ite_false,hs a c e]
  · exact hs

/-- `lem:separate` Each family occupies a single place throughout initialization, routing and proposals. -/
theorem Proof.separation {n b v : ℕ} (N : Network n v) (D : Scheme n b)
    (S : State n) (hs : separate S) :
    separate (start N) ∧
    (∀ a c, separate (relocate a c S)) ∧
    (∀ (i : Fin v) p j, separate (board i p j S)) ∧
    (∀ f e, separate (event D f e S)) := by
  refine ⟨?_, ?_, separate_board hs, ?_⟩
  · intro i j e
    change N.sample i = N.sample j at e
    simp [start,e]
  · intro a c i j e
    simp only [relocate,hs i j e]
  · intro f e
    rcases e with _ | (⟨j,k⟩ | (⟨j,g⟩ | ⟨j,a⟩))
    · exact hs
    · simp only [event]
      split
      · exact separate_merge hs f _ _ ‹_›
      · exact hs
    · simp only [event]
      split
      · exact separate_cut hs D _ _
      · exact hs
    · simp only [event]
      split
      · exact separate_fill hs D _ _
      · exact hs

lemma stable_member {i : Fin v} {p : Vertex v} {j a x : Fin n} (hs : separate S) :
    same (board i p j S) a x ↔ same S a x := by
  have e := separate_board hs i p j
  have f : (board i p j S).family = S.family := by unfold board; split <;> rfl
  constructor
  · intro h
    have t : S.family x = S.family a := by rw [← f]; exact h.1
    exact ⟨t,hs x a t⟩
  · intro h
    have t : (board i p j S).family x = (board i p j S).family a := by rw [f]; exact h.1
    exact ⟨t,e x a t⟩

lemma stable_board {i : Fin v} {p : Vertex v} {j a : Fin n} (hs : separate S) :
    leader (board i p j S) a ↔ leader S a := by
  simp only [leader,stable_member hs]

lemma dispatch {i : Fin v} {σ : Fin n → Vertex v} {j x : Fin n}
    (hσ : ∀ a, i.castSucc < σ a) (A : List (Fin n))
    (hs : separate S) (hj : leader S j) (hx : same S j x) :
    (assign i σ A S).place x =
      if j ∈ A ∧ S.place x = stop i.val then (i.val,(σ j).val) else S.place x := by
  induction A generalizing S with
  | nil => simp [assign]
  | cons a A ih =>
    have hd : ∀ u, i.val ≠ (σ u).val := fun u e => Fin.ne_of_lt (hσ u) (Fin.ext e)
    change (assign i σ A (board i (σ a) a S)).place x = _
    rw [ih (separate_board hs _ _ _) ((stable_board hs).mpr hj) ((stable_member hs).mpr hx)]
    by_cases e : a = j
    · subst a
      by_cases h : S.place j = stop i.val
      · have ne : (i.val,(σ j).val) ≠ stop i.val := fun m => hd j (congrArg Prod.snd m).symm
        simp [board,hj,h,hx,hx.2,ne]
      · simp [board,h,hx.2]
    · have same_place : (board i (σ a) a S).place x = S.place x := by
        unfold board
        split
        · rename_i h
          have z : ¬same S a x := by
            intro m
            exact e (le_antisymm
              (h.1 j ⟨hx.1.symm.trans m.1,hx.2.symm.trans m.2⟩)
              (hj a ⟨m.1.symm.trans hx.1,m.2.symm.trans hx.2⟩))
          simp [z]
        · rfl
      simp [same_place,Ne.symm e]

/-- `lem:dispatch` The lineage representative's parental draw sends every member to the same branch. -/
theorem Proof.dispatch_all {n v : ℕ} (S : State n) (i : Fin v) (σ : Fin n → Vertex v)
    (hσ : ∀ a, i.castSucc < σ a) (hs : separate S) (j x : Fin n)
    (hj : leader S j) (hx : same S j x) :
    (assign i σ (List.ofFn (fun a : Fin n => a)) S).place x =
      if S.place x = stop i.val then (i.val,(σ j).val) else S.place x := by
  rw [dispatch hσ _ hs hj hx]
  simp

end
end LinkedNetwork
