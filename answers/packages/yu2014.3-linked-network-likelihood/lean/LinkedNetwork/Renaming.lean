module

public import LinkedNetwork.Records
public import LinkedNetwork.Lineages

set_option autoImplicit false

@[expose] public section

namespace LinkedNetwork
noncomputable section
open Finset
open scoped Classical

variable {n b : ℕ} {S T : State n}

lemma agree.same (h : agree S T) (i j : Fin n) : LinkedNetwork.same S i j ↔ LinkedNetwork.same T i j :=
  and_congr (h.2.2.2 j i) (by rw [h.1])

lemma agree.leader (h : agree S T) (i : Fin n) : LinkedNetwork.leader S i ↔ LinkedNetwork.leader T i := by
  simp only [LinkedNetwork.leader, h.same]

lemma agree.anchor (h : agree S T) (D : Scheme n b) (i : Fin n) :
    LinkedNetwork.anchor D S i ↔ LinkedNetwork.anchor D T i := by
  simp only [LinkedNetwork.anchor,segment,h.same]

lemma agree.merge (h : agree S T) (i j : Fin n) : agree (fuse S i j) (fuse T i j) := by
  refine ⟨h.1,h.2.1,h.2.2.1,fun a c => ?_⟩
  by_cases x : LinkedNetwork.same S j a <;> by_cases y : LinkedNetwork.same S j c
  all_goals
    simp only [fuse,← h.same,x,y,ite_true,ite_false,h.2.2.2]

lemma agree.recombine (h : agree S T) (D : Scheme n b) (i : Fin n) (g : Fin b) :
    agree (cut D S i g) (cut D T i g) := by
  refine ⟨h.1,h.2.1,h.2.2.1,fun a c => ?_⟩
  by_cases x : LinkedNetwork.same S i a ∧ g.castSucc < D.pos a <;>
    by_cases y : LinkedNetwork.same S i c ∧ g.castSucc < D.pos c
  all_goals
    simp [cut,← h.same,x,y,h.2.2.2,fresh_disjoint]
  exact iff_of_false (fresh_disjoint S _).symm (fresh_disjoint T _).symm

lemma agree.reset (h : agree S T) (D : Scheme n b) (i : Fin n) (a : Letter) :
    agree (fill D S i a) (fill D T i a) := by
  refine ⟨h.1,?_,?_,h.2.2.2⟩
  · funext j
    have q : segment D S i j ↔ segment D T i j := by simp [segment,h.same]
    by_cases u : segment D T i j <;> simp [fill,q,u,h.2.1]
  · funext j
    have q : segment D S i j ↔ segment D T i j := by simp [segment,h.same]
    by_cases u : segment D T i j <;> simp [fill,q,u,h.2.1,h.2.2.1]

lemma agree.event (h : agree S T) (D : Scheme n b) (f : Place → Prop) (e : Event n b) :
    agree (LinkedNetwork.event D f e S) (LinkedNetwork.event D f e T) := by
  rcases e with _ | (⟨i,j⟩ | (⟨i,g⟩ | ⟨i,a⟩))
  · exact h
  · have z : eligible f S i j ↔ eligible f T i j := by simp only [eligible,h.leader,h.1]
    by_cases v : eligible f T i j
    · simp only [LinkedNetwork.event,z,v,ite_true]
      exact h.merge _ _
    · simp only [LinkedNetwork.event,z,v,ite_false]
      exact h
  · simp only [LinkedNetwork.event,h.leader,h.1]
    split
    · exact h.recombine _ _ _
    · exact h
  · simp only [LinkedNetwork.event,h.anchor,h.1]
    split
    · exact h.reset _ _ _
    · exact h

lemma compact_mem (S : State n) (i : Fin n) : S.family (compact S i) = S.family i :=
  (mem_filter.mp (Finset.min'_mem (univ.filter fun k => S.family k = S.family i) ⟨i,by simp⟩)).2

lemma min_same {A B : Finset (Fin n)} {hA : A.Nonempty} {hB : B.Nonempty} (e : A = B) :
    A.min' hA = B.min' hB := by subst B; rfl

lemma compact_iff (S : State n) (i j : Fin n) :
    compact S i = compact S j ↔ S.family i = S.family j := by
  constructor
  · intro h
    rw [← compact_mem S i, h,compact_mem]
  · intro e
    have a : (univ.filter fun k => S.family k = S.family i) =
        (univ.filter fun k => S.family k = S.family j) := by simp [e]
    exact min_same a

lemma agree.compact (h : agree S T) : LinkedNetwork.compact S = LinkedNetwork.compact T := by
  funext i
  have e : (univ.filter fun k => S.family k = S.family i) =
      (univ.filter fun k => T.family k = T.family i) := by simp only [h.2.2.2]
  exact min_same e

lemma agree.record (h : agree S T) : encode S = encode T := by
  simp only [encode,h.compact,h.2.1,h.2.2.1]

lemma agree_decode (S : State n) : agree S (decode S.place (encode S)) := by
  refine ⟨rfl,rfl,rfl,fun i j => ?_⟩
  change _ ↔ (compact S i).val = (compact S j).val
  rw [← Fin.ext_iff,compact_iff]

end
end LinkedNetwork
