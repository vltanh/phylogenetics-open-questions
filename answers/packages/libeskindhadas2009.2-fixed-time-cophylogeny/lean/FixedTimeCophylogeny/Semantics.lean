import FixedTimeCophylogeny.Graph
namespace FixedTimeCophylogeny

/-- Local source rule for degree at most two.  Tips are fixed separately.
    For an interior event, at least one child must stay; every other child
    must admit a contemporaneous landing edge from which it can descend. -/
def eventValid (m t : ℕ) (parent : HostEdge) (children : List HostEdge) : Prop :=
  if children = [] then True else
  if t = hTime m (hTarget parent) then
    match children with
    | [a,b] => fork parent a b
    | [a] => ∃ f : HostEdge, hSource f = hTarget parent ∧ through f a
    | _ => False
  else
    (∃ c ∈ children, stays parent c) ∧
    (∀ c ∈ children, stays parent c ∨
      ∃ landing : HostEdge, live m t landing ∧ stays landing c)

def generalFeasible {n m : ℕ} (I : Incidence n m) (hm : 2 ≤ m)
    (A : Assignment n m) : Prop :=
  timed A ∧ ∀ v : ParasiteNode n m,
    eventValid m (pTime v) (position A v)
      ((pChildren I hm v).map (position A))

theorem duplicate_single (m t : ℕ) (p c : HostEdge)
    (h : t ≠ hTime m (hTarget p)) : eventValid m t p [c] ↔ stays p c := by
  simp only [eventValid,List.cons_ne_nil,if_false,if_neg h]
  constructor
  · rintro ⟨⟨d,hd,hs⟩,_⟩
    simp only [List.mem_singleton] at hd
    subst d
    exact hs
  · intro hs
    refine ⟨⟨c,by simp,hs⟩,?_⟩
    intro d hd
    simp only [List.mem_singleton] at hd
    subst d
    exact Or.inl hs

theorem duplicate_pair_stays (m t : ℕ) (p a b : HostEdge)
    (h : t ≠ hTime m (hTarget p)) (ha : stays p a) (hb : stays p b) :
    eventValid m t p [a,b] := by
  simp only [eventValid,List.cons_ne_nil,if_false,if_neg h]
  constructor
  · exact ⟨a,by simp,ha⟩
  · intro c hc
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl | rfl
    · exact Or.inl ha
    · exact Or.inl hb

theorem codivergence_pair (m t : ℕ) (p a b : HostEdge)
    (h : t = hTime m (hTarget p)) : eventValid m t p [a,b] ↔ fork p a b := by
  simp [eventValid,h]

theorem stem_interior (m : ℕ) (i : Fin (m-1)) :
    i.val+2 ≠ hTime m (hTarget 0) := by
  have := i.isLt
  simp [hTime,hTarget]
  omega

theorem pair_endpoint (m : ℕ) (k : Color) :
    m+3 = hTime m (hTarget (pairEdge k)) := by
  fin_cases k <;> rfl

theorem merger_interior (m : ℕ) (j c : Fin 3) :
    m+5+j.val ≠ hTime m (hTarget (colorEdge c)) := by
  have := j.isLt
  fin_cases c <;> simp [colorEdge,hTarget,hTime] <;> omega

theorem general_stem_event {n m : ℕ} (I : Incidence n m) (hm : 2 ≤ m)
    (A : Assignment n m) (ha : allowed A) (i : Fin (m-1)) :
    eventValid m (pTime (n := n) (stemNode i)) (position A (stemNode i))
      ((pChildren I hm (stemNode i)).map (position A)) := by
  simp only [pTime,position,pChildren,List.map_cons,List.map_nil,ha.1 i]
  apply duplicate_pair_stays
  · exact stem_interior m i
  · exact stem_stays _
  · exact stem_stays _

theorem general_test_event {n m : ℕ} (I : Incidence n m) (hm : 2 ≤ m)
    (A : Assignment n m) (ha : allowed A) (e : Fin m) :
    eventValid m (pTime (n := n) (testNode e)) (position A (testNode e))
      ((pChildren I hm (testNode e)).map (position A)) ↔
    fork (A.test e) (A.merge (endpoint I e 0) (portMerge I e 0))
      (A.merge (endpoint I e 1) (portMerge I e 1)) := by
  obtain ⟨k,hk⟩ := ha.2.1 e
  simp only [pTime,position,pChildren,List.map_cons,List.map_nil]
  exact codivergence_pair _ _ _ _ _ (by rw [hk]; exact pair_endpoint m k)

theorem general_merger_event {n m : ℕ} (I : Incidence n m) (hm : 2 ≤ m)
    (A : Assignment n m) (ha : allowed A) (v : Fin n) (j : Fin 3) :
    eventValid m (pTime (m := m) (mergeNode v j)) (position A (mergeNode v j))
      ((pChildren I hm (mergeNode v j)).map (position A)) ↔
    ![stays (A.merge v 0) (A.merge v 1),
      stays (A.merge v 1) (A.merge v 2),
      stays (A.merge v 2) (A.tip v)] j := by
  obtain ⟨c,hc⟩ := ha.2.2.1 v j
  have hi : m+5+j.val ≠ hTime m (hTarget (A.merge v j)) := by
    rw [hc]; exact merger_interior m j c
  fin_cases j <;> simpa [pTime,position,pChildren] using duplicate_single _ _ _ _ hi

theorem event_semantics_specialization {n m : ℕ} (I : Incidence n m) (hm : 2 ≤ m)
    (A : Assignment n m) : generalFeasible I hm A ↔ feasible I hm A := by
  constructor
  · rintro ⟨ht,hg⟩
    have ha := (timed_iff_allowed hm A).1 ht
    refine ⟨ht,?_,?_,?_⟩
    · intro i
      exact Or.inl (by simpa [ha.1 i] using stem_stays (firstChild A i))
    · intro e
      exact (general_test_event I hm A ha e).1 (hg (testNode e))
    · intro v
      exact ⟨(general_merger_event I hm A ha v 0).1 (hg (mergeNode v 0)),
        (general_merger_event I hm A ha v 1).1 (hg (mergeNode v 1)),
        (general_merger_event I hm A ha v 2).1 (hg (mergeNode v 2))⟩
  · intro h
    have ha := (timed_iff_allowed hm A).1 h.1
    refine ⟨h.1,?_⟩
    intro v
    rcases v with i | e | ⟨v,j⟩ | v
    · exact general_stem_event I hm A ha i
    · exact (general_test_event I hm A ha e).2 (h.2.2.1 e)
    · apply (general_merger_event I hm A ha v j).2
      fin_cases j
      · exact (h.2.2.2 v).1
      · exact (h.2.2.2 v).2.1
      · exact (h.2.2.2 v).2.2
    · simp [pTime,position,pChildren,eventValid]

theorem source_feasibility_iff_coloring {n m : ℕ} (I : Incidence n m) (hm : 2 ≤ m) :
    (∃ A, generalFeasible I hm A) ↔ ∃ c, proper I c := by
  simp_rw [event_semantics_specialization I hm]
  exact feasibility_iff_coloring I hm

theorem source_association_map_bijection {n m : ℕ} (I : Incidence n m) (hm : 2 ≤ m) :
    Nonempty ({c : Fin n → Color // proper I c} ≃
      {A : Assignment n m // generalFeasible I hm A}) := by
  refine ⟨{
    toFun := fun c => ⟨encode I c.val,
      (event_semantics_specialization I hm _).2 (encode_feasible I hm c.val c.property)⟩
    invFun := fun A => ⟨decode A.val,
      decode_proper ((event_semantics_specialization I hm _).1 A.property)⟩
    left_inv := ?_
    right_inv := ?_ }⟩
  · intro c; apply Subtype.ext; exact decode_encode I c.val
  · intro A; apply Subtype.ext
    exact encode_decode ((event_semantics_specialization I hm _).1 A.property)

end FixedTimeCophylogeny
