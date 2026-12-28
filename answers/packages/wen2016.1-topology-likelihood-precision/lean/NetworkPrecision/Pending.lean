module

public import NetworkPrecision.Paths

set_option autoImplicit false

@[expose] public section

namespace NetworkPrecision
noncomputable section
open Finset

open MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal

variable {n : ℕ} {X : Type} {N : BinaryNetwork n X} {i v p q w : Vertex n}
variable [Fintype X] [DecidableEq X] {u : Noise n (Fintype.card X)}
  {x y : Lineage X} {xs : Forest X} {b : Reticulation N → Bool}
  {t : Vertex n → Vertex n → ℝ} {st : State n X}
variable {γ : Vertex n → ℝ}

variable {C : Finset X} {a : X} {vs : List (Vertex n)}


def prior (N : BinaryNetwork n X) (b : Reticulation N → Bool)
    (vs : List (Vertex n)) (v : Vertex n) (P : Vertex n → Prop) :=
  ∃ w, w ∉ vs ∧ picked N b w v ∧ P w

structure Waiting (N : BinaryNetwork n X) (b : Reticulation N → Bool)
    (vs : List (Vertex n)) (st : State n X) : Prop where
  valid : ∀ v, solid (st v)
  tips : ∀ v a, pack (st v) a ↔ prior N b vs v (up N b (N.leaf a))
  nodes : ∀ v C, store (st v) C ↔ prior N b vs v (fun w => C ∈ history N b w)

structure Ready (N : BinaryNetwork n X) (b : Reticulation N → Bool)
    (v : Vertex n) (xs : Forest X) : Prop where
  valid : solid xs
  tips : ∀ a, pack xs a ↔ up N b (N.leaf a) v
  nodes : ∀ C, store xs C ↔ C ∈ history N b v

omit [Fintype X] [DecidableEq X] in
lemma pack_append {ys : Forest X} : pack (xs ++ ys) a ↔ pack xs a ∨ pack ys a := by
  simp [pack,List.mem_append,or_and_right,exists_or]

omit [Fintype X] [DecidableEq X] in
lemma store_append {ys : Forest X} : store (xs ++ ys) C ↔ store xs C ∨ store ys C := by
  simp [store,List.mem_append,or_and_right,exists_or]

lemma solid_births (N : BinaryNetwork n X) (v : Vertex n) : solid (births N v) := by
  intro x h
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
  simp [leafLineage]

lemma pack_births (N : BinaryNetwork n X) (v : Vertex n) (a : X) :
    pack (births N v) a ↔ N.leaf a = v := by
  simp [pack,births,leafLineage]

lemma store_births (N : BinaryNetwork n X) (v : Vertex n) (h : store (births N v) C) :
    ∃ a, N.leaf a = v ∧ C = {a} := by
  obtain ⟨x,h,d⟩ := h
  obtain ⟨a,e,rfl⟩ := List.mem_map.mp h
  exact ⟨a,by simpa using e,by simpa [leafLineage] using d⟩

lemma condense (r : Waiting N b vs st) (j : ∀ w, picked N b w v → w ∉ vs)
    (lt : (st v).length ≤ out N v) :
    Ready N b v (con (st v ++ births N v)) := by
  have t : solid (st v ++ births N v) := by
    intro x hx
    exact (List.mem_append.mp hx).elim (r.valid v x) (solid_births N v x)
  have l : (st v ++ births N v).length ≤ 2 := by
    rw [List.length_append];have := births_bound N v;omega
  obtain ⟨_,k,f,g⟩ := con_info t l
  have bp (a : X) : pack (st v ++ births N v) a ↔ up N b (N.leaf a) v := by
    rw [pack_append,pack_births,r.tips]
    constructor
    · rintro (⟨w,_,s,m⟩|e)
      · exact m.tail s
      · subst v; exact .refl
    · intro h
      rcases h.cases_tail with e|⟨w,m,s⟩
      · exact Or.inr e.symm
      · exact Or.inl ⟨w,j w s,s,m⟩
  refine ⟨k,fun a => (f a).trans (bp a),?_⟩
  intro D
  rw [g,store_append,r.nodes]
  have dc : (∀ a, a ∈ D ↔ pack (st v ++ births N v) a) ↔ D = descendants N b v := by
    simp only [bp,Finset.ext_iff,below]
  rw [dc]
  constructor
  · rintro ((⟨w,_,s,m⟩|e)|⟨d,h⟩)
    · exact parent_history s m
    · obtain ⟨a,rfl,rfl⟩ := store_births _ _ e
      have ss : st (N.leaf a) = [] := by
        apply List.length_eq_zero_iff.mp
        rw [(N.tip a).2] at lt
        omega
      apply local_history _ (by simp)
      ext x
      rw [below, ← bp,ss,births_tip]
      simp [pack,leafLineage]
    · exact local_history h d
  · intro h
    by_cases e : D = descendants N b v
    · exact Or.inr ⟨(old.mp h).1,e⟩
    obtain ⟨w,u,d⟩ := before_history h e
    exact Or.inl (Or.inl ⟨w,j w u,u,d⟩)

omit [Fintype X] [DecidableEq X] in
lemma prior_next (P : Vertex n → Prop) (d : v ∉ vs) :
    prior N b vs w P ↔ prior N b (v::vs) w P ∨ picked N b v w ∧ P v := by
  constructor
  · rintro ⟨i,k,e,g⟩
    by_cases h : i = v
    · subst i; exact Or.inr ⟨e,g⟩
    · exact Or.inl ⟨i,by simp [h,k],e,g⟩
  · rintro (⟨i,k,e,g⟩|⟨e,g⟩)
    · exact ⟨i,fun y => k (by simp [y]),e,g⟩
    · exact ⟨v,d,e,g⟩

lemma forward_waiting {st' : State n X} (d : v ∉ vs) (r : Waiting N b (v::vs) st)
    (g : Ready N b v xs)
    (upd : ∀ w, st' w = if picked N b v w then st w ++ xs else st w) :
    Waiting N b vs st' := by
  constructor
  · intro w l
    rw [upd]
    split
    · exact fun h => (List.mem_append.mp h).elim (r.valid w l) (g.valid l)
    · exact r.valid w l
  · intro w a
    rw [upd,prior_next _ d]
    split <;> rename_i h <;> simp [h,pack_append,r.tips,g.tips]
  · intro w C
    rw [upd,prior_next _ d]
    split <;> rename_i h <;> simp [h,store_append,r.nodes,g.nodes]

omit [Fintype X] [DecidableEq X] in
lemma forward_limit {st' : State n X} (r : invariant N (v::vs) st) (l : xs.length ≤ 1)
    (upd : ∀ w, st' w = if picked N b v w then st w ++ xs else st w) :
    invariant N vs st' := by
  intro w
  have t := r w
  rw [owes_cons] at t
  rw [upd]
  split
  · rename_i h
    rw [ite_eq_left (pick_mem h)] at t
    rw [List.length_append]
    omega
  · omega

end
end NetworkPrecision
