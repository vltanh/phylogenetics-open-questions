module

public import ExplicitCover.Templates

set_option autoImplicit false

@[expose] public section

namespace ExplicitCover
open ExplicitCover.Tree Finset

variable {E : List Pick} {V : Finset ℕ} {v i j x : ℕ}

lemma ValidGraph.tail {p : Pick} (h : ValidGraph V (p::E)) : ValidGraph V E :=
  ⟨(List.nodup_cons.mp h.1).2,fun e t => h.2 e (List.mem_cons_of_mem _ t)⟩

lemma ValidGraph.lt (h : ValidGraph V E) (k : i < E.length) : E[i].1 < E[i].2 :=
  (h.2 _ (List.getElem_mem k)).2.2

structure Keys (low high : ℕ → ℕ) : Prop where
  lowInj : Function.Injective low
  highInj : Function.Injective high
  sep : ∀ i j, low i ≠ high j

namespace Keys

variable {l r : ℕ → ℕ}

lemma comb : Keys (fun i => 2*i+1) (fun i => 2*i+2) := by
  constructor
  · simp only [Function.Injective];omega
  · simp only [Function.Injective];omega
  intro i j
  omega

lemma perfect : Keys (fun i => 4*i+2) (fun i => 4*i+3) := by
  constructor
  · simp only [Function.Injective];omega
  · simp only [Function.Injective];omega
  intro i j
  omega

lemma listing (l r : ℕ → ℕ) (h : ValidGraph V E) (i v x : ℕ) :
    x ∈ edgeLabels l r E i v ↔
    ∃ j : ℕ, ∃ hj : j < E.length,
      (v = E[j].1 ∧ x = l (i+j)) ∨ (v = E[j].2 ∧ x = r (i+j)) := by
  induction E generalizing i with
  | nil => simp [edgeLabels]
  | cons p E ih =>
    rcases p with ⟨a,b⟩
    have ne : a ≠ b := ne_of_lt (h.2 _ List.mem_cons_self).2.2
    have re :
        x ∈ edgeLabels l r ((a,b)::E) i v ↔
        (v = a ∧ x = l i) ∨ (v = b ∧ x = r i) ∨ x ∈ edgeLabels l r E (i+1) v := by
      rw [edgeLabels]
      by_cases x : v = a <;> by_cases y : v = b <;> simp_all
    rw [re,ih h.tail]
    constructor
    · rintro (e|f|⟨j,hj,g⟩)
      · exact ⟨0,by simp,.inl e⟩
      · exact ⟨0,by simp,.inr f⟩
      refine ⟨j+1,by simpa using hj,?_⟩
      rw [List.getElem_cons_succ,show i + (j+1) = i+1+j by omega]
      exact g
    rintro ⟨_|j,hj,g⟩
    · exact g.imp_right .inl
    rw [List.getElem_cons_succ,show i + (j+1) = i+1+j by omega] at g
    exact .inr (.inr ⟨j,by simpa using hj,g⟩)

lemma at_left (a : Keys l r) (h : ValidGraph V E) :
    l i ∈ edgeLabels l r E 0 v ↔ ∃ u : i < E.length, v = E[i].1 := by
  rw [listing _ _ h]
  constructor
  · rintro ⟨j,hj,⟨u,k⟩|⟨_,k⟩⟩
    · have e : i = j := by simpa using a.lowInj k
      subst j
      exact ⟨_,u⟩
    exact (a.sep _ _ k).elim
  rintro ⟨h,e⟩
  exact ⟨_,h,.inl ⟨e,by simp⟩⟩

lemma at_right (a : Keys l r) (h : ValidGraph V E) :
    r i ∈ edgeLabels l r E 0 v ↔ ∃ u : i < E.length, v = E[i].2 := by
  rw [listing _ _ h]
  constructor
  · rintro ⟨j,hj,⟨_,k⟩|⟨u,k⟩⟩
    · exact (a.sep _ _ k.symm).elim
    have e : i = j := by simpa using a.highInj k
    subst j
    exact ⟨_,u⟩
  rintro ⟨h,e⟩
  exact ⟨_,h,.inr ⟨e,by simp⟩⟩

lemma fresh (a : Keys l r) (h : ValidGraph V E) (i v : ℕ) :
    l i ∉ edgeLabels l r E (i+1) v ∧ r i ∉ edgeLabels l r E (i+1) v := by
  rw [listing l r h,listing l r h]
  constructor
  · rintro ⟨j,_,⟨_,k⟩|⟨_,k⟩⟩
    · have := a.lowInj k;omega
    exact a.sep _ _ k
  rintro ⟨j,_,⟨_,k⟩|⟨_,k⟩⟩
  · exact a.sep _ _ k.symm
  have := a.highInj k;omega

lemma size (a : Keys l r) (h : ValidGraph V E) (i v : ℕ) :
    (edgeLabels l r E i v).card =
      (E.filter fun e => e.1 == v || e.2 == v).length := by
  induction E generalizing i with
  | nil => simp [edgeLabels]
  | cons p E ih =>
    obtain ⟨n,m⟩ := a.fresh h.tail i v
    rcases p with ⟨u,w⟩
    rw [edgeLabels,List.filter_cons]
    by_cases c : v = u
    · subst u
      simp [card_insert_of_notMem n,ih h.tail]
    by_cases d : v = w
    · subst w
      simp [c,card_insert_of_notMem m,ih h.tail]
    simp [c,d,Ne.symm c,Ne.symm d,ih h.tail]

lemma represent (a : Keys l r) (h : ValidGraph V E) {F : ℕ → Finset ℕ}
    (low : ∀ u i, l i ∈ F u ↔ l i ∈ edgeLabels l r E 0 u)
    (high : ∀ u i, r i ∈ F u ↔ r i ∈ edgeLabels l r E 0 u)
    (pad : ℕ) (hp : E.length ≤ pad) (u v : ℕ) :
    (∃ i : ℕ, 0 ≤ i ∧ i < 0+pad ∧ opposite (l i) (r i) (F u) (F v)) ↔
      GraphAdj E u v := by
  have at_pos (i : ℕ) (hi : i < E.length) :
      opposite (l i) (r i) (F u) (F v) ↔ (u,v) = E[i] ∨ (v,u) = E[i] := by
    have e := h.lt hi
    simp only [opposite,low,high,a.at_left h,a.at_right h,exists_prop_of_true hi,Prod.ext_iff]
    omega
  constructor
  · rintro ⟨i,_,_,z⟩
    by_cases hi : i < E.length
    · rcases (at_pos i hi).mp z with e|e
      · exact .inl (e.symm ▸ List.getElem_mem hi)
      exact .inr (e.symm ▸ List.getElem_mem hi)
    simp [opposite,low,high,a.at_left h,a.at_right h,hi] at z
  intro z
  rcases z with e|e
  · obtain ⟨i,hi,k⟩ := List.mem_iff_getElem.mp e
    exact ⟨i,by omega,by omega,(at_pos i hi).mpr (.inl k.symm)⟩
  obtain ⟨i,hi,k⟩ := List.mem_iff_getElem.mp e
  exact ⟨i,by omega,by omega,(at_pos i hi).mpr (.inr k.symm)⟩

end Keys

end ExplicitCover
