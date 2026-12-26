import NelpPairs.Compress

namespace NelpPairs.Trace

open Relation
open scoped Classical

variable {n m k : ℕ} {G H : Graph n} {u v w x y z : Vert n} {p q r : WeightedPath n}

lemma stepCases {a : ℝ} (h : a ∈ (collapse G v w).weights u x) :
    u ≠ v ∧ x ≠ v ∧ (a ∈ G.weights u x ∨
      (x = w ∧ ∃ b ∈ G.weights u v, ∃ c ∈ G.weights v w, b+c = a)) := by
  simp only [collapse] at h
  split at h
  · simp at h
  next ne =>
    refine ⟨fun e => ne (.inl e),fun e => ne (.inr e),?_⟩
    split at h
    next eq =>
      rcases Finset.mem_union.mp h with e|m
      · exact .inl e
      obtain ⟨⟨b,c⟩,bc,e⟩ := Finset.mem_image.mp m
      obtain ⟨hb,hc⟩ := Finset.mem_product.mp bc
      exact .inr ⟨eq,b,hb,c,hc,e⟩
    exact .inl h

lemma expand (hp : follows (collapse G v w) u x p) :
    ∃ q, follows G u x q ∧ Fold v w q p := by
  induction p generalizing u with
  | nil => exact ⟨[],nilPath.mpr (nilPath.mp hp),.nil⟩
  | cons e p ih =>
    obtain ⟨i,l,j⟩ := e
    obtain ⟨rfl,h,t⟩ := consPath.mp hp
    obtain ⟨q,hq,f⟩ := ih t
    obtain ⟨_,ne,e|⟨rfl,a,ha,b,hb,rfl⟩⟩ := stepCases h
    · exact ⟨_,consPath.mpr ⟨rfl,e,hq⟩,.keep ne f⟩
    exact ⟨_,consPath.mpr ⟨rfl,ha,consPath.mpr ⟨rfl,hb,hq⟩⟩,.merge ne f⟩

lemma Fold.unique (hp : Fold v w p q) (hr : Fold v w p r) : q = r := by
  induction hp generalizing r with
  | nil => cases hr; rfl
  | keep ne _ ih =>
    cases hr with
    | keep _ f => rw [ih f]
    | merge => exact (ne rfl).elim
  | merge _ _ ih =>
    cases hr with
    | keep ne => exact (ne rfl).elim
    | merge _ f => rw [ih f]

lemma Fold.len (h : Fold v w p q) : pathLength p = pathLength q := by
  induction h with
  | nil => rfl
  | keep _ _ ih => simp [ih]
  | merge _ _ ih => simp [ih,add_assoc]

def hit (p : WeightedPath n) (z : Vert n) := ∃ e ∈ p, e.2.2 = z

lemma Fold.liftHead (h : Fold v w p q) (hh : hit p z) :
    hit q z ∨ z = v ∧ hit q w := by
  induction h with
  | nil => simp [hit] at hh
  | keep _ _ ih =>
    rcases hh with ⟨e,he,eq⟩
    rcases List.mem_cons.mp he with rfl|he
    · exact Or.inl ⟨_,List.mem_cons_self,eq⟩
    rcases ih ⟨e,he,eq⟩ with ⟨a,ha,k⟩|⟨r,b,hb,t⟩
    · exact Or.inl ⟨a,List.mem_cons_of_mem _ ha,k⟩
    exact Or.inr ⟨r,b,List.mem_cons_of_mem _ hb,t⟩
  | merge _ _ ih =>
    rcases hh with ⟨e,he,eq⟩
    rcases List.mem_cons.mp he with rfl|he
    · exact Or.inr ⟨eq.symm,_,List.mem_cons_self,rfl⟩
    rcases List.mem_cons.mp he with rfl|he
    · exact Or.inl ⟨_,List.mem_cons_self,eq⟩
    rcases ih ⟨e,he,eq⟩ with ⟨a,ha,k⟩|⟨r,b,hb,t⟩
    · exact Or.inl ⟨a,List.mem_cons_of_mem _ ha,k⟩
    exact Or.inr ⟨r,b,List.mem_cons_of_mem _ hb,t⟩

lemma Fold.avoid (h : Fold v w p q) : ¬ hit q v := by
  induction h with
  | nil => simp [hit]
  | keep ne _ ih | merge ne _ ih =>
    rintro ⟨e,he,t⟩
    rcases List.mem_cons.mp he with rfl|k
    · exact ne t
    exact ih ⟨_,k,t⟩

lemma Fold.disjoint {s : WeightedPath n} (a : Fold v w p q) (b : Fold v w r s) :
    (∀ e ∈ p, ∀ f ∈ r, e.2.2 ≠ f.2.2) ↔ (∀ e ∈ q, ∀ f ∈ s, e.2.2 ≠ f.2.2) := by
  constructor
  · intro h e he f hf eq
    obtain ⟨g,hg,t⟩ := a.heads e he
    obtain ⟨i,hi,k⟩ := b.heads f hf
    exact h _ hg _ hi (t.trans (eq.trans k.symm))
  intro h e he f hf eq
  have con (z : Vert n) : hit q z → hit s z → False := by
    rintro ⟨i,hi,rfl⟩ ⟨j,hj,t⟩
    exact h _ hi _ hj t.symm
  by_cases k : e.2.2 = v
  · have aa := ((a.liftHead (show hit p v from ⟨e,he,k⟩)).resolve_left a.avoid).2
    have bb := ((b.liftHead (show hit r v from ⟨f,hf,eq.symm.trans k⟩)).resolve_left b.avoid).2
    exact con w aa bb
  exact con _ ((a.liftHead ⟨e,he,rfl⟩).resolve_right (fun t => k t.1))
    ((b.liftHead ⟨f,hf,eq.symm⟩).resolve_right (fun t => k t.1))

end NelpPairs.Trace
