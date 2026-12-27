module

public import RootedEdgeSupport.Defs

@[expose] public section

noncomputable section

namespace RootedEdgeSupport

universe u v w


namespace CrownTree

def comb (L : List ℕ) (b c : ℕ) : CrownTree := prependSpine L (.fork (.leaf b) (.leaf c))

variable {a b c d e x : ℕ} {L M : List ℕ}

lemma start (L : List ℕ) (x b c : ℕ) :
    comb (x :: L) b c = fork (leaf x) (comb L b c) := rfl

lemma base (b c : ℕ) : comb [] b c = fork (leaf b) (leaf c) := rfl

lemma extend (L : List ℕ) (a b c : ℕ) :
    prependSpine L (.fork (.leaf a) (.fork (.leaf b) (.leaf c))) = comb (L ++ [a]) b c := by
  simp [comb,prependSpine]

lemma leaf_tag (h : Same (leaf b) (leaf d)) : b = d := by cases h;rfl

lemma not_leaf (L : List ℕ) (b c x : ℕ) : ¬ Same (leaf x) (comb L b c) := by
  cases L <;> intro h <;> cases h

lemma not_inner (L : List ℕ) (b c x : ℕ) : ¬ Same (comb L b c) (leaf x) := by
  cases L <;> intro h <;> cases h

lemma same_comb (h : Same (comb L b c) (comb M d e)) :
    L.length = M.length ∧ (b = d ∧ c = e ∨ b = e ∧ c = d) := by
  induction L generalizing M with
  | nil =>
    cases M with
    | nil =>
      refine ⟨rfl,?_⟩
      cases h with
      | direct l r => exact Or.inl ⟨leaf_tag l,leaf_tag r⟩
      | swapped l r => exact Or.inr ⟨leaf_tag l,leaf_tag r⟩
    | cons y t =>
      rw [base,start] at h
      cases h with
      | direct _ r => exact (not_leaf _ _ _ _ r).elim
      | swapped l _ => exact (not_leaf _ _ _ _ l).elim
  | cons x t ih =>
    rw [start] at h
    cases M with
    | nil =>
      rw [base] at h
      cases h with
      | direct _ r | swapped _ r => exact (not_inner _ _ _ _ r).elim
    | cons y u =>
      rw [start] at h
      cases h with
      | direct _ r => exact ⟨congrArg Nat.succ (ih r).1,(ih r).2⟩
      | swapped l _ => exact (not_leaf _ _ _ _ l).elim

lemma subs (x b c : ℕ) (L : List ℕ) :
    (comb (x::L) b c).subtrees =
      comb (x::L) b c :: leaf x :: (comb L b c).subtrees := by
  rw [start,subtrees,subtrees]
  rfl

lemma last_subs (b c : ℕ) :
    (comb [] b c).subtrees = [comb [] b c,leaf b,leaf c] := by
  rw [base,subtrees,subtrees,subtrees]
  rfl

lemma single_mem : leaf x ∈ (comb L b c).subtrees ↔ x ∈ L ++ [b,c] := by
  induction L with
  | nil => rw [last_subs];simp [base]
  | cons y t ih => rw [subs];simp [ih,start]

lemma classification {t : CrownTree} (h : t ∈ (comb L b c).subtrees) :
    (∃ i, t = leaf i) ∨ (∃ M : List ℕ, t = comb M b c ∧ M.length ≤ L.length) := by
  induction L with
  | nil =>
    rw [last_subs] at h
    rcases List.mem_cons.mp h with rfl|h
    · exact Or.inr ⟨[],rfl,le_rfl⟩
    · rcases List.mem_cons.mp h with rfl|h
      · exact Or.inl ⟨_,rfl⟩
      · exact Or.inl ⟨_,List.mem_singleton.mp h⟩
  | cons y t ih =>
    rw [subs] at h
    rcases List.mem_cons.mp h with rfl|h
    · exact Or.inr ⟨_,rfl,le_rfl⟩
    rcases List.mem_cons.mp h with rfl|h
    · exact Or.inl ⟨_,rfl⟩
    rcases ih h with e|⟨m,rfl,l⟩
    · exact Or.inl e
    · exact Or.inr ⟨m,rfl,by simp;omega⟩

lemma no_peers (good : (L ++ [b,c]).Nodup) :
    (comb L b c).subtrees.Pairwise (fun x y => ¬ Same x y) := by
  induction L with
  | nil =>
    have n : b ≠ c := by simpa using good
    rw [last_subs,List.pairwise_cons,List.pairwise_cons]
    refine ⟨?_,?_,by simp⟩
    · intro t h
      rcases List.mem_cons.mp h with rfl|h
      · exact not_inner _ _ _ _
      · rw [List.mem_singleton.mp h]
        exact not_inner _ _ _ _
    · intro t h
      rw [List.mem_singleton.mp h]
      exact fun eq => n (leaf_tag eq)
  | cons y t ih =>
    rw [List.cons_append,List.nodup_cons] at good
    rw [subs,List.pairwise_cons,List.pairwise_cons]
    refine ⟨?_,?_,ih good.2⟩
    · intro s hs
      rcases List.mem_cons.mp hs with rfl|h
      · exact not_inner _ _ _ _
      rcases classification h with ⟨i,rfl⟩|⟨m,rfl,small⟩
      · exact not_inner _ _ _ _
      · intro e
        have size := (same_comb e).1
        simp only [List.length_cons] at size
        omega
    · intro s hs
      rcases classification hs with ⟨i,rfl⟩|⟨m,rfl,_⟩
      · intro e
        exact good.1 ((leaf_tag e).symm ▸ single_mem.mp hs)
      · exact not_leaf _ _ _ _

end CrownTree

end RootedEdgeSupport
