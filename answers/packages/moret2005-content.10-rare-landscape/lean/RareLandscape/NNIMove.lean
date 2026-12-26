module

public import RareLandscape.NNIForest

@[expose] public noncomputable section

open RareLandscape Finset Filter
open scoped Topology

namespace RareLandscapeProof

variable {S X V : Type*} [DecidableEq V]

structure Switch (T U : Tree X V) (a b x y : V) : Prop where
  distinct : [a,b,x,y].Nodup
  ab : T.shape.Adj a b
  ax : T.shape.Adj a x
  by' : T.shape.Adj b y
  swap : AfterSwap T U a b x y

lemma adj_step (T : Tree X V) {u v : V} (h : T.shape.Adj u v) :
    (rootWalk T u).length + 1 = (rootWalk T v).length ∨
      (rootWalk T v).length + 1 = (rootWalk T u).length := by
  rcases arc_adj T h with h | h
  · exact .inl (arc_step _ h).symm
  · exact .inr (arc_step _ h).symm

lemma no_triangle (T : Tree X V) {a b c : V} (h : T.shape.Adj a b) (k : T.shape.Adj a c) :
    ¬T.shape.Adj b c := by
  intro g
  have := adj_step T h
  have := adj_step T k
  have := adj_step T g
  omega

def orient (U : Tree X V) (e : V × V) : V × V :=
  if e ∈ U.arcs then e else e.swap

lemma orient_mem (U : Tree X V) (e : V × V) (h : U.shape.Adj e.1 e.2) :
    orient U e ∈ U.arcs := by
  obtain ⟨a,b⟩ := e
  unfold orient
  split
  · assumption
  · exact (arc_adj U h).resolve_left (by assumption)

lemma unarc_orient (U : Tree X V) (e : V × V) : unarc (orient U e) = unarc e := by
  unfold orient
  split
  · rfl
  · exact Sym2.eq_swap

def retarget (a b x y : V) (e : V × V) : V × V :=
  if unarc e = s(a,x) then (b,x) else if unarc e = s(b,y) then (a,y) else e

def switched (U : Tree X V) (a b x y : V) (e : V × V) : V × V :=
  orient U (retarget a b x y e)

variable {T U : Tree X V} {a b x y : V}

lemma switch_mem (h : Switch T U a b x y) (e : V × V) (he : e ∈ T.arcs) :
    switched U a b x y e ∈ U.arcs := by
  apply orient_mem
  rw [h.swap.2]
  obtain ⟨u,v⟩ := e
  unfold retarget
  split
  · exact Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))
  split
  · exact Or.inr (Or.inl (Or.inl ⟨rfl,rfl⟩))
  · rename_i h₁ h₂
    simp only [unarc, Sym2.eq_iff] at h₁ h₂
    exact Or.inl ⟨((arc_iff T u v).mp he).1, h₁,h₂⟩

lemma switch_left (h : Switch T U a b x y) (e : V × V) (he : e ∈ T.arcs) :
    unarc (retarget b a x y (switched U a b x y e)) = unarc e := by
  have hd := h.distinct
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or] at hd
  have nx : unarc e ≠ s(b,x) := by
    intro heq
    obtain ⟨u,v⟩ := e
    have ha := ((arc_iff T u v).mp he).1
    rcases Sym2.eq_iff.mp heq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact no_triangle T h.ab h.ax ha
    · exact no_triangle T h.ab h.ax ha.symm
  have ny : unarc e ≠ s(a,y) := by
    intro heq
    obtain ⟨u,v⟩ := e
    have ha := ((arc_iff T u v).mp he).1
    rcases Sym2.eq_iff.mp heq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact no_triangle T h.ab.symm h.by' ha
    · exact no_triangle T h.ab.symm h.by' ha.symm
  have hxy : s(a,y) ≠ s(b,x) := by
    intro eq
    rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp at hd
  rw [retarget,switched,unarc_orient]
  by_cases hx : unarc e = s(a,x)
  · rw [retarget,ite_eq_left hx,ite_eq_left (show unarc (b,x) = s(b,x) from rfl)]
    exact hx.symm
  by_cases hy : unarc e = s(b,y)
  · rw [retarget, ite_eq_right hx, ite_eq_left hy]
    rw [ite_eq_right (show unarc (a,y) ≠ s(b,x) from hxy),
      ite_eq_left (show unarc (a,y) = s(a,y) from rfl)]
    exact hy.symm
  · rw [retarget,ite_eq_right hx,ite_eq_right hy,ite_eq_right nx,ite_eq_right ny,unarc_orient]

lemma switch_inj (h : Switch T U a b x y) :
    Set.InjOn (switched U a b x y) (↑T.arcs : Set (V × V)) := by
  intro e he f hf eq
  apply unarc_inj T he hf
  rw [← switch_left h e he,← switch_left h f hf,eq]

lemma tree_arc_card [Fintype V] (T : Tree X V) : T.arcs.card + 1 = Nat.card V := by
  rw [← card_image_of_injOn (unarc_inj T),treeEdges_image]
  have he : (↑(treeEdges T) : Set (Sym2 V)) = T.shape.edgeSet := by ext; simp [treeEdges]
  have := T.isTree.ncard_edgeSet_add_one
  rwa [← he, Set.ncard_coe_finset] at this

lemma switch_image [Fintype V] (h : Switch T U a b x y) :
    T.arcs.image (switched U a b x y) = U.arcs := by
  apply eq_of_subset_of_card_le
  · exact image_subset_iff.mpr (switch_mem h)
  rw [card_image_of_injOn (switch_inj h)]
  have := tree_arc_card T
  have := tree_arc_card U
  omega

lemma switch_values (η : V → S) (h : η a = η b) (U : Tree X V) (x y : V) (e : V × V) :
    let f := switched U a b x y e
    (η f.1 = η e.1 ∧ η f.2 = η e.2) ∨ (η f.1 = η e.2 ∧ η f.2 = η e.1) := by
  have aux : let f := retarget a b x y e
             (η f.1 = η e.1 ∧ η f.2 = η e.2) ∨ (η f.1 = η e.2 ∧ η f.2 = η e.1) := by
    obtain ⟨u,v⟩ := e
    simp only [retarget,unarc,Sym2.eq_iff]
    split
    · rename_i he
      rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [h]
    split
    · rename_i he
      rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [h]
    · exact Or.inl ⟨rfl,rfl⟩
  simp only [switched,orient]
  split
  · exact aux
  · simp only [Prod.fst_swap,Prod.snd_swap]
    exact aux.elim (fun h => .inr h.symm) (fun h => .inl h.symm)

lemma same_flips [Fintype V] (h : Switch T U a b x y) (η : V → Bool) (he : η a = η b) :
    numFlips U η = numFlips T η := by
  rw [numFlips,numFlips,← switch_image h,sum_image (switch_inj h)]
  apply sum_congr rfl
  intro e _
  rcases switch_values η he U x y e with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> rw [h₁,h₂]
  exact if_congr eq_comm rfl rfl

end RareLandscapeProof
