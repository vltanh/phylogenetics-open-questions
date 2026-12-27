module
public import WernQuartets.Boundary
public import WernQuartets.Cherry
import Mathlib.Tactic
@[expose] public noncomputable section
namespace WernQuartets.Cherry
open SimpleGraph
open scoped Classical

private lemma collapse_cut {α V : Type} [Fintype α] [Fintype V]
    {R : Rule α} (co : Coherent R) {a b : α} (ne : a ≠ b)
    (pair : ∀ c d, Apart a b c d → R a b c d)
    (T : Realization (fun x y z w : {x : α // x ≠ a} => R x y z w) V)
    (x y z w : α) (ap : Apart x y z w) (rule : R x y z w) :
    Cut T.graph (T.leaf (collapse a b ne x)) (T.leaf (collapse a b ne y))
      (T.leaf (collapse a b ne z)) (T.leaf (collapse a b ne w)) := by
  let l := fun u => T.leaf (collapse a b ne u)
  have old (i j k t : α) (hi : i ≠ a) (hj : j ≠ a) (hk : k ≠ a) (ht : t ≠ a)
      (h : Apart i j k t) (p : R i j k t) : Cut T.graph (l i) (l j) (l k) (l t) := by
    simp only [l,collapse,hi,hj,hk,ht]
    exact T.cuts _ _ _ _ (by simp [Apart,Subtype.ext_iff]; exact h) p
  have at_a (j k t : α) (h : Apart a j k t) (p : R a j k t) :
      Cut T.graph (l a) (l j) (l k) (l t) := by
    have la : l a = l b := by simp [l,collapse,ne.symm]
    by_cases jb : j = b
    · subst j
      rw [la]
      have other (u : α) (ua : u ≠ a) (ub : u ≠ b) : l u ≠ l b := by
        simp [l,collapse,ne.symm,ua,T.leaf.injective.eq_iff,ub]
      exact Cut.singleton (T.tips _) (other k (by grind only [Apart]) (by grind only [Apart]))
        (other t (by grind only [Apart]) (by grind only [Apart]))
    have kb : k ≠ b := by
      rintro rfl
      have test : Apart a k j t := by grind only [Apart]
      exact co.thin test (pair _ _ test) p
    have tb : t ≠ b := by
      rintro rfl
      have test : Apart a t j k := by grind only [Apart]
      exact co.thin test (pair _ _ test) (second_flip co h p)
    have next : R b j k t := by
      have h' : Apart j a k t := by grind only [Apart]
      rcases co.sat h' (Ne.symm jb) ne.symm kb.symm tb.symm (co.flip h p) with bad|good
      · have test : Apart a b j k := by grind only [Apart]
        exact (co.thin test (pair _ _ test) (second_flip co (by grind only [Apart])
          (co.flip (by grind only [Apart]) bad))).elim
      · exact co.flip (by grind only [Apart]) good
    rw [la]
    exact old _ _ _ _ ne.symm (by grind only [Apart]) (by grind only [Apart])
      (by grind only [Apart]) (by grind only [Apart]) next
  by_cases hx : x = a
  · subst x
    exact at_a y z w ap rule
  by_cases hy : y = a
  · subst y
    exact (at_a x z w (by grind only [Apart]) (co.flip ap rule)).flip
  by_cases hz : z = a
  · subst z
    exact (at_a w x y (by grind only [Apart]) (co.swap ap rule)).swap
  by_cases hw : w = a
  · subst w
    exact (at_a z x y (by grind only [Apart])
      (co.flip (by grind only [Apart]) (co.swap ap rule))).flip.swap
  exact old _ _ _ _ hx hy hz hw ap rule

private lemma attach_connected {V : Type} {G : SimpleGraph V} (h : G.Connected) (v : V) :
    (attach G v).Connected := by
  let i : G →g attach G v := ⟨Sum.inl,fun {_ _} e => e⟩
  refine (connected_iff_exists_forall_reachable _).mpr ⟨.inl v,?_⟩
  rintro (x|x)
  · exact (h.preconnected v x).map i
  · exact Adj.reachable (show (attach G v).Adj (.inl v) (.inr x) from rfl)

private lemma old_degree {V : Type} (G : SimpleGraph V) (v x : V) (ne : x ≠ v) :
    ((attach G v).neighborSet (.inl x)).ncard = (G.neighborSet x).ncard := by
  have eq : (attach G v).neighborSet (.inl x) = Sum.inl '' G.neighborSet x := by
    ext y
    rcases y with y|y <;> simp [mem_neighborSet,attach,ne]
  rw [eq,Set.ncard_image_of_injective _ Sum.inl_injective]

private lemma bud_degree {V : Type} [Fintype V] (G : SimpleGraph V) (v : V) :
    ((attach G v).neighborSet (.inl v)).ncard = (G.neighborSet v).ncard + 2 := by
  let A : Set (V ⊕ Bool) := Sum.inl '' G.neighborSet v
  let B : Set (V ⊕ Bool) := {.inr true,.inr false}
  have eq : (attach G v).neighborSet (.inl v) = A ∪ B := by
    ext y
    rcases y with y|(_|_) <;> simp [A,B,mem_neighborSet,attach]
  have dis : Disjoint A B := by
    rw [Set.disjoint_left]
    rintro _ ⟨u,_,rfl⟩
    simp [B]
  rw [eq,Set.ncard_union_eq dis,show A.ncard = _ from Set.ncard_image_of_injective _
    Sum.inl_injective,show B.ncard = 2 from Set.ncard_pair (by simp)]

private lemma new_degree {V : Type} (G : SimpleGraph V) (v : V) (b : Bool) :
    ((attach G v).neighborSet (.inr b)).ncard = 1 := by
  apply Set.ncard_eq_one.mpr
  refine ⟨Sum.inl v,?_⟩
  ext x
  rcases x with x|x <;> simp [mem_neighborSet,attach]

private lemma replace_injective {α V : Type} (a b : α) (l : {x : α // x ≠ a} ↪ V) :
    Function.Injective (replaceTip a b l) := by
  intro x y eq
  unfold replaceTip at eq
  split_ifs at eq <;> simp [l.injective.eq_iff] at eq <;>
    grind only

private lemma replace_mem {α V : Type} {a b : α} (ne : a ≠ b)
    (l : {x : α // x ≠ a} ↪ V) (v : V) (mem : v ∈ Set.range l) (nv : v ≠ l ⟨b,ne.symm⟩) :
    Sum.inl v ∈ Set.range (replaceTip a b l) := by
  obtain ⟨⟨x,hx⟩,rfl⟩ := mem
  have xb : x ≠ b := by rintro rfl; exact nv rfl
  exact ⟨x,by simp [replaceTip,hx,xb]⟩

lemma Realization.extend {α V : Type} [Fintype α] [Fintype V]
    {R : Rule α} (h : 4 ≤ Fintype.card α) (co : Coherent R) {a b : α} (ne : a ≠ b)
    (pair : ∀ c d, Apart a b c d → R a b c d)
    (T : Realization (fun x y z w : {x : α // x ≠ a} => R x y z w) V) :
    Nonempty (Realization R (V ⊕ Bool)) := by
  let v := T.leaf ⟨b,ne.symm⟩
  let leaf : α ↪ V ⊕ Bool := ⟨replaceTip a b T.leaf,replace_injective _ _ _⟩
  refine ⟨attach T.graph v,leaf,attach_connected T.connected _,?_,?_,?_,?_⟩
  · rw [Fintype.card_sum,T.count,Fintype.card_bool,Fintype.card_subtype_compl
      (fun x => x = a),Fintype.card_subtype_eq]
    omega
  · intro x
    change ((attach T.graph v).neighborSet (replaceTip a b T.leaf x)).ncard = 1
    unfold replaceTip
    split_ifs with ua ub
    · exact new_degree _ _ _
    · exact new_degree _ _ _
    · rw [old_degree _ _ _ (by simp [v,T.leaf.injective.eq_iff,ub])]
      exact T.tips _
  · intro z hz
    change z ∉ Set.range (replaceTip a b T.leaf) at hz
    rcases z with u|(_|_)
    · by_cases eq : u = v
      · subst u
        rw [bud_degree]
        exact congrArg (· + 2) (T.tips _)
      rw [old_degree _ _ _ eq]
      exact T.forks u fun mem => hz (replace_mem ne _ _ mem eq)
    · exact (hz ⟨b,by simp [replaceTip,ne.symm]⟩).elim
    · exact (hz ⟨a,by simp [replaceTip]⟩).elim
  · intro x y z w ap rule
    exact Cut.lift ne (collapse_cut co ne pair T x y z w ap rule)

end WernQuartets.Cherry
