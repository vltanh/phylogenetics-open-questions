module
public import DominantTaxa.Bridge
@[expose] public noncomputable section
namespace DominantTaxa
open Finset Relation
open scoped Classical
variable {X Y V W B C D : Nodes} {a b c u v w x y z r s k : ℕ} {E F G : Arcs}
  {L : ℕ → ℕ} {P : Table} {H : ℕ → Prop}

namespace Bridge
variable (t : Bridge V W E F r x s)
include t

theorem flow {I J : ℕ → Prop}
    (l : ∀ u ∈ V, H u ↔ I u) (m : ∀ u ∈ W, H u ↔ J u)
    (a : flows V E z I) (b : ∀ i ∈ W, J i → i ≠ z → i = s ∧ I x ∨ ∃ v, (v,i) ∈ F ∧ J v) :
    flows (V ∪ W) (attach E F x s) z H := by
  intro y i h n
  rcases mem_union.mp i with p|p
  · obtain ⟨u,d,e⟩ := a y p ((l y p).mp h) n
    exact ⟨u,attach_iff.mpr (.inr (.inl d)),(l _ (t.left.top d).1).mpr e⟩
  rcases b _ p ((m _ p).mp h) n with ⟨rfl,g⟩|⟨u,d,e⟩
  · exact ⟨x,mem_insert_self _ _,(l _ t.tip).mpr g⟩
  exact ⟨u,attach_iff.mpr (.inr (.inr d)),(m _ (t.right.top d).1).mpr e⟩

theorem extend {y : ℕ} (p : paints V E r y H) :
    ∃ J, paints (V ∪ W) (attach E F x s) r y J ∧
      (∀ a ∈ V, J a ↔ H a) ∧ ∀ a ∈ W, J a ↔ H x := by
  let J (a) := if a ∈ V then H a else H x
  have l (a) (i : a ∈ V) : J a ↔ H a := by simp [J,i]
  have m (a) (i : a ∈ W) : J a ↔ H x := by simp [J,show a ∉ V from fun j => t.apart j i]
  refine ⟨J,⟨t.flow l m p.1 ?_,t.flow (fun i j => not_congr (l i j))
    (fun i j => not_congr (m i j)) p.2 ?_⟩,l,m⟩
  all_goals
    intro i j g _
    by_cases n : i = s
    · exact .inl ⟨n,g⟩
    obtain ⟨v,e⟩ := t.right.prev j n
    exact .inr ⟨v,e,g⟩

theorem below {z : ℕ} (p : paints W F s z H) :
    ∃ J, paints (V ∪ W) (attach E F x s) r z J ∧
      (∀ a ∈ V, ¬J a) ∧ ∀ a ∈ W, J a ↔ H a := by
  let J (a) := a ∈ W ∧ H a
  have l (a) (i : a ∈ V) : J a ↔ False := by simp [J,show a ∉ W from t.apart i]
  have m (a) (i : a ∈ W) : J a ↔ H a := by simp [J,i]
  refine ⟨J,⟨t.flow l m ?_ ?_,t.flow (fun i j => not_congr (l i j))
    (fun i j => not_congr (m i j)) ?_ ?_⟩,fun i j => (l i j).mp,m⟩
  · exact fun _ _ h => h.elim
  · exact fun _ a h n => .inr (p.1 _ a h n)
  · intro i j _ n
    obtain ⟨v,e⟩ := t.left.prev j n
    exact ⟨v,e,id⟩
  intro i j h _
  by_cases n : i = s
  · exact .inl ⟨n,id⟩
  exact .inr (p.2 _ j h n)

theorem inside (i : a ∈ W) (j : b ∈ W) (k : c ∈ V) :
    seen (V ∪ W) (attach E F x s) r a b c := by
  have y : paints W F s s (fun _ => True) := by
    refine ⟨?_,fun _ _ h => (h trivial).elim⟩
    intro a v _ n
    obtain ⟨b,e⟩ := t.right.prev v n
    exact ⟨b,e,trivial⟩
  obtain ⟨J,p,u,v⟩ := t.below y
  exact ⟨_,J,p,(v _ i).mpr trivial,(v _ j).mpr trivial,u _ k⟩

end Bridge
end DominantTaxa
