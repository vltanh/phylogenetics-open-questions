module

public import TreeThresholds.Merge

set_option autoImplicit false

@[expose] public section

namespace TreeThresholdsDraft.Proof
open Finset Relation

namespace Merge

open scoped Classical
noncomputable section

variable {X V : Type*} [Fintype V] {G : Diagram X V} {u v w : V}

lemma leaf_arc {a : Point G} (e : G.edge u a.node)
    (h : a.slot = min (index e + 1) (degree G a.node - 1)) :
    arc (base u) a :=
  .inr ⟨rfl,e,h⟩

lemma last_parents (a : Point G) (hp : 0 < a.slot)
    (ht : a.slot = degree G a.node - 1) : Couple (fun u => arc u a) := by
  obtain ⟨u,e,hu⟩ := index_surj a.node (a.slot-1) (G:=G) (by omega)
  obtain ⟨v,f,hv⟩ := index_surj a.node a.slot (G:=G) (by omega)
  have distinct : u ≠ v := by
    rintro rfl
    have eq : index e = index f := rfl
    omega
  refine ⟨base u,base v,fun he => distinct (congrArg Point.node he),
    leaf_arc e (by omega),leaf_arc f (by omega),?_⟩
  rintro w (⟨sameNode,j⟩|⟨zero,g,q⟩)
  · have h := w.cap
    rw [sameNode] at h
    omega
  have := index_lt g
  rcases (show index g = index e ∨ index g = index f by omega) with h|h
  · exact .inl (same (index_inj h) zero)
  exact .inr (same (index_inj h) zero)

lemma intermediate_parents (a : Point G) (hp : 0 < a.slot)
    (ht : a.slot < degree G a.node - 1) : Couple (fun u => arc u a) := by
  obtain ⟨u,e,hu⟩ := index_surj a.node (a.slot-1) (G:=G) (by omega)
  let z : Point G := ⟨a.node,a.slot+1,ht⟩
  refine ⟨z,base u,?_,.inl ⟨rfl,rfl⟩,leaf_arc e (by omega),?_⟩
  · intro h
    have : a.slot + 1 = 0 := congrArg Point.slot h
    omega
  rintro w (⟨sameNode,j⟩|⟨zero,g,q⟩)
  · exact .inl (same sameNode j)
  exact .inr (same (index_inj (show index g = index e by omega)) zero)

lemma parents (a : Point G) (hp : 0 < a.slot) : Couple (fun u => arc u a) := by
  rcases lt_or_eq_of_le a.cap with h|h
  · exact intermediate_parents a hp h
  exact last_parents a hp h

lemma base_parents (G : Diagram X V) (v : V) : (¬ ∃ b : Point G, arc b (base v)) ∨
    Alone (fun b : Point G => arc b (base v)) := by
  by_cases h : ∃ b : Point G, arc b (base v)
  · right
    obtain ⟨b,hb⟩ := h
    refine ⟨b,hb,?_⟩
    intro a ha
    change a.node = v ∧ a.slot = 0+1 ∨ a.slot = 0 ∧
      ∃ e : G.edge a.node v, 0 = min (index e + 1) (degree G v - 1) at ha
    change b.node = v ∧ b.slot = 0+1 ∨ b.slot = 0 ∧
      ∃ e : G.edge b.node v, 0 = min (index e + 1) (degree G v - 1) at hb
    rcases ha with ⟨av,ai⟩|⟨ai,e,he⟩ <;> rcases hb with ⟨bv,bi⟩|⟨bi,f,hf⟩
    · exact same (av.trans bv.symm) (ai.trans bi.symm)
    · have h := a.cap
      rw [av] at h
      omega
    · have h := b.cap
      rw [bv] at h
      omega
    have := index_lt e
    have := index_lt f
    exact same (index_inj (show index e = index f by omega)) (ai.trans bi.symm)
  exact .inl h

lemma arc_up (e : G.edge u v) : ∃ a, (graph G).edge a (base v) := by
  by_cases h : 1 ≤ degree G v - 1
  · exact ⟨⟨v,1,h⟩,.inl ⟨rfl,rfl⟩⟩
  exact ⟨base u,.inr ⟨rfl,e,by change 0 = min (index e + 1) (degree G v - 1);omega⟩⟩

lemma parent_induction {U : Type*} [Finite U] (H : Diagram X U)
    (P : U → Prop) (step : ∀ u, (∀ v, H.edge v u → P v) → P u) (u : U) : P u := by
  let r : U → U → Prop := fun v w => H.rank w < H.rank v
  let : IsTrans U r := ⟨fun _ _ _ h k => lt_trans k h⟩
  let : Std.Irrefl r := ⟨fun _ => lt_irrefl _⟩
  exact (Finite.wellFounded_of_trans_of_irrefl r).induction (C:=P) u
    (fun x ih => step x fun y h => ih y (H.lower h))

lemma rooted (h : G.Rooted) : (graph G).Rooted := by
  obtain ⟨r,hr⟩ := h
  refine ⟨base r,?_⟩
  intro b
  refine parent_induction (graph G) (fun a => (graph G).Reach (base r) a) ?_ b
  intro a ih
  by_cases e : a.slot = 0
  · have k : a = base a.node := same rfl e
    by_cases r0 : a.node = r
    · exact (same r0.symm e.symm : base r = a) ▸ .refl
    obtain ⟨v,_,f⟩ := (hr a.node).cases_tail.resolve_left r0
    obtain ⟨w,hw⟩ := arc_up f
    have step : (graph G).edge w a := k.symm ▸ hw
    exact (ih _ step).tail step
  obtain ⟨x,_,_,hx,_⟩ := parents a (Nat.pos_of_ne_zero e)
  exact (ih _ hx).tail hx

end
end Merge

end TreeThresholdsDraft.Proof
