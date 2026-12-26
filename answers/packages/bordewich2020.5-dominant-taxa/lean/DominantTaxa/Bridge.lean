module
public import DominantTaxa.Offset
@[expose] public noncomputable section
namespace DominantTaxa
open Finset Relation
open scoped Classical
variable {X Y V W B C D : Nodes} {a b c u v w x y z r s k : ℕ} {E F G : Arcs}
  {L : ℕ → ℕ} {P : Table} {H : ℕ → Prop}

variable {J : ℕ → ℕ}

def attach (E F : Arcs) (x s : ℕ) := insert (x,s) (E ∪ F)

structure Bridge (V W : Nodes) (E F : Arcs) (r x s : ℕ) : Prop where
  left : Rooted V E r
  right : Rooted W F s
  tip : x ∈ V
  above : ∀ a ∈ V, ∀ b ∈ W, a < b

theorem attach_iff :
    (a,b) ∈ attach E F x s ↔ a = x ∧ b = s ∨ (a,b) ∈ E ∨ (a,b) ∈ F := by
  simp [attach]

namespace Bridge
variable (t : Bridge V W E F r x s)
include t

theorem apart (i : a ∈ V) (j : a ∈ W) : False := (t.above _ i _ j).false

theorem parent_left (i : a ∈ V) : parents (attach E F x s) a = parents E a := by
  ext b
  simp only [in_parents,attach_iff]
  exact ⟨fun z => z.elim (fun e => (t.apart i (e.2.symm ▸ t.right.root)).elim)
    (fun m => m.resolve_right fun o => t.apart i (t.right.top o).2.1),fun e => .inr (.inl e)⟩

theorem parent_right (j : a ∈ W) (h : a ≠ s) : parents (attach E F x s) a = parents F a := by
  ext b
  simp only [in_parents,attach_iff]
  exact ⟨fun z => z.elim (fun e => (h e.2).elim)
    (fun m => m.resolve_left fun o => t.apart (t.left.top o).2.1 j),fun e => .inr (.inr e)⟩

theorem parent_root : parents (attach E F x s) s = {x} := by
  ext b
  simp only [in_parents,attach_iff,mem_singleton]
  exact ⟨fun z => z.elim And.left (fun m => (m.elim
    (fun o => t.apart (t.left.top o).2.1 t.right.root)
    (fun o => t.right.not_root o rfl)).elim),fun e => .inl ⟨e,trivial⟩⟩

theorem kids_left (i : a ∈ V) (h : a ≠ x) : kids (attach E F x s) a = kids E a := by
  ext b
  simp only [in_kids,attach_iff]
  exact ⟨fun z => z.elim (fun e => (h e.1).elim)
    (fun m => m.resolve_right fun o => t.apart i (t.right.top o).1),fun e => .inr (.inl e)⟩

theorem kids_tip (i : kids E x = ∅) : kids (attach E F x s) x = {s} := by
  ext b
  simp only [in_kids,attach_iff,mem_singleton]
  refine ⟨fun z => z.elim And.right (fun m => ?_),fun e => .inl ⟨trivial,e⟩⟩
  have g := in_kids.mpr (m.resolve_right fun h => t.apart t.tip (t.right.top h).1)
  simp [i] at g

theorem kids_right (j : a ∈ W) : kids (attach E F x s) a = kids F a := by
  ext b
  simp only [in_kids,attach_iff]
  exact ⟨fun z => z.elim (fun e => (t.apart (e.1.symm ▸ t.tip) j).elim)
    (fun m => m.resolve_left fun o => t.apart (t.left.top o).1 j),fun e => .inr (.inr e)⟩

theorem rooted : Rooted (V ∪ W) (attach E F x s) r := by
  refine ⟨mem_union_left _ t.left.root,?_,by rw [t.parent_left t.left.root,t.left.initial],?_⟩
  · intro a b e
    rcases attach_iff.mp e with ⟨rfl,rfl⟩|h|h
    · exact ⟨mem_union_left _ t.tip,mem_union_right _ t.right.root,
        t.above _ t.tip _ t.right.root⟩
    · obtain ⟨i,j,k⟩ := t.left.top h
      exact ⟨mem_union_left _ i,mem_union_left _ j,k⟩
    obtain ⟨i,j,k⟩ := t.right.top h
    exact ⟨mem_union_right _ i,mem_union_right _ j,k⟩
  intro a j h
  rcases mem_union.mp j with i|i
  · rw [t.parent_left i]
    exact t.left.incoming _ i h
  by_cases b : a = s
  · rw [b,t.parent_root]
    exact singleton_nonempty _
  rw [t.parent_right i b]
  exact t.right.incoming _ i b

theorem level (l : cap V E k) (m : cap W F k) : cap (V ∪ W) (attach E F x s) k := by
  intro B i j a b
  have z : Block (attach E F x s) B := ⟨j,a,b⟩
  have f : constantOn B (fun y => y ∈ V) := by
    apply z.bridge (u := x) (v := s)
    intro u _ v _ e
    rcases attach_iff.mp e with d|d|d
    · exact .inr d
    · exact .inl (iff_of_true (t.left.top d).1 (t.left.top d).2.1)
    exact .inl (iff_of_false (fun g => t.apart g (t.right.top d).1)
      (fun g => t.apart g (t.right.top d).2.1))
  by_cases g : ∃ y ∈ B, y ∈ V
  · obtain ⟨y,p,q⟩ := g
    have sub : B ⊆ V := fun _ h => (f _ p _ h).mp q
    have h := z.mono (E := E) (by
      intro a _ b j e
      rw [← in_parents,t.parent_left (sub j)] at e
      exact in_parents.mp e)
    apply le_trans _ (l.on sub h)
    apply card_le_card
    intro y j
    obtain ⟨p,q⟩ := mem_filter.mp j
    rw [t.parent_left (sub p)] at q
    exact mem_filter.mpr ⟨p,q⟩
  have sub : B ⊆ W := fun u h => (mem_union.mp (i h)).resolve_left fun j => g ⟨u,h,j⟩
  have h := z.mono (E := F) (by
    intro a j b _ e
    rw [← in_kids,t.kids_right (sub j)] at e
    exact in_kids.mp e)
  apply le_trans _ (m.on sub h)
  apply card_le_card
  intro y j
  obtain ⟨p,q⟩ := mem_filter.mp j
  by_cases v : y = s
  · rw [v,t.parent_root,card_singleton] at q
    omega
  rw [t.parent_right (sub p) v] at q
  exact mem_filter.mpr ⟨p,q⟩

end Bridge
end DominantTaxa
