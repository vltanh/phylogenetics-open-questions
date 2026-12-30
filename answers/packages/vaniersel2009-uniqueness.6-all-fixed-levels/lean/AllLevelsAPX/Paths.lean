module

public import AllLevelsAPX.Rank

@[expose] public section

noncomputable section
namespace AllLevelsAPX
open Finset
open scoped Classical BigOperators

def adj (g : Graph) (u v : ℕ) := g.rel u v ∨ g.rel v u

def joined (g : Graph) (C : Finset ℕ) :=
  Relation.ReflTransGen (fun u v => u ∈ C ∧ v ∈ C ∧ (g.rel u v ∨ g.rel v u))

def exterior (g : Graph) (B : Finset ℕ) (u v : ℕ) :=
  u ∈ g.V ∧ u ∉ B ∧ v ∈ g.V ∧ v ∉ B ∧ adj g u v

inductive Chain (g : Graph) (B : Finset ℕ) (x : ℕ) : ℕ → Finset ℕ → Prop where
| base (hx : x ∈ g.V) (no : x ∉ B) : Chain g B x x {x}
| push {y z W} (path : Chain g B x y W) (link : exterior g B y z)
    (fresh : z ∉ W) : Chain g B x z (insert z W)

variable {g : Graph} {B C W : Finset ℕ} {u v w x y z p q : ℕ}

theorem adj.flip (edge : adj g x y) : adj g y x := Or.symm edge

theorem joined.reverse (path : joined g C x y) : joined g C y x := by
  induction path with
  | refl => exact .refl
  | tail _ step ih => exact .head ⟨step.2.1, step.1, Or.symm step.2.2⟩ ih

theorem joined.extend (path : joined g C x y) (sub : C ⊆ W) : joined g W x y :=
  Relation.ReflTransGen.mono (fun _ _ e => ⟨sub e.1, sub e.2.1, e.2.2⟩) _ _ path

theorem joined.back (path : joined g C x y) (last : y ∈ C) : x ∈ C := by
  rcases path.cases_head with eq | ⟨_, step, _⟩
  · rwa [eq]
  · exact step.1

theorem Chain.cut (path : Chain g B x y W) (hu : u ∈ W) :
    ∃ Y, Chain g B x u Y := by
  induction path with
  | base hx no =>
    have eq := mem_singleton.mp hu
    subst u
    exact ⟨_, .base hx no⟩
  | @push y z Y path edge fresh ih =>
    rcases mem_insert.mp hu with rfl | h
    · exact ⟨_, .push path edge fresh⟩
    · exact ih h

theorem take_chain (hx : x ∈ g.V) (no : x ∉ B)
    (path : Relation.ReflTransGen (exterior g B) x y) : ∃ W, Chain g B x y W := by
  induction path with
  | refl => exact ⟨_, .base hx no⟩
  | @tail y z _ edge ih =>
    obtain ⟨W, hW⟩ := ih
    by_cases hz : z ∈ W
    · exact hW.cut hz
    · exact ⟨_, .push hW edge hz⟩

theorem Chain.inside (path : Chain g B x y W) : W ⊆ g.V ∧ Disjoint W B ∧ x ∈ W ∧ y ∈ W := by
  induction path with
  | base hx no => simp [hx, no]
  | @push y z W _ edge _ ih =>
    obtain ⟨_, _, hz, no, _⟩ := edge
    exact ⟨insert_subset hz ih.1, disjoint_insert_left.mpr ⟨no, ih.2.1⟩,
      mem_insert_of_mem ih.2.2.1, mem_insert_self ..⟩

theorem Chain.to_start (path : Chain g B x y W) (hu : u ∈ W) : joined g W u x := by
  induction path generalizing u with
  | base _ _ => rw [mem_singleton.mp hu]; exact .refl
  | @push y z W path link _ ih =>
    rcases mem_insert.mp hu with rfl | h
    · have prev := path.inside.2.2.2
      exact .head ⟨mem_insert_self .., mem_insert_of_mem prev, adj.flip link.2.2.2.2⟩
        ((ih prev).extend (subset_insert ..))
    · exact (ih h).extend (subset_insert ..)

theorem Chain.after_deletion (path : Chain g B x y W) (hu : u ∈ W) (ne : u ≠ v) :
    joined g (W.erase v) u x ∨ joined g (W.erase v) u y := by
  induction path with
  | base _ _ => rw [mem_singleton.mp hu]; exact Or.inl .refl
  | @push y z W path edge fresh ih =>
    rcases mem_insert.mp hu with rfl | h
    · exact Or.inr .refl
    by_cases eq : z = v
    · subst v
      rw [erase_insert fresh]
      exact Or.inl (path.to_start h)
    have sub : W.erase v ⊆ (insert z W : Finset ℕ).erase v :=
      erase_subset_erase _ (subset_insert ..)
    rcases ih h with left|right
    · exact Or.inl (left.extend sub)
    · have live : y ∈ W.erase v := right.reverse.back (mem_erase.mpr ⟨ne, h⟩)
      exact Or.inr ((right.extend sub).tail
        ⟨sub live, mem_erase.mpr ⟨eq, mem_insert_self ..⟩, edge.2.2.2.2⟩)

theorem attach_connected (base : connectedOn g B) (sub : B ⊆ C)
    (access : ∀ u ∈ C, ∃ b ∈ B, joined g C u b) : connectedOn g C := by
  intro u hu v hv
  obtain ⟨p, hp, a⟩ := access u hu
  obtain ⟨q, hq, b⟩ := access v hv
  exact a.trans ((joined.extend (base p hp q hq) sub).trans b.reverse)


theorem Chain.attach (path : Chain g B x y W) (hp : p ∈ B) (link : adj g x p)
    (hc : connectedOn g B) (sub : B ⊆ C) (sw : W ⊆ C)
    (parts : C ⊆ B ∪ W) : connectedOn g C := by
  apply attach_connected hc sub
  intro u hu
  rcases mem_union.mp (parts hu) with h|h
  · exact ⟨u,h,.refl⟩
  · exact ⟨p, hp, ((path.to_start h).extend sw).tail
      ⟨sw path.inside.2.2.1, sub hp, link⟩⟩

def unseparated (g : Graph) (B : Finset ℕ) : Prop :=
  2 ≤ B.card ∧ B ⊆ g.V ∧ connectedOn g B ∧ ∀ v ∈ B, connectedOn g (B.erase v)

theorem block.base (hb : block g B) : unseparated g B :=
  ⟨le_trans (by decide : 2 ≤ 3) hb.1,hb.2⟩

theorem ear_block (hb : unseparated g B) (path : Chain g B x y W)
    (hp : p ∈ B) (hq : q ∈ B) (ne : p ≠ q) (left : adj g x p) (right : adj g y q) :
    block g (B ∪ W) := by
  obtain ⟨sub, dis, hx, hy⟩ := path.inside
  have whole := path.attach hp left hb.2.2.1 (C := B ∪ W)
    subset_union_left subset_union_right (Subset.refl _)
  have big : 3 ≤ (B ∪ W).card := by
    have one := card_pos.mpr (show W.Nonempty from ⟨x,hx⟩)
    have two := hb.1
    rw [card_union_of_disjoint dis.symm]; omega
  refine ⟨big, union_subset hb.2.1 sub,
    whole, ?_⟩
  intro v _
  let L := (B ∪ W).erase v
  have leW : W.erase v ⊆ L := erase_subset_erase _ subset_union_right
  by_cases inside : v ∈ B
  · have leB : B.erase v ⊆ L := erase_subset_erase _ subset_union_left
    have live : W ⊆ L := by
      intro a ha
      exact mem_erase.mpr ⟨fun eq => disjoint_left.mp dis ha (eq ▸ inside), mem_union_right _ ha⟩
    apply attach_connected (hb.2.2.2 _ inside) leB
    intro u hu
    obtain ⟨uv, h⟩ := mem_erase.mp hu
    rcases mem_union.mp h with ub|uw
    · exact ⟨u, mem_erase.mpr ⟨uv, ub⟩, .refl⟩
    have start := (path.to_start uw).extend live
    by_cases pv : p = v
    · have qlive : q ∈ B.erase v := mem_erase.mpr ⟨by exact pv ▸ Ne.symm ne, hq⟩
      have last : joined g L u y := start.trans ((path.to_start hy).reverse.extend live)
      exact ⟨q, qlive, last.tail ⟨live hy, leB qlive, right⟩⟩
    · have plive : p ∈ B.erase v := mem_erase.mpr ⟨pv, hp⟩
      exact ⟨p, plive, start.tail ⟨live hx, leB plive, left⟩⟩
  · have leB : B ⊆ L := fun a ha =>
      mem_erase.mpr ⟨fun eq => inside (eq ▸ ha), mem_union_left _ ha⟩
    apply attach_connected hb.2.2.1 leB
    intro u hu
    obtain ⟨uv, h⟩ := mem_erase.mp hu
    rcases mem_union.mp h with ub|uw
    · exact ⟨u, ub, .refl⟩
    have keep : u ∈ W.erase v := mem_erase.mpr ⟨uv, uw⟩
    rcases path.after_deletion uw uv with a|a
    · exact ⟨p, hp, (a.extend leW).tail ⟨leW (a.reverse.back keep), leB hp, left⟩⟩
    · exact ⟨q, hq, (a.extend leW).tail ⟨leW (a.reverse.back keep), leB hq, right⟩⟩

theorem same_contact {N : Network} (maximal : maximalBlob N B)
    (start : x ∈ N.V) (outside : x ∉ B)
    (path : Relation.ReflTransGen (exterior N.toGraph B) x y)
    (hp : p ∈ B) (hq : q ∈ B) (left : adj N.toGraph x p) (right : adj N.toGraph y q) :
    p = q := by
  by_contra ne
  obtain ⟨W, chain⟩ := take_chain start outside path
  have eq := maximal.2 _ (ear_block maximal.1.base chain hp hq ne left right) subset_union_left
  have hx : x ∈ B ∪ W := mem_union_right _ chain.inside.2.2.1
  exact outside (eq ▸ hx)

end AllLevelsAPX
