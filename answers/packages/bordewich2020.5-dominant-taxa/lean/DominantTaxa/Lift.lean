module
public import DominantTaxa.Block
@[expose] public noncomputable section
namespace DominantTaxa
open Finset Relation
open scoped Classical
variable {X Y V W B C D : Nodes} {a b c u v w x y z r s k : ℕ} {E F G : Arcs}
  {L : ℕ → ℕ} {P : Table} {H : ℕ → Prop}

theorem Block.subdivide (h : Block F B) (l : x ∉ B) (i : u ∈ B) (j : v ∈ B)
    (e : (u,x) ∈ E) (f : (x,v) ∈ E) (ne : u ≠ v)
    (p : ∀ a b, (a,b) ∈ F → (a,b) ∈ E ∨ (a = u ∧ b = v)) :
    Block E (insert x B) := by
  have join (D : Nodes) (q : connectedOn F D) (m : u ∈ D ∨ v ∈ D) :
      connectedOn E (insert x D) := by
    apply connected_iff.mpr
    intro H t
    have a : flat F D H := by
      intro a r b s k
      have aa : a ∈ insert x D := mem_insert_of_mem r
      have bb : b ∈ insert x D := mem_insert_of_mem s
      rcases p _ _ k with z|⟨rfl,rfl⟩
      · exact t _ aa _ bb z
      exact (t _ aa x (mem_insert_self _ _) e).trans (t _ (mem_insert_self _ _) _ bb f)
    have b := connected_iff.mp q _ a
    have c (y) (r : y ∈ insert x D) : H y ↔ H x := by
      rcases mem_insert.mp r with rfl|r
      · rfl
      rcases m with z|z
      · exact (b _ r _ z).trans (t _ (mem_insert_of_mem z) _ (mem_insert_self _ _) e)
      exact (b _ r _ z).trans (t _ (mem_insert_self _ _) _ (mem_insert_of_mem z) f).symm
    exact fun _ r _ s => (c _ r).trans (c _ s).symm
  refine ⟨h.large.trans (card_le_card (subset_insert _ _)),join B h.conn (.inl i),?_⟩
  intro y a
  by_cases z : y = x
  · subst y
    rw [erase_insert l]
    apply connected_iff.mpr
    intro H t
    apply h.bridge (u := u) (v := v)
    exact fun a r b s k => (p _ _ k).imp (t _ r _ s) id
  rw [erase_insert_of_ne (Ne.symm z)]
  apply join _ (h.without _)
  by_cases o : u = y
  · exact .inr (mem_erase.mpr ⟨fun t => ne (o.trans t.symm),j⟩)
  exact .inl (mem_erase.mpr ⟨o,i⟩)

theorem cap.lift (t : cap V E k) (_q : W ⊆ V)
    (m : ∀ x ∈ W, (parents F x).card = 2 → (parents E x).card = 2)
    (l : ∀ B ⊆ W, Block F B → ∃ D, B ⊆ D ∧ D ⊆ V ∧ Block E D) :
    cap W F k := by
  intro B i j a b
  obtain ⟨D,o,p,r⟩ := l B i ⟨j,a,b⟩
  apply le_trans _ (t.on p r)
  apply card_le_card
  intro x h
  obtain ⟨y,z⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨o y,m x (i y) z⟩

theorem cap.delete (t : cap V E k) (q : W ⊆ V)
    (m : ∀ x ∈ W, (parents F x).card = 2 → (parents E x).card = 2)
    (sub : F ⊆ E) : cap W F k :=
  t.lift q m fun B h b => ⟨B,Subset.refl _,h.trans q,b.mono (fun _ _ _ _ => @sub _)⟩

theorem cap.bypass (t : cap V E k) (d : x ∈ V)
    (m : ∀ z ∈ V.erase x, (parents F z).card = 2 → (parents E z).card = 2)
    (e : (u,x) ∈ E) (f : (x,v) ∈ E) (ne : u ≠ v)
    (p : ∀ a b, (a,b) ∈ F → (a,b) ∈ E ∨ (a = u ∧ b = v)) :
    cap (V.erase x) F k := by
  apply t.lift (erase_subset _ _) m
  intro B i z
  have l := i.trans (erase_subset _ _)
  by_cases y : u ∈ B ∧ v ∈ B
  · exact ⟨_,subset_insert _ _,insert_subset d l,
      z.subdivide (fun h => (mem_erase.mp (i h)).1 rfl) y.1 y.2 e f ne p⟩
  exact ⟨B,Subset.refl _,l,z.mono (fun a j b h g => (p a b g).resolve_right
    fun o => y ⟨o.1 ▸ j,o.2 ▸ h⟩)⟩

end DominantTaxa
