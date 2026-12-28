module

public import MarkedSplits.Switch

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace MarkedSplits

variable {P Q : Profile} {H J : Coloured} {X Y : Finset ℕ} {G : Graph}
  {A B : Finset Arc} {a b c d p q u v w z : V} {e : Arc}
variable {x : ℕ}

theorem live_sub (A : Finset Arc) (X : Finset ℕ) : live A X ⊆ A := filter_subset _ _

theorem live_path (h : reaches A v w) (hx : x ∈ X) (hw : reaches A w (.inl x)) :
    reaches (live A X) v w := by
  induction h with
  | refl => exact .refl
  | @tail a b _ he ih =>
    exact (ih (hw.head he)).tail (mem_filter.mpr ⟨he,x,hx,hw⟩)

theorem live_tip (h : reaches A v (.inl x)) (hx : x ∈ X) :
    reaches (live A X) v (.inl x) := live_path h hx .refl

theorem spanning.support (ha : spanning G A)
    (hend : ∀ e ∈ G.arcs, e.1 ∈ G.vertices ∧ e.2 ∈ G.vertices)
    (he : e ∈ live A X) :
    (pre (live A X) e.2).card = 1 ∧ reaches (live A X) G.root e.1 ∧
      ∃ y ∈ X, reaches (live A X) e.2 (.inl y) := by
  obtain ⟨hm,y,hy,ht⟩ := mem_filter.mp he
  have hpos := card_pos.mpr ⟨e.1,mem_pre.mpr (show (e.1,e.2) ∈ live A X from he)⟩
  have hle := (card_le_card (pre_mono (live_sub A X) e.2)).trans (ha.2.1 e.2)
  refine ⟨by omega,?_,y,hy,live_tip ht hy⟩
  exact live_path (ha.2.2 e.1 (hend _ (ha.1 hm)).1) hy (ht.head hm)

theorem thin.suffix (ht : thin B) (hs : A ⊆ B) (hz : top B u)
    (hp : reaches A u v) (hq : reaches B w v) : reaches A w v := by
  induction hp with
  | refl =>
    have he := hq.eq_of_top hz
    rw [he]; exact .refl
  | @tail a b _ he ih =>
    rcases Relation.ReflTransGen.cases_tail hq with h|⟨c,hc,he'⟩
    · rw [h]; exact .refl
    obtain rfl := ht.parent (hs he) he'
    exact (ih hc).tail he

theorem reaches.map (f : V → V) (hm : ∀ x y, (x,y) ∈ A → reaches B (f x) (f y))
    (h : reaches A a b) : reaches B (f a) (f b) := by
  induction h with
  | refl => exact .refl
  | tail _ he ih => exact ih.trans (hm _ _ he)

theorem compact.split_live (hc : compact P H) {i : Fin 4} (hs : H.paths i ⊆ A)
    (p c u : V) (n : ℕ) : splitArc (H.paths i) p c u ⊆
      live (extendImage A p c u (.inl n)) (insert n P.taxa) := by
  let B := extendImage A p c u (.inl n)
  have old {e : Arc} (he : e ∈ H.paths i) :
      ∃ x ∈ insert n P.taxa, reaches B e.2 (.inl x) := by
    obtain ⟨x,hx,hp⟩ := (hc.image i he).2.2
    exact ⟨x,mem_insert_of_mem hx,
      old_path_in_marked_image _ _ _ _ _ _ _ (hp.mono hs)⟩
  intro e he
  refine mem_filter.mpr ⟨split_extension hs _ _ _ _ he,?_⟩
  unfold splitArc at he
  split at he
  next hp =>
    rcases mem_insert.mp he with rfl|he
    · exact ⟨n,mem_insert_self _ _,reaches.one (mem_insert_of_mem (mem_insert_self _ _))⟩
    rcases mem_insert.mp he with rfl|he
    · exact old (e := (p,c)) hp
    exact old (mem_erase.mp he).2
  exact old he

theorem marker_stem (A : Finset Arc) (p c u : V) (n : ℕ) (X : Finset ℕ) :
    let B := live (extendImage A p c u (.inl n)) (insert n X)
    (p,u) ∈ B ∧ (u,.inl n) ∈ B := by
  have h : (u,.inl n) ∈ extendImage A p c u (.inl n) := mem_insert_of_mem (mem_insert_self _ _)
  exact ⟨mem_filter.mpr ⟨mem_insert_self _ _,n,mem_insert_self _ _,reaches.one h⟩,
    mem_filter.mpr ⟨h,n,mem_insert_self _ _,.refl⟩⟩

end MarkedSplits
