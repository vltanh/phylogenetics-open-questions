module

public import LevelOneCover.General

set_option autoImplicit false

@[expose] public section

namespace LevelOneCover
open Finset Network

private lemma retained {N : Network} {b : Bool} {S : List Pair} (h : N.Phylo)
    (r : (advanceAll b N S).arcs = ∅) :
    (advanceAll b N S).root ∈ N.leaves := by
  induction S generalizing N with
  | nil =>
    rw [advance_nil] at r ⊢
    simp [empty_leaves r]
  | cons p S ih => exact h.sub b p (ih (h.play b p) r)

/-- `thm:batch` -/
theorem shared_survivor (b : Bool) (N : Network) (S : List Pair) (x : ℕ)
    (h : N.Phylo) (s : Row b N S) (m : x ∈ N.leaves) :
    ∃ I, Row b N I ∧ (advanceAll b N I).root = x ∧
      ∀ T : Network, T.Phylo → (advanceAll b T S).arcs = ∅ → (advanceAll b T S).root = x →
        (advanceAll b T I).arcs = ∅ ∧ (advanceAll b T I).root = x := by
  induction S generalizing N with
  | nil => exact ⟨[],s,empty_root s.2.2 m,fun _ _ e l => ⟨e,l⟩⟩
  | cons p S ih =>
    obtain ⟨_,slot⟩ := s.first
    by_cases d : x ∈ (advance b N p).leaves
    · obtain ⟨I,w,e,f⟩ := ih _ (h.play b p) (s.tail h) d
      exact ⟨p::I,w.cons h (slot.changes h),e,fun _ t => f _ (t.play b p)⟩
    obtain ⟨I,w,e⟩ := s.designate h m
    refine ⟨I,w,e,?_⟩
    intro T t hit ends
    have z : T.arcs = ∅ := by
      by_contra active
      rw [advance_cons] at hit ends
      have y : x ∈ (advance b T p).leaves := ends ▸ retained (t.play b p) hit
      by_cases q : (advance b T p).arcs = ∅
      · obtain ⟨_,a⟩ := (advance_cases T p).resolve_left (fun z => active (z ▸ q))
        have eq := (empty_root q y).symm.trans (empty_root q (a.keep t a.second a.ne.symm))
        exact d (eq.symm ▸ slot.keep h slot.second slot.ne.symm)
      exact d ((s.tail h).lost (h.play b p) (t.play b p) hit q y)
    rw [tip_of_empty z,tip_walk] at ends
    rw [tip_of_empty z,tip_walk]
    exact ⟨rfl,ends⟩

/-- `thm:batch` -/
theorem aligned_size (b : Bool) (N : Network) (h : N.Phylo)
    (F : Finset (List Pair)) (r : ∀ S ∈ F, Row b N S)
    (f : ∀ T, N.Shows T → ∃ S ∈ F, (advanceAll b T S).arcs = ∅) :
    ∃ G : Finset (List Pair), G.card ≤ F.card * N.leaves.card ∧
      (∀ I ∈ G, Row b N I) ∧ ∀ T, N.Shows T → ∃ I ∈ G,
        (advanceAll b T I).arcs = ∅ ∧ (advanceAll b N I).root = (advanceAll b T I).root := by
  classical
  have each : ∀ z ∈ F ×ˢ N.leaves,
      ∃ I, Row b N I ∧ (advanceAll b N I).root = z.2 ∧
        ∀ T : Network, T.Phylo → (advanceAll b T z.1).arcs = ∅ →
          (advanceAll b T z.1).root = z.2 →
          (advanceAll b T I).arcs = ∅ ∧ (advanceAll b T I).root = z.2 :=
    fun z m => shared_survivor b N z.1 z.2 h (r _ (mem_product.mp m).1) (mem_product.mp m).2
  choose! g hg using each
  refine ⟨(F ×ˢ N.leaves).image g,card_image_le.trans (card_product _ _).le,?_,?_⟩
  · intro I i
    obtain ⟨z,hz,rfl⟩ := mem_image.mp i
    exact (hg z hz).1
  intro T d
  obtain ⟨S,s,e⟩ := f T d
  have m : (S,(advanceAll b T S).root) ∈ F ×ˢ N.leaves :=
    mem_product.mpr ⟨s,d.2.2.1 (retained d.1 e)⟩
  obtain ⟨_,w,u⟩ := hg _ m
  obtain ⟨a,c⟩ := u T d.1 e rfl
  exact ⟨_,mem_image_of_mem g m,a,w.trans c.symm⟩

/-- `thm:batch` -/
theorem aligned_lower (b : Bool) (N : Network) (h : N.Phylo)
    (G : Finset (List Pair)) (f : ∀ T, N.Shows T → ∃ I ∈ G,
      (advanceAll b T I).arcs = ∅ ∧ (advanceAll b N I).root = (advanceAll b T I).root) :
    N.leaves.card ≤ G.card := by
  have sub : N.leaves ⊆ G.image (fun I => (advanceAll b N I).root) := by
    intro x hx
    obtain ⟨I,i,_,w⟩ := f _ ((h.tip hx).shows h)
    rw [tip_walk] at w
    exact mem_image.mpr ⟨I,i,w⟩
  exact (card_le_card sub).trans card_image_le

end LevelOneCover
