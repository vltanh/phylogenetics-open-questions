module

public import MasnHardness.Network

set_option autoImplicit false

@[expose] public section

namespace MasnHardnessChallenge
noncomputable section
open Finset
open scoped Classical

variable {V α : Type} [Fintype V] [DecidableEq V]
  {D : V → Prop} {o i : V → Finset V} {x y : V}

def verticesOf (D : V → Prop) := univ.filter D
def arrowsOf (D : V → Prop) (o : V → Finset V) :=
  (univ : Finset (V × V)).filter fun e => D e.2 ∧ e.2 ∈ o e.1

lemma arrows_iff : (x,y) ∈ arrowsOf D o ↔ D y ∧ y ∈ o x := by simp [arrowsOf]

def active (D : V → Prop) (o : V → Finset V) (x : V) := (o x).filter D

lemma local_in (eq : ∀ x y, y ∈ o x ↔ x ∈ i y) (m : D x) :
    (incoming (arrowsOf D o) x).card = (i x).card := by
  have h : incoming (arrowsOf D o) x = (i x).image (fun u => (u,x)) := by
    ext ⟨u,v⟩
    simp [incoming,arrows_iff,eq]
    grind
  rw [h,card_image_of_injective]
  exact fun _ _ h => (Prod.mk.inj h).1

lemma local_out (D : V → Prop) (o : V → Finset V) (x : V) :
    (outgoing (arrowsOf D o) x).card = (active D o x).card := by
  have h : outgoing (arrowsOf D o) x = (active D o x).image (Prod.mk x) := by
    ext ⟨u,v⟩
    simp [outgoing,arrows_iff,active]
    grind
  rw [h,card_image_of_injective]
  exact fun _ _ h => (Prod.mk.inj h).2

structure Blueprint (V α : Type) [Fintype V] [DecidableEq V] where
  use : V → Prop
  up : V → Finset V
  dn : V → Finset V
  rank : V → ℕ
  mark : V → Option α
  root : V
  eq : ∀ x y, y ∈ dn x ↔ x ∈ up y
  closed : ∀ x y, use y → x ∈ up y → use x
  lower : ∀ x y, y ∈ dn x → rank x < rank y
  rootUsed : use root
  rootIn : (up root).card = 0
  inDegree : ∀ x, use x → x ≠ root → 1 ≤ (up x).card ∧ (up x).card ≤ 2
  outDegree : ∀ x, use x → (active use dn x).card ≤ 2
  sink : ∀ x, (∃ a, mark x = some a) ↔ use x ∧ (active use dn x).card = 0
  distinct : ∀ {x y a}, mark x = some a → mark y = some a → x = y
  reduced : ∀ x, use x → (up x).card = 1 → (active use dn x).card ≠ 1

variable (B : Blueprint V α)

lemma Blueprint.from_root (x : V) (m : B.use x) :
    Relation.ReflTransGen (fun u v => (u,v) ∈ arrowsOf B.use B.dn) B.root x := by
  by_cases e : x = B.root
  · subst x
    exact .refl
  obtain ⟨y,k⟩ := card_pos.mp (B.inDegree x m e).1
  have t := (B.eq y x).mpr k
  exact (from_root y (B.closed y x m k)).tail (arrows_iff.mpr ⟨m,t⟩)
termination_by B.rank x
decreasing_by exact B.lower y x t

def Blueprint.graph : Network V α where
  vertices := verticesOf B.use
  arcs := arrowsOf B.use B.dn
  root := B.root
  label := B.mark
  root_mem := mem_filter.mpr ⟨mem_univ _,B.rootUsed⟩
  arc_closed := by
    rintro ⟨x,y⟩ e
    obtain ⟨m,t⟩ := arrows_iff.mp e
    exact ⟨mem_filter.mpr ⟨mem_univ _,B.closed x y m ((B.eq _ _).mp t)⟩,
      mem_filter.mpr ⟨mem_univ _,m⟩⟩
  acyclic := by
    intro x g
    have t : ∀ {a b}, Relation.TransGen (fun u v => (u,v) ∈ arrowsOf B.use B.dn) a b →
        B.rank a < B.rank b := by
      intro a b p
      induction p with
      | single e => exact B.lower _ _ (arrows_iff.mp e).2
      | tail _ e ih => exact ih.trans (B.lower _ _ (arrows_iff.mp e).2)
    exact (t g).false
  rooted := fun x m => B.from_root x (mem_filter.mp m).2
  root_indegree := (local_in B.eq B.rootUsed).trans B.rootIn
  bounded_indegree := by
    intro x m h
    rw [local_in B.eq (mem_filter.mp m).2]
    exact B.inDegree _ (mem_filter.mp m).2 h
  bounded_outdegree := fun _ m => (local_out _ _ _).trans_le (B.outDegree _ (mem_filter.mp m).2)
  sink_iff := by
    intro x
    rw [local_out,verticesOf,mem_filter,and_iff_right (mem_univ _)]
    exact B.sink x
  distinct_labels := B.distinct

lemma Blueprint.isReduced : IsReduced B.graph := by
  intro x m e g
  have k : B.use x := (mem_filter.mp m).2
  exact B.reduced _ k ((local_in B.eq k).symm.trans e) ((local_out _ _ _).symm.trans g)

end
end MasnHardnessChallenge
