module
public import CrossingDeletion.Prices
@[expose] public noncomputable section
namespace CrossingDeletion
open scoped Classical
open Finset
variable {s t : Word} {ka kb K i j u v : ℕ} {ps : List Pair} {p q : Pair}

variable {E : Finset Pair} {a b : List ℕ} {D U : Finset ℕ}

variable {f g : ℕ → Option ℕ} {X Y : Finset ℕ}

open Sum

def solves (s t : Word) (ka kb : ℕ) (hs : Valid s) (ht : Valid t) :=
  let G := network s t (ka+kb) hs ht
  ∃ a, G.fits (points s t) a ∧ limits ka kb (G.bill (points s t) a)

theorem graph_criterion (s t : Word) (ka kb : ℕ) (hs : Valid s) (ht : Valid t) :
    Feasible s t ka kb ↔ solves s t ka kb hs ht := by
  rw [band_criterion s t ka kb hs ht]
  have l (i) : inl i ∈ points s t ↔ i ∈ s.pos := by simp [points]
  have r (i) : inr i ∈ points s t ↔ i ∈ t.pos := by simp [points]
  constructor
  · rintro ⟨f,g,X,Y,h⟩
    obtain ⟨c,d,e⟩ := h.left.decorate
    obtain ⟨a,b,m⟩ := h.right.decorate
    let A := Sum.elim (decorated s f X) (decorated t g Y)
    have bridge (i) (hi : i ∈ s.pos) (j) (hj : j ∈ t.pos)
        (z : near (ka+kb) (s.pos.idxOf i) (t.pos.idxOf j)) :
        between s t i j (A (inl i)) (A (inr j)) := by
      simpa [between,A,decorated,hi,hj] using h.across i hi j hj z
    refine ⟨A,⟨?_,?_⟩,(prices s t ka kb hs ht A).mpr ⟨h.left.budget,h.right.budget,c,a⟩⟩
    · rintro (i|j) p
      · exact d _ ((l _).mp p)
      exact b _ ((r _).mp p)
    rintro (i|i) p (j|j) q z
    · exact e _ ((l _).mp p) _ ((l _).mp q) z
    · exact bridge _ ((l _).mp p) _ ((r _).mp q) z
    · exact bridge _ ((l _).mp q) _ ((r _).mp p) z
    exact m _ ((r _).mp p) _ ((r _).mp q) z
  rintro ⟨a,ha,h⟩
  obtain ⟨c,d,e,m⟩ := (prices s t ka kb hs ht a).mp h
  refine ⟨_,_,_,_,to_side c e (fun i hi => ha.1 _ ((l i).mpr hi))
    (fun i hi j hj => ha.2 _ ((l i).mpr hi) _ ((l j).mpr hj)),
    to_side d m (fun i hi => ha.1 _ ((r i).mpr hi))
    (fun i hi j hj => ha.2 _ ((r i).mpr hi) _ ((r j).mpr hj)),?_⟩
  intro i hi j hj z
  rw [paid_iff hi,paid_iff hj]
  exact ha.2 _ ((l i).mpr hi) _ ((r j).mpr hj) z

theorem palette_card (s t : Word) (K i : ℕ) :
    (palette s t K i).card ≤ 2 * (options s t K i).card + 1 := by
  refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
  rw [two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)

theorem graph_size (s t : Word) (K : ℕ) (hs : Valid s) (ht : Valid t)
    (x : Point) (hx : x ∈ points s t) :
    let G := network s t K hs ht
    (G.dom x).card ≤ 4*K+3 ∧ ((points s t).filter (G.adj x)).card ≤ 6*K+3 := by
  cases x with
  | inl i =>
    have bound := local_bounds s t K i hs (by simpa [points] using hx)
    refine ⟨(palette_card s t K i).trans bound.2,?_⟩
    have eq : (points s t).filter ((network s t K hs ht).adj (inl i)) =
        (withinWord s K i).disjSum (otherWord s t K i) := by
      ext p
      rw [mem_filter]
      cases p <;> simp [network,points,joined,withinWord,otherWord,window,near,and_comm]
    rw [eq,card_disjSum]; exact bound.1
  | inr i =>
    have bound := local_bounds t s K i ht (by simpa [points] using hx)
    refine ⟨(palette_card t s K i).trans bound.2,?_⟩
    have eq : (points s t).filter ((network s t K hs ht).adj (inr i)) =
        (otherWord t s K i).disjSum (withinWord t K i) := by
      ext p
      rw [mem_filter]
      cases p <;> simp [network,points,joined,withinWord,otherWord,window,near]
    rw [eq,card_disjSum,add_comm]; exact bound.1

end CrossingDeletion
