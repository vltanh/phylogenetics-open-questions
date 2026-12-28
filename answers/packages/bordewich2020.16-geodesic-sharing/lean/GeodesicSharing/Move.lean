module
public import GeodesicSharing.Potentials
@[expose] public noncomputable section
namespace GeodesicSharing
open scoped NNReal ENNReal Classical
open Finset

variable {x y : V} {G H : Network} {f r : V → Point} {n : Point → V} {w : Edge → ℝ≥0}

def Safe (f : V → Point) (w : Edge → ℝ≥0) (G : Network) :=
  ∀ e ∈ G, Close (f e.1) (f e.2.1) (w e)

def bill (w : Edge → ℝ≥0) (G : Network) := ∑ e ∈ G, w e

theorem Trace.send (p : Trace x y G) (l : V → V)
    (h : ∀ e ∈ G, WalkLen H (l e.1) (l e.2.1) (w e)) :
    WalkLen H (l x) (l y) (bill w G) := by
  induction p with
  | nil => simp [bill];exact .nil _
  | @step x y z S e i j _ ih =>
    have a := h e (mem_insert_self ..)
    have b := ih fun u m => h u (mem_insert_of_mem m)
    rw [show bill w (insert e S) = w e + bill w S from sum_insert j]
    rcases i with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact a.add b
    exact a.rev.add b

theorem move (h : Safe f w G) (n : Point → V)
    (k : ∀ v ∈ vertices G, r (n (f v)) = f v) :
    ∃ H, Positive H ∧ Fits r H ∧ mass H ≤ bill w G ∧ (vertices H).card ≤ (vertices G).card ∧
      ∀ e ∈ G, WalkLen H (n (f e.1)) (n (f e.2.1)) (w e) := by
  let A := G.filter fun e => 0 < w e
  let l := fun e : Edge => (n (f e.1),n (f e.2.1),w e)
  let H := A.image l
  have hk (e) (m : e ∈ G) : e.1 ∈ vertices G ∧ e.2.1 ∈ vertices G :=
    ⟨mem_vertices.mpr ⟨e,m,.inl rfl⟩,mem_vertices.mpr ⟨e,m,.inr rfl⟩⟩
  refine ⟨H,?_,?_,?_,?_,?_⟩
  · intro u m
    obtain ⟨e,i,rfl⟩ := mem_image.mp m
    exact (mem_filter.mp i).2
  · intro u m
    obtain ⟨e,i,rfl⟩ := mem_image.mp m
    have j := (mem_filter.mp i).1
    change Close (r (n (f e.1))) (r (n (f e.2.1))) (w e)
    rw [k _ (hk _ j).1,k _ (hk _ j).2]
    exact h _ j
  · calc
      mass H ≤ ∑ e ∈ A, (l e).2.2 := sum_image_le_of_nonneg fun _ _ => bot_le
      _ ≤ bill w G := sum_le_sum_of_subset (filter_subset _ _)
  · apply le_trans _ (card_image_le (f := n ∘ f) (s := vertices G))
    apply card_le_card
    intro z m
    obtain ⟨u,i,j⟩ := mem_vertices.mp m
    obtain ⟨e,t,rfl⟩ := mem_image.mp i
    have a := hk _ (mem_filter.mp t).1
    exact j.elim (fun b => mem_image.mpr ⟨_,a.1,b⟩) (fun b => mem_image.mpr ⟨_,a.2,b⟩)
  intro e i
  rcases eq_or_lt_of_le (show 0 ≤ w e from bot_le) with t|t
  · have j := h _ i
    rw [← t] at j ⊢
    rw [j.zero]
    exact .nil _
  exact .single (.inl (mem_image.mpr ⟨e,mem_filter.mpr ⟨i,t⟩,rfl⟩))

theorem realized_walk {d : Dist} {E : Finset Pair} (h : realizes d E G)
    {p : Pair} (m : p ∈ E) : WalkLen G p.1 p.2 (d p.1 p.2) := by
  obtain ⟨S,s,t,eq⟩ := trace_of_dist (h.2.2 _ m)
  rw [← eq]
  exact t.walk s

theorem direct {X : Finset V} {d : Dist} {E : Finset Pair} (hd : validMetric X d)
    (s : E ⊆ pairs X) : ∃ G, realizes d E G := by
  let G := E.image fun p => (p.1,p.2,d p.1 p.2)
  have fits : Fits (place X d) G := by
    intro e m
    obtain ⟨p,i,rfl⟩ := mem_image.mp m
    exact hd.fits (mem_pairs.mp (s i)).1 (mem_pairs.mp (s i)).2.1
  refine ⟨G,realize_of_walks ?_ (fun _ _ _ j => fits.lower hd (terminals_sub s j) rfl rfl) ?_⟩
  · intro e m
    obtain ⟨p,i,rfl⟩ := mem_image.mp m
    exact hd.lt (mem_pairs.mp (s i)).1 (mem_pairs.mp (s i)).2.1 (pair_ne (s i))
  intro p i
  exact .single (.inl (mem_image.mpr ⟨p,i,rfl⟩))

end GeodesicSharing
