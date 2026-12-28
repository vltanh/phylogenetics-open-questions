module

public import MasnHardness.Directions
public import MasnHardness.Network

set_option autoImplicit false

@[expose] public section

namespace MasnHardnessChallenge
noncomputable section
open Finset
open scoped Classical

variable {q t : ℕ} {x y z : Point q t}
open Point

lemma grid_edge : (x,y) ∈ grid q t ↔ y ∈ output x := by simp [grid]

lemma source_edge : (x,y) ∈ grid q t ↔ x ∈ sources y := grid_edge.trans ⟨from_output,to_output⟩

lemma output_size (x : Point q t) :
    (outgoing (grid q t) x).card = (output x).card := by
  have eq : outgoing (grid q t) x = (output x).image (Prod.mk x) := by
    ext ⟨u,v⟩
    simp [outgoing,grid_edge]
    grind
  rw [eq,card_image_of_injective]
  exact fun _ _ h => (Prod.mk.inj h).2

lemma sources_size (x : Point q t) :
    (incoming (grid q t) x).card = (sources x).card := by
  have eq : incoming (grid q t) x = (sources x).image (fun u => (u,x)) := by
    ext ⟨u,v⟩
    simp [incoming,source_edge]
    grind
  rw [eq,card_image_of_injective]
  exact fun _ _ h => (Prod.mk.inj h).1

lemma board_out (hq : 0 < q) (x : Point q t) :
    ((∃ a, x = tip a) ∧ (output x).card = 0) ∨
    ((∃ c j i, x = column c j i) ∧ (output x).card = 1) ∨ (output x).card = 2 := by
  cases x with
  | tip a => exact Or.inl ⟨⟨_,rfl⟩,rfl⟩
  | column => exact Or.inr (Or.inl ⟨⟨_,_,_,rfl⟩,card_singleton _⟩)
  | spine i =>
    refine Or.inr (Or.inr ?_)
    by_cases h : i.val < q <;> simp [output,Point.next,h]
  | trail i =>
    refine Or.inr (Or.inr ?_)
    by_cases h : i.val < t <;> simp [output,Point.follow,h]
  | row i c j =>
    refine Or.inr (Or.inr ?_)
    by_cases h : j.val < q
    · simp [output,Point.via,h]
    · have ne : column c j i ≠ (column c i 0 : Point q t) := by
        intro e
        obtain ⟨_,rfl,rfl⟩ := column.inj e
        exact h hq
      simp only [output,Point.via,h,ite_false,card_insert_of_notMem,
        mem_singleton,ne,not_false_eq_true,card_singleton]
  | _ =>
    refine Or.inr (Or.inr ?_)
    simp [output]

lemma column_size (hq : 0 < q) (c : Axis) (j i : Slot q) :
    (sources (column c j i : Point q t)).card = 2 := by
  by_cases h : i = 0
  · subst i
    have ne : row 0 c j ≠ (row j c (Fin.last q) : Point q t) := by
      intro e
      obtain ⟨rfl,_,g⟩ := row.inj e
      exact hq.ne (congrArg Fin.val g)
    rw [sources,ite_eq_left rfl,card_pair ne]
  · simp [sources,h]

lemma board_in (hq : 0 < q) (h : x ≠ spine 0) : (sources x).card = 1 ∨ (sources x).card = 2 := by
  cases x with
  | column c j i => exact Or.inr (column_size hq c j i)
  | spine i =>
    have e : i ≠ 0 := fun e => h (congrArg spine e)
    simp [sources,e]
  | tip a => cases a <;> simp [sources]
  | _ => simp [sources]

lemma board_reach (hq : 0 < q) (x : Point q t) :
    Relation.ReflTransGen (fun i j => (i,j) ∈ grid q t) (spine 0) x := by
  by_cases h : x = spine 0
  · subst x
    exact .refl
  have hg : 0 < (sources x).card := by have := board_in hq h; omega
  obtain ⟨y,hy⟩ := card_pos.mp hg
  exact (board_reach hq y).tail (source_edge.mpr hy)
termination_by height x
decreasing_by exact rise (to_output hy)

lemma board_label {a : Token q t} : boardMark x = some a ↔ x = tip a := by
  cases x <;> simp [boardMark]

def board (hq : 0 < q) (t : ℕ) : Network (Point q t) (Token q t) where
  vertices := univ
  arcs := grid q t
  root := spine 0
  label := boardMark
  root_mem := mem_univ _
  arc_closed := fun _ _ => ⟨mem_univ _,mem_univ _⟩
  acyclic := by
    intro x h
    have f : ∀ {u v}, Relation.TransGen (fun i j => (i,j) ∈ grid q t) u v → height u < height v := by
      intro u v e
      induction e with
      | single e => exact rise (grid_edge.mp e)
      | tail _ e ih => exact ih.trans (rise (grid_edge.mp e))
    exact (f h).false
  rooted := fun v _ => board_reach hq v
  root_indegree := by rw [sources_size]; simp [sources]
  bounded_indegree := by
    intro x _ n
    rw [sources_size]
    have := board_in hq n
    omega
  bounded_outdegree := by
    intro x _
    rw [output_size]
    have := board_out hq x
    omega
  sink_iff := by
    intro x
    rw [output_size,and_iff_right (mem_univ _)]
    constructor
    · rintro ⟨a,h⟩
      obtain rfl := board_label.mp h
      rfl
    · intro e
      rcases board_out hq x with ⟨⟨a,rfl⟩,_⟩|⟨_,g⟩|g
      · exact ⟨_,rfl⟩
      · omega
      · omega
  distinct_labels := fun h k => (board_label.mp h).trans (board_label.mp k).symm

lemma board_reduced (hq : 0 < q) (t : ℕ) : IsReduced (board hq t) := by
  intro x _ h g
  change (incoming (grid q t) x).card = 1 at h
  change (outgoing (grid q t) x).card = 1 at g
  rw [sources_size] at h
  rw [output_size] at g
  rcases board_out hq x with ⟨_,a⟩|⟨⟨c,j,i,rfl⟩,_⟩|a
  · omega
  · rw [column_size hq] at h
    contradiction
  · omega

lemma board_root (hq : 0 < q) (t : ℕ) :
    (outgoing (board hq t).arcs (board hq t).root).card = 2 := by
  refine (output_size _).trans ?_
  simp [board,output,Point.next,hq]

lemma board_labels (hq : 0 < q) (t : ℕ) : Labels (board hq t) = univ := by
  ext a
  exact iff_of_true (labels_iff.mpr ⟨tip a,rfl⟩) (mem_univ _)

lemma token_size (q t : ℕ) : Fintype.card (Token q t) = 11*(q+1)+t+2 := by
  rw [← Fintype.card_congr (Token.proxyTypeEquiv q t)]
  simp [Fintype.card_sigma,Slot,Axis]
  ring

lemma point_size (q t : ℕ) : Fintype.card (Point q t) = 6*(q+1)^2+22*(q+1)+2*t+3 := by
  rw [← Fintype.card_congr (Point.proxyTypeEquiv q t)]
  simp [Fintype.card_sigma,Slot,Axis,token_size]
  ring

end
end MasnHardnessChallenge
