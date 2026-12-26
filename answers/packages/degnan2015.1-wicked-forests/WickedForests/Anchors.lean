import Std

/-! A single underlying binary shape, with a species label and a rival label
at each leaf. A history records the same internal positions, ancestral
populations and within-population orders on both labellings. -/
namespace WickedForests.Anchors

inductive Alignment where
  | tip (species rival : Nat)
  | fork (left right : Alignment)
deriving DecidableEq

open Alignment

def leaves (rival : Bool) : Alignment → List Nat
  | tip a b => [if rival then b else a]
  | fork l r => leaves rival l ++ leaves rival r

def nodes : Alignment → List Alignment
  | tip a b => [tip a b]
  | fork l r => fork l r :: (nodes l ++ nodes r)

def internal : Alignment → Bool
  | tip .. => false
  | fork .. => true

def cherry : Alignment → Bool
  | fork (tip ..) (tip ..) => true
  | _ => false

def Overlap (l r : List Nat) := ∃ a, a ∈ l ∧ a ∈ r

def Anchored (t : Alignment) :=
  ∀ c ∈ nodes t, cherry c = true → Overlap (leaves false c) (leaves true c)

/-- The label in the designated (left) leaf slot of a cherry. The default
case is removed by the filter in 'signature'. -/
def marked (side : Bool) : Alignment → Nat
  | fork (tip a b) (tip ..) => if side then b else a
  | _ => 0

def signature (side : Bool) (t : Alignment) : List Nat :=
  ((nodes t).filter cherry).map (marked side)

theorem signature_anchors (t : Alignment) (eq : signature false t = signature true t) :
    Anchored t := by
  intro c hc hh
  have same := List.map_inj_left.mp eq c (List.mem_filter.mpr ⟨hc,hh⟩)
  cases c with
  | tip _ _ => cases hh
  | fork l r =>
    cases l with
    | fork _ _ => cases hh
    | tip a b =>
      cases r with
      | fork _ _ => cases hh
      | tip x y =>
        change a = b at same
        exact ⟨a, by simp [leaves], by simp [leaves,same]⟩

theorem same_size (u : Alignment) : (leaves false u).length = (leaves true u).length := by
  induction u <;> simp_all [leaves]

private theorem self_node (u : Alignment) : u ∈ nodes u := by cases u <;> simp [nodes]

private theorem node_sublist (s : Bool) (u t : Alignment) (h : u ∈ nodes t) :
    (leaves s u).Sublist (leaves s t) := by
  induction t with
  | tip a b =>
    simp [nodes] at h
    subst u; exact List.Sublist.refl _
  | fork l r il ir =>
    simp only [nodes, List.mem_cons, List.mem_append] at h
    rcases h with eq | hl | hr
    · subst u; exact List.Sublist.refl _
    · exact (il hl).trans (List.sublist_append_left _ _)
    · exact (ir hr).trans (List.sublist_append_right _ _)

private theorem inside {u t : Alignment} (hu : u ∈ nodes t) : nodes u ⊆ nodes t := by
  induction t with
  | tip a b => simp [nodes] at hu; subst u; exact fun _ h => h
  | fork l r il ir =>
    simp only [nodes, List.mem_cons, List.mem_append] at hu
    rcases hu with eq | hl | hr
    · subst u; exact fun _ h => h
    · intro v hv; simp [nodes, il hl hv]
    · intro v hv; simp [nodes, ir hr hv]

private theorem has_cherry (t : Alignment) (hi : internal t = true) :
    ∃ c ∈ nodes t, cherry c = true := by
  induction t with
  | tip a b => cases hi
  | fork l r il ir =>
    by_cases hl : internal l = true
    · obtain ⟨c,hc,h⟩ := il hl
      exact ⟨c, by simp [nodes,hc], h⟩
    by_cases hr : internal r = true
    · obtain ⟨c,hc,h⟩ := ir hr
      exact ⟨c, by simp [nodes,hc], h⟩
    refine ⟨fork l r, self_node _, ?_⟩
    cases l <;> cases r <;> simp_all [cherry,internal]

theorem overlap_at_event (t u : Alignment) (h : Anchored t)
    (hu : u ∈ nodes t) (hi : internal u = true) : Overlap (leaves false u) (leaves true u) := by
  obtain ⟨c,hc,isCherry⟩ := has_cherry u hi
  obtain ⟨a,ha,hb⟩ := h c (inside hu hc) isCherry
  exact ⟨a,(node_sublist false c u hc).subset ha,(node_sublist true c u hc).subset hb⟩

private theorem laminar (t u v : Alignment) (labels : (leaves false t).Nodup)
    (hu : u ∈ nodes t) (hv : v ∈ nodes t) (h : Overlap (leaves false u) (leaves false v)) :
    leaves false u ⊆ leaves false v ∨ leaves false v ⊆ leaves false u := by
  induction t generalizing u v with
  | tip a b =>
    simp [nodes] at hu hv
    subst u; subst v; exact Or.inl (fun _ hm => hm)
  | fork l r il ir =>
    have hparts := List.pairwise_append.mp labels
    by_cases uroot : u = fork l r
    · subst u; exact Or.inr (node_sublist _ _ _ hv).subset
    by_cases vroot : v = fork l r
    · subst v; exact Or.inl (node_sublist _ _ _ hu).subset
    simp only [nodes,List.mem_cons,List.mem_append,uroot,vroot,false_or] at hu hv
    obtain ⟨a,ha,hb⟩ := h
    rcases hu with ul | ur <;> rcases hv with vl | vr
    · exact il _ _ hparts.1 ul vl ⟨a,ha,hb⟩
    · exact False.elim (hparts.2.2 a ((node_sublist _ _ _ ul).subset ha)
                                 a ((node_sublist _ _ _ vr).subset hb) rfl)
    · exact False.elim (hparts.2.2 a ((node_sublist _ _ _ vl).subset hb)
                                 a ((node_sublist _ _ _ ur).subset ha) rfl)
    · exact ir _ _ hparts.2.1 ur vr ⟨a,ha,hb⟩

private theorem count_subset {α : Type} [DecidableEq α] (xs ys : List α) (distinct : xs.Nodup) (h : xs ⊆ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp distinct
    have present := h (by simp : x ∈ x::xs)
    have sub : xs ⊆ ys.erase x := by
      intro a ha
      have ne : a ≠ x := by rintro rfl; exact fresh ha
      exact (List.mem_erase_of_ne ne).mpr (h (by simp [ha]))
    have := ih _ tail sub
    have := List.length_erase_of_mem present
    have : 0 < ys.length := List.length_pos_of_mem present
    simp only [List.length_cons]; omega

/-- A rival merger legal in a population of the source tree is also legal
there for the matching merger at the same position of the underlying shape. -/
theorem matching_legal (t u pop : Alignment) (anchor : Anchored t)
    (ownUnique : (leaves false t).Nodup) (rivalUnique : (leaves true t).Nodup)
    (event : u ∈ nodes t) (isFork : internal u = true) (population : pop ∈ nodes t)
    (legal : leaves true u ⊆ leaves false pop) : leaves false u ⊆ leaves false pop := by
  obtain ⟨a,ha,hb⟩ := overlap_at_event t u anchor event isFork
  rcases laminar t u pop ownUnique event population ⟨a,ha,legal hb⟩ with ok | sub
  · exact ok
  intro x hx
  apply Classical.byContradiction
  intro missing
  have fresh : x ∉ leaves true u := fun hm => missing (legal hm)
  have distinct := rivalUnique.sublist (node_sublist true _ _ event)
  have bound := count_subset (x::leaves true u) (leaves false u)
    (List.nodup_cons.mpr ⟨fresh,distinct⟩) (List.cons_subset.mpr ⟨hx,List.Subset.trans legal sub⟩)
  simp only [List.length_cons] at bound
  have := same_size u
  omega

/-- The order and the population-count constraints can be checked on the
unlabelled node schedule before applying either labelling. -/
abbrev Schedule := List (Alignment × Alignment)

def WellPlaced (t : Alignment) (s : Schedule) :=
  ∀ z ∈ s, z.1 ∈ nodes t ∧ internal z.1 = true ∧ z.2 ∈ nodes t

def Legal (side : Bool) (s : Schedule) :=
  ∀ z ∈ s, leaves side z.1 ⊆ leaves false z.2

instance (side : Bool) (s : Schedule) : Decidable (Legal side s) := by
  unfold Legal
  infer_instance

theorem transfer (t : Alignment) (anchor : Anchored t)
    (ownUnique : (leaves false t).Nodup) (rivalUnique : (leaves true t).Nodup)
    (s : Schedule) (placed : WellPlaced t s) (fromRival : Legal true s) : Legal false s := by
  intro z hz
  obtain ⟨event,kind,pop⟩ := placed z hz
  exact matching_legal t z.1 z.2 anchor ownUnique rivalUnique event kind pop (fromRival z hz)

/-- Compare integer counts for any fixed population history. The candidate
list may already enforce the local rankings, counts and ancestor constraints. -/
theorem history_count_le (t : Alignment) (anchor : Anchored t)
    (ownUnique : (leaves false t).Nodup) (rivalUnique : (leaves true t).Nodup)
    (schedules : List Schedule) (placed : ∀ s ∈ schedules, WellPlaced t s) :
    (schedules.filter (fun s => decide (Legal true s))).length ≤
    (schedules.filter (fun s => decide (Legal false s))).length := by
  induction schedules with
  | nil => simp
  | cons s ss ih =>
    have tail := ih (fun q h => placed q (by simp [h]))
    by_cases hr : Legal true s
    · have hm := transfer t anchor ownUnique rivalUnique s (placed s (by simp)) hr
      simp [hr,hm,tail]
    · by_cases hm : Legal false s <;> simp [hr,hm] <;> omega

/-- A gene clade containing labels in both original root sides must merge
in the root population. This is the additional event type after rerooting. -/
theorem spans_root {l r pop : Alignment} (uniqueLabels : (leaves false (fork l r)).Nodup)
    (population : pop ∈ nodes (fork l r)) {rivalBlock : List Nat}
    (left : Overlap rivalBlock (leaves false l)) (right : Overlap rivalBlock (leaves false r))
    (legal : rivalBlock ⊆ leaves false pop) : pop = fork l r := by
  obtain ⟨x,hx,hxl⟩ := left
  obtain ⟨y,hy,hyr⟩ := right
  have parts := List.pairwise_append.mp uniqueLabels
  simp only [nodes,List.mem_cons,List.mem_append] at population
  rcases population with root | pl | pr
  · exact root
  · exact False.elim (parts.2.2 y ((node_sublist _ _ _ pl).subset (legal hy)) y hyr rfl)
  · exact False.elim (parts.2.2 x hxl x ((node_sublist _ _ _ pr).subset (legal hx)) rfl)

/-- Tuples produced by distinct trees may be packed into the finite signature
space once the history-transfer obstruction has made their lists disjoint. -/
theorem signature_packing (families : List (List (List Nat))) (room : List (List Nat))
    (each : Nat) (mass : ∀ f ∈ families, f.length = each)
    (separate : families.flatten.Nodup) (fits : families.flatten ⊆ room) :
    families.length * each ≤ room.length := by
  have total : families.flatten.length = families.length * each := by
    induction families with
    | nil => simp
    | cons f fs ih =>
      have localMass := mass f (by simp)
      have tailMass : ∀ g ∈ fs, g.length = each := fun g hg => mass g (by simp [hg])
      have tailDistinct := (List.pairwise_append.mp separate).2.1
      have tailFits : fs.flatten ⊆ room := fun _ hg => fits (List.mem_append_right f hg)
      simp only [List.flatten_cons,List.length_append,List.length_cons,Nat.succ_mul]
      rw [localMass, ih tailMass tailDistinct tailFits, Nat.add_comm]
  rw [← total]
  exact count_subset _ _ separate fits

end WickedForests.Anchors
