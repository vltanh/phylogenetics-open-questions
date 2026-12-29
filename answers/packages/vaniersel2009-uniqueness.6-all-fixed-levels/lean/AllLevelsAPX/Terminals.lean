module

public import AllLevelsAPX.Coordinates
public import AllLevelsAPX.Lifting
public import AllLevelsAPX.Outlets
public import AllLevelsAPX.Forks

@[expose] public section

noncomputable section
namespace AllLevelsAPX
open Finset
open scoped Classical BigOperators

variable {N : Network} {k n p q a b c u v s x y : ℕ} {B : Finset ℕ}

theorem line.path (h : line (inside N.toGraph B) p u) : N.toGraph.anc p u :=
  Relation.ReflTransGen.mono
    (r := fun p q => onward (inside N.toGraph B) p q ∧ ∀ a, (a,q) ∈ inside N.toGraph B → a = p)
    (fun _ _ step => (inside_mem.mp step.1.1).1) _ _ h

theorem FullBlock.from_line (F : FullBlock N B n k)
    (h : onward (inside N.toGraph B) p q)
    (unique : ∀ v, (v,q) ∈ inside N.toGraph B → v = p) :
    N.toGraph.indeg q = 1 := by
  have same : N.arcs.toFinset.filter (fun e => e.2 = q) = {(p,q)} := by
    apply eq_singleton_iff_unique_mem.mpr
    refine ⟨incoming_edge (inside_mem.mp h.1).1, ?_⟩
    rintro ⟨a,v⟩ hv
    obtain ⟨he, eq⟩ := mem_filter.mp hv
    change v = q at eq
    subst v
    have eq := unique a (saturated_parent F.valid F.blob.1 F.cap h.1 (List.mem_toFinset.mp he))
    rw [eq]
  unfold Graph.indeg
  rw [← List.toFinset_card_of_nodup (F.valid.2.1.filter _), List.toFinset_filter]
  simp [same]

theorem FullBlock.next (F : FullBlock N B n k)
    (h : onward (inside N.toGraph B) p q)
    (hs : s ∈ B) (qs : N.toGraph.anc q s) (sx : N.toGraph.anc s (N.leaf x)) :
    follows N x p q := by
  obtain ⟨e, hp, _⟩ := inside_mem.mp h.1
  refine ⟨e, qs.trans sx, ?_⟩
  intro a edge dest
  by_cases ha : a ∈ B
  · exact h.2.2 _ (inside_mem.mpr ⟨edge,hp,ha⟩)
  have out : Outlet N B p a := ⟨hp, ha, edge, h.2.1⟩
  have back := F.cross out hs sx (F.descendants out (out.first F.valid.1) dest)
  exact False.elim ((height_mono (qs.trans back)).not_gt (height_step F.valid.1 e))

theorem FullBlock.arm (F : FullBlock N B n k)
    (path : line (inside N.toGraph B) p u)
    (last : onward (inside N.toGraph B) u s) (sx : N.toGraph.anc s (N.leaf x)) :
    Arm N x p u := by
  have edge := inside_mem.mp last.1
  induction path using Relation.ReflTransGen.head_induction_on with
  | refl => exact .refl
  | head h path ih =>
    exact .head ⟨F.next h.1 edge.2.2 ((line.path path).tail edge.1) sx, F.from_line h.1 h.2⟩ ih

theorem FullBlock.port (F : FullBlock N B n k)
    (path : line (inside N.toGraph B) p u)
    (last : onward (inside N.toGraph B) u s) (sx : N.toGraph.anc s (N.leaf x))
    (exit : ExitTo N B p q a) : Nonempty (Region N p a x) := by
  obtain ⟨e, _, hs⟩ := inside_mem.mp last.1
  have parent : ∃ z, (z,p) ∈ inside N.toGraph B := by
    rcases path.cases_head with eq|⟨_, h, _⟩
    · rw [eq]; exact last.2.1
    · exact h.1.2.1
  have strict : p ≠ s := by
    intro eq
    have above := height_mono path.path
    rw [eq] at above
    exact above.not_gt (height_step F.valid.1 e)
  exact F.region ⟨exit.1, exit.2.1, exit.2.2.1, parent⟩ exit.2.2.2 hs sx (path.path.tail e) strict

theorem FullBlock.two_parents (F : FullBlock N B n k)
    (us : (u,s) ∈ inside N.toGraph B) (vs : (v,s) ∈ inside N.toGraph B) (ne : u ≠ v) :
    N.toGraph.indeg s = 2 := by
  have sub : ({(u,s), (v,s)} : Arcs) ⊆ N.arcs.toFinset.filter (fun e => e.2 = s) :=
    insert_subset (incoming_edge (inside_mem.mp us).1)
      (singleton_subset_iff.mpr (incoming_edge (inside_mem.mp vs).1))
  have bound := (card_le_card sub).trans (parent_count N s)
  simp [ne] at bound
  have nonroot : s ≠ N.root := by
    intro eq
    rw [eq, F.valid.1.2.1] at bound
    contradiction
  rcases F.valid.2.2.2.2.2.2 s (F.blob.1.2.1 (inside_mem.mp us).2.2) nonroot with h|h
  · exact False.elim (by have := h.1; omega)
  · exact h.1

theorem terminal_fork {f : ℕ → ℕ} (hk : 1 ≤ k) (valid : Valid N n k)
    (trace : Subdivides k N n) (inj : restrictedInjection k n f)
    (hit : realizesFrame k N f) : Nonempty (Fork N (f (slotX k)) (f (slotH k)) (f (slotZ k))) := by
  obtain ⟨w, rails⟩ := trace f inj hit
  obtain ⟨all, cap, maximal⟩ := trace_cover hk valid w
  rw [all] at rails
  obtain ⟨a,b,pa,rb,as',bs',ne⟩ := rails
  have F : FullBlock N w.C n k := ⟨valid, maximal, cap⟩
  obtain ⟨ix, iz, ih, _⟩ := slots hk
  have sx : N.toGraph.anc (w.p (slotX k)) (N.leaf (f (slotX k))) :=
    .head (w.attach _ ix).1.2.2.1 (w.attach _ ix).1.2.2.2
  have S := (w.attach _ ix).1.1
  obtain ⟨left⟩ := F.port pa as' sx (w.attach _ iz).1
  obtain ⟨right⟩ := F.port rb bs' sx (w.attach _ ih).1
  exact ⟨⟨_, _, a, b, w.p (slotX k), left, right, F.arm pa as' sx, F.arm rb bs' sx,
    F.next as' S .refl sx, F.next bs' S .refl sx, ne, F.two_parents as'.1 bs'.1 ne⟩⟩

end AllLevelsAPX
