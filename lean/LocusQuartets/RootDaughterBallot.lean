module

public import LocusQuartets.RootDaughter
public import LocusQuartets.KingmanBoundedHistory

@[expose] public noncomputable section

namespace LocusQuartets.Root.Birth

open Kingman.Bounded (Shows)
open scoped Classical

/-- Take the daughter copy for each affected species, and its maternal
copy for a species outside the daughter. -/
def selected (S i : ℕ) := if i ∈ lineages S then dau i else mat i

def daughterPick (S : ℕ) : Pick :=
  (selected S 0,selected S 1,selected S 2,selected S 3)

variable {i m S : ℕ} {t d : Tree}

private theorem copy_pure (hp : Disjoint (lineages t.mask) (maternalLabels S))
    {j : ℕ} (hi : j ∈ lineages t.mask ∧ j ∈ physicalCopies S i) : j = selected S i := by
  rw [selected]
  rcases mem_physicalCopies.mp hi.2 with he|⟨he,hs⟩
  · have hn : i ∉ lineages S := fun h => Finset.disjoint_left.mp hp hi.1
      (he.symm ▸ Finset.mem_image_of_mem mat h)
    rw [ite_eq_right hn,he]
  · rw [ite_eq_left hs,he]

theorem Realizes.unique_copy (h : Realizes S d t) :
    copies (physical S) t.mask = {daughterPick S} := by
  have hu (u : Pick) (hu : u ∈ copies (physical S) t.mask) : u = daughterPick S := by
    rw [mem_copies] at hu
    simp only [physical,Equiv.apply_symm_apply] at hu
    exact Prod.ext (copy_pure h.pure hu.1) (Prod.ext (copy_pure h.pure hu.2.1)
      (Prod.ext (copy_pure h.pure hu.2.2.1) (copy_pure h.pure hu.2.2.2)))
  have hne : (copies (physical S) t.mask).Nonempty := by
    rw [← Finset.card_pos,copies_card _ _ h.full]
    exact choices_pos _ _
  obtain ⟨v,hv⟩ := hne
  ext u
  rw [Finset.mem_singleton]
  exact ⟨hu u,fun he => (he.trans (hu v hv).symm).symm ▸ hv⟩

private theorem shows_anchor {u : Pick} {a : Address} {s : Split}
    (ha : AnchorAt u t a s) : Shows u t s := by
  obtain ⟨l,r,_,ht,hs|hs⟩ := ha
  · refine ⟨l,Tree.node_trans ht.1 ?_,hs⟩
    rw [Tree.nodes,Finset.mem_insert,Finset.mem_union]
    exact .inr (.inl l.root_mem)
  · refine ⟨r,Tree.node_trans ht.1 ?_,hs⟩
    rw [Tree.nodes,Finset.mem_insert,Finset.mem_union]
    exact .inr (.inr r.root_mem)

/-- Both conventions count exactly the ordinary quartet resolution of the
completed daughter, even when it has unmarked leaves. -/
theorem Realizes.score_display (h : Realizes S d t) (agg : Bool) (s : Split) :
    score (physical S) agg s t 0 1 = if Shows (daughterPick S) t s then 1 else 0 := by
  have hu : daughterPick S ∈ copies (physical S) t.mask := by
    rw [h.unique_copy]
    exact Finset.mem_singleton_self _
  obtain ⟨a,r,hn,hh⟩ := anchor_exists (physical_small S) hu h.on
  have hb : ballot (physical S) (daughterPick S) t = some (a,r) := by
    rw [ballot,tags_pure h.on h.pure,ite_eq_left rfl,hn]
  have he : Shows (daughterPick S) t s ↔ r = s := by
    exact ⟨fun hs => (shows_anchor hh).unique h.on hs,fun hs => hs ▸ shows_anchor hh⟩
  rw [← ballots_card h.on,ballots,Nat.or_zero,h.unique_copy,Finset.singleton_biUnion,hb]
  by_cases hr : r = s <;> simp [he,hr,Finset.filter_singleton]

theorem Realizes.score_of_shows (h : Realizes S d t) {s : Split}
    (hs : Shows (daughterPick S) d s) (agg : Bool) (a : Split) :
    complete (physical S) agg a d = if s = a then 1 else 0 := by
  rw [h.same,h.score_display]
  obtain ⟨x,hx,he⟩ := hs
  have hst : Shows (daughterPick S) t s := ⟨x,Tree.node_trans h.inside hx,he⟩
  have iff : Shows (daughterPick S) t a ↔ s = a :=
    ⟨fun ha => hst.unique h.on ha,fun he => he ▸ hst⟩
  simp only [iff]

end LocusQuartets.Root.Birth
