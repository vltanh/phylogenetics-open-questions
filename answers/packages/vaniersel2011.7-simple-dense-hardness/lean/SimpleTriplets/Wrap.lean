module

public import SimpleTriplets.Stack
public import SimpleTriplets.Outgroup
import all SimpleTriplets.Defs

public section

namespace SimpleTriplets
open Finset

variable {a b c d : Tree} {x y z w : ℕ} {C X F : Taxa}

variable {s : Cost}

theorem out_pair (p : Pair a b) (hx : x ∉ a.labels) : Pair (a.out x) (b.out x) := by
  refine ⟨Tree.out_valid p.left hx,Tree.out_valid p.right (p.eq ▸ hx),?_⟩
  rw [Tree.out_labels,Tree.out_labels,p.eq]

theorem mark_out (m : Marked a b z) (hx : x ∉ a.labels) : Marked (a.out x) (b.out x) z := by
  refine ⟨out_pair m.toPair hx,by simp [Tree.out_labels,m.tag],?_⟩
  intro C hh hz
  obtain ⟨hl,hr⟩ := mem_inter.mp hh
  simp only [Tree.out,Tree.clades,mem_insert,mem_union,mem_singleton,Tree.labels] at hl hr
  rcases hl with rfl|rfl|hl
  · exact (hz (mem_union_right _ m.tag)).elim
  · exact (card_singleton x).le
  rcases hr with rfl|rfl|hr
  · exact (hz (mem_union_right _ (m.eq ▸ m.tag))).elim
  · exact (card_singleton x).le
  exact m.through C (mem_inter.mpr ⟨hl,hr⟩) hz

theorem wrap_pair (m : Marked a b z) (hx : x ∉ a.labels) :
    Pair (a.out x) (b.augment x z) := by
  have hbz : z ∈ b.labels := m.eq ▸ m.tag
  refine ⟨Tree.out_valid m.left hx,Tree.aug_valid m.right (m.eq ▸ hx) hbz,?_⟩
  rw [Tree.out_labels,Tree.aug_labels hbz,m.eq]

theorem wrap_prime (m : Marked a b z) (hx : x ∉ a.labels) :
    NoSharedCluster (a.out x) (b.augment x z) := by
  intro C hc
  obtain ⟨l,r⟩ := mem_inter.mp hc
  simp only [Tree.out,Tree.clades,mem_insert,mem_union,mem_singleton] at l
  rcases l with rfl|rfl|l
  · exact Or.inr rfl
  · exact Or.inl (card_singleton x).le
  left
  have nx : x ∉ C := fun h => hx (Tree.clade_sub l h)
  rcases Tree.graft_source (by simp [Tree.out_labels,Tree.labels]) r with h|⟨h,hz⟩|⟨B,_,_,rfl⟩
  · have sub := Tree.clade_sub h
    apply card_le_one.mpr
    intro u hu v hv
    have inc : ∀ w ∈ C, w = z := by
      intro w hw
      have val := sub hw
      simp only [Tree.out_labels,mem_insert,Tree.labels,mem_singleton] at val
      exact val.resolve_left fun e => nx (e ▸ hw)
    exact (inc u hu).trans (inc v hv).symm
  · exact m.through C (mem_inter.mpr ⟨l,h⟩) hz
  exact (nx (mem_union_right _ (by simp [Tree.out_labels]))).elim

theorem wrap_cost (law : CostLaws s) (m : Marked a b z) (hx : x ∉ a.labels) :
    ordered s a b ≤ ordered s (a.out x) (b.augment x z) ∧
      ordered s (a.out x) (b.augment x z) ≤ ordered s a b + 1 := by
  have p := wrap_pair m hx
  have sub : a.labels ⊆ (a.out x).labels := by rw [Tree.out_labels]; exact subset_insert _ _
  have eq : s (a.out x) (b.augment x z) a.labels = ordered s a b := by
    refine law.restrict_eq p m.toPair sub ?_ ?_
    · exact fun _ ne => (trace_out ne hx).trans (trace_full ne)
    intro C ne
    rw [trace_aug ne hx (m.eq ▸ hx) (m.eq ▸ m.tag),m.eq]
    exact trace_full ne
  have full : 2 ≤ (a.out x).labels.card := by
    rw [Tree.out_labels,card_insert_of_notMem hx]
    have := card_pos.mpr a.nonempty
    omega
  have upper := law.lift p Subset.rfl full x (by simp [Tree.out_labels])
  have erase : (a.out x).labels.erase x = a.labels := by simp [Tree.out_labels,hx]
  rw [erase,eq] at upper
  exact ⟨eq ▸ law.mono p a.nonempty sub Subset.rfl,upper⟩

theorem exact_wrap (law : CostLaws s) (m : Marked a b z)
    (hx : x ∉ a.labels) (hy : y ∉ a.labels) (ne : x ≠ y) :
    Pair ((a.out y).out x) ((b.augment x z).out y) ∧
    NoSharedCluster ((a.out y).out x) ((b.augment x z).out y) ∧
    ordered s ((a.out y).out x) ((b.augment x z).out y) = ordered s a b + 1 := by
  have my := mark_out m hy
  have fx : x ∉ (a.out y).labels := by simp [Tree.out_labels,hx,ne]
  have fy : y ∉ (b.augment x z).labels := by
    rw [Tree.aug_labels (m.eq ▸ m.tag),← m.eq]
    simp [hy,ne.symm]
  have comm : (b.out y).augment x z = (b.augment x z).out y := by
    have neq : y ≠ z := fun e => hy (e ▸ m.tag)
    simp [Tree.out,Tree.augment,Tree.graft,neq]
  have p := wrap_pair my fx
  have prime := wrap_prime my fx
  have upper := (wrap_cost law my fx).2
  rw [comm] at p prime upper
  rw [law.out m.toPair hy] at upper
  refine ⟨p,prime,le_antisymm upper ?_⟩
  have sub : a.labels ⊆ ((a.out y).out x).labels := by
    rw [Tree.out_labels,Tree.out_labels]
    exact fun _ h => mem_insert_of_mem (mem_insert_of_mem h)
  have eq : s ((a.out y).out x) ((b.augment x z).out y) a.labels = ordered s a b := by
    refine law.restrict_eq p m.toPair sub ?_ ?_
    · intro C h
      rw [trace_out h hx,trace_out h hy]
      exact trace_full h
    intro C h
    rw [trace_out h hy,trace_aug h hx (m.eq ▸ hx) (m.eq ▸ m.tag),m.eq]
    exact trace_full h
  have lower := separated_outgroups law x y _ _ p fx fy ne a.labels hx hy sub a.nonempty
  rw [eq] at lower
  unfold ordered
  rw [Tree.out_labels,Tree.out_labels]
  exact lower

end SimpleTriplets
