module
public import CladeTriplets.Readout
@[expose] public noncomputable section
namespace CladeTriplets
open scoped Classical
open Finset
variable {n : ℕ} {T S : Tree n} {U V A B H : Clade n} {a b c : Fin n}

theorem mem_mirror : a ∈ mirror U ↔ a.rev ∈ U := by
  constructor
  · intro e
    obtain ⟨x,h,rfl⟩ := mem_image.mp e
    simpa using h
  exact fun h => mem_image.mpr ⟨_,h,Fin.rev_rev _⟩

def reverseTree (T : Tree n) : Tree n where
  nodes := T.nodes.image mirror
  root_mem := mem_image.mpr ⟨_,T.root_mem,by ext;simp [mem_mirror]⟩
  leaf_mem x := mem_image.mpr ⟨_,T.leaf_mem x.rev,by simp [mirror]⟩
  inhabited_nodes U u := by
    obtain ⟨V,h,rfl⟩ := mem_image.mp u
    exact (T.inhabited_nodes _ h).image _
  laminar U u V v := by
    obtain ⟨A,a,rfl⟩ := mem_image.mp u
    obtain ⟨B,b,rfl⟩ := mem_image.mp v
    rcases T.laminar _ a _ b with h|h|h
    · exact .inl (image_subset_image h)
    · exact .inr (.inl (image_subset_image h))
    exact .inr (.inr (disjoint_left.mpr fun _ i j =>
      disjoint_left.mp h (mem_mirror.mp i) (mem_mirror.mp j)))

theorem intervals.reverse (i : intervals T) : intervals (reverseTree T) := by
  intro U u x y z a b p q
  obtain ⟨V,h,rfl⟩ := mem_image.mp u
  exact mem_mirror.mpr (i _ h _ _ _ (mem_mirror.mp b) (mem_mirror.mp a)
    (Fin.rev_le_rev.mpr q) (Fin.rev_le_rev.mpr p))

theorem mirror_show :
    shows (reverseTree T) a.rev b.rev c.rev ↔ shows T a b c := by
  simp [shows,reverseTree,mem_mirror]

theorem turn_mass (T S : Tree n) (w : Fin n → ℚ) :
    tripleWeight (reverseTree T) (reverseTree S) (w ∘ Fin.rev) (fun a b => a = 1 ∧ b = 1)
      = tripleWeight T S w (fun a b => a = 3 ∧ b = 3) := by
  unfold tripleWeight
  conv_lhs =>
    rw [← Equiv.sum_comp (Fin.revPerm (n := n))]
    enter [2,a]
    rw [← Equiv.sum_comp (Fin.revPerm (n := n))]
    enter [2,b]
    rw [← Equiv.sum_comp (Fin.revPerm (n := n))]
  conv_lhs => rw [sum_comm]
  conv_lhs => enter [2,b];rw [sum_comm]
  conv_lhs => rw [sum_comm]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro c _
  have h (U : Tree n) : shows U c b a ↔ shows U b c a := shows_swap
  simp only [Fin.revPerm_apply,Fin.rev_lt_rev,shape_first,shape_third,mirror_show,h,
    Function.comp_apply,Fin.rev_rev]
  simp only [and_left_comm,mul_left_comm,mul_comm]

end CladeTriplets
