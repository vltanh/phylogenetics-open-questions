module
public import BNNICertificates.Change
@[expose] public noncomputable section
namespace BNNICertificates
open scoped Classical
open Finset

variable {C a b s t : Side} {F G H : Topology} {i j n : ℕ}

def Swap (F G : Topology) (s t : Side) := F \ G = {s} ∧ G \ F = {t}
def signAt (t : Side) (i : ℕ) : ℝ := if i ∈ t then 1 else -1

theorem neighbor.swap (h : neighbor n F G) : ∃ s t, Swap F G s t := by
  obtain ⟨s,hs⟩ := card_eq_one.mp h.2.2.1
  obtain ⟨t,ht⟩ := card_eq_one.mp h.2.2.2
  exact ⟨s,t,hs,ht⟩

theorem Swap.removed (w : Swap F G s t) : s ∈ F ∧ s ∉ G :=
  mem_sdiff.mp (w.1.symm ▸ mem_singleton_self s : s ∈ F \ G)

theorem Swap.added (w : Swap F G s t) : t ∈ G ∧ t ∉ F :=
  mem_sdiff.mp (w.2.symm ▸ mem_singleton_self t : t ∈ G \ F)

theorem weight_add (h : s ∉ F) (i j : ℕ) :
    weight (insert s F) i j = if (i ∈ s ↔ j ∈ s) then weight F i j else weight F i j / 2 := by
  unfold weight
  rw [filter_insert]
  split
  · rename_i e
    rw [card_insert_of_notMem (fun z => h (mem_filter.mp z).1),
      ← add_assoc,pow_succ,div_mul_eq_div_div]
  rename_i e
  rw [ite_eq_left (not_not.mp e)]

theorem Swap.changes (w : Swap F G s t) (i j : ℕ) :
    change F G i j =
      (if (i ∈ s ↔ j ∈ s) then weight (F ∩ G) i j else weight (F ∩ G) i j / 2) -
      (if (i ∈ t ↔ j ∈ t) then weight (F ∩ G) i j else weight (F ∩ G) i j / 2) := by
  have a : F = insert s (F ∩ G) := by
    ext u
    have h : u ∈ F \ G ↔ u ∈ ({s} : Topology) := by rw [w.1]
    simp only [mem_insert,mem_inter,mem_sdiff,mem_singleton] at *
    tauto
  have b : G = insert t (F ∩ G) := by
    ext u
    have h : u ∈ G \ F ↔ u ∈ ({t} : Topology) := by rw [w.2]
    simp only [mem_insert,mem_inter,mem_sdiff,mem_singleton] at *
    tauto
  have u := weight_add (F := F ∩ G) (s := s) (fun m => w.removed.2 (mem_inter.mp m).2) i j
  have v := weight_add (F := F ∩ G) (s := t) (fun m => w.added.2 (mem_inter.mp m).1) i j
  exact congrArg₂ (· - ·) ((congrArg (fun R => weight R i j) a).trans u)
    ((congrArg (fun R => weight R i j) b).trans v)

theorem Swap.same (w : Swap F G s t) (h : i ∈ s ↔ j ∈ s) :
    0 ≤ change F G i j := by
  rw [w.changes,ite_eq_left h]
  have z : 0 ≤ weight (F ∩ G) i j := by unfold weight; positivity
  split <;> linarith

theorem Swap.cross (w : Swap F G s t) (h : ¬ (i ∈ s ↔ j ∈ s)) :
    change F G i j ≤ 0 := by
  rw [w.changes,ite_eq_right h]
  have z : 0 ≤ weight (F ∩ G) i j := by unfold weight; positivity
  split <;> linarith

theorem Swap.signed (w : Swap F G s t) (hi : i ∈ s) (hj : j ∉ s) :
    -2 * change F G i j = weight F i j * (1 + signAt t i * signAt t j) := by
  have eq : weight (F ∩ G) i j = 2 * weight F i j := by
    have sub : F ∩ G = F.erase s := by
      ext a
      have h : a ∈ F \ G ↔ a ∈ ({s} : Topology) := by rw [w.1]
      simp only [mem_erase,mem_inter,mem_sdiff,mem_singleton] at *
      tauto
    have k := weight_add (notMem_erase s F) i j
    rw [insert_erase w.removed.1,← sub,ite_eq_right (by simp [hi,hj])] at k
    linarith
  rw [w.changes,eq,ite_eq_right (by simp [hi,hj])]
  by_cases u : i ∈ t <;> by_cases v : j ∈ t <;> simp [signAt,u,v] <;> ring

end BNNICertificates
