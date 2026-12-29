import Agglomeration.Trees
import Agglomeration.SourceBridge

namespace Agglomeration
open scoped BigOperators
variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- More leaves in the internal skeleton force proportionately more orders. -/
theorem leaf_factor_lower {s : Finset V} (hT : TreeOn G s) (hsize : 2 ≤ s.card) :
    (leaves G s).card * 2 ^ (s.card - 2) ≤ count G s := by
  have hnon : s.Nonempty := Finset.card_pos.mp (by omega)
  rw [count_recurrence G hnon]
  calc
    (leaves G s).card * 2 ^ (s.card - 2) =
        ∑ _v ∈ leaves G s, 2 ^ (s.card - 2) := by simp
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro v hv
      have ht := tree_erase G hT hsize hv
      have hl := count_lower G ht
      have hc := Finset.card_erase_of_mem ((mem_leaves G).mp hv |>.1)
      simpa [hc, Nat.sub_sub] using hl

/-- The sharp phylogenetic minimum, with `m = n - 2` internal vertices. -/
theorem phylogenetic_minimum {s : Finset V} {n : ℕ}
    (hT : TreeOn G s) (hn : 3 ≤ n) (hcard : s.card + 2 = n) :
    2 ^ (n - 3) ≤ count G s ∧ (count G s = 2 ^ (n - 3) ↔ PathOn G s) := by
  have hp : s.card - 1 = n - 3 := by omega
  simpa [hp] using And.intro (count_lower G hT) (count_eq_lower_iff_path G hT)

end Agglomeration

namespace Agglomeration
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj] (rank : V → ℕ)

/-- Direct end-to-end correspondence between the enumerator and source orders.
`hsorted` and `hfull` specify the ascending list of the rank assignment. -/
theorem source_order_iff_enumerated (hT : G.IsTree) (hinj : Function.Injective rank)
    (r : V) (hmax : ∀ v ≠ r, rank v < rank r)
    (l : List V) (hsorted : l.Pairwise (fun a b => rank a < rank b))
    (hfull : ∀ v, v ∈ l) :
    l ∈ enumerate G (Fintype.card V) Finset.univ ↔ PathDecreasing G rank r := by
  have hn : l.Nodup := hsorted.imp (fun {a b} h he => by subst b; exact Nat.lt_irrefl _ h)
  have he : l.toFinset = Finset.univ := by ext v; simp [hfull v]
  have hl : l.length = Fintype.card V := by
    rw [← List.toFinset_card_of_nodup hn, he]
    simp
  rw [mem_enumerate_iff, prunes_iff_local]
  simpa [hn, he, hl] using sorted_list_iff_source G rank hT hinj r hmax l hsorted hfull

end Agglomeration
