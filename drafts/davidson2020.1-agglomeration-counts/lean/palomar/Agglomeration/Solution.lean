import Agglomeration.Main

/-! Same target declarations, supplied from the proof development. Draft, not compiled. -/

namespace AgglomerationChallenge
open scoped BigOperators
open Agglomeration
variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable (rank : V → ℕ)

theorem rank_local_iff_path (hT : G.IsTree) (hinj : Function.Injective rank)
    (r : V) (hmax : ∀ v ≠ r, rank v < rank r) :
    RankLocal G rank ↔ PathDecreasing G rank r := by
  exact Agglomeration.rank_local_iff_path G rank hT hinj r hmax

theorem prunes_iff_local (s : Finset V) (l : List V) :
    Prunes G s l ↔ l.Nodup ∧ l.toFinset = s ∧ LocalOrder G l := by
  exact Agglomeration.prunes_iff_local G s l

theorem prunes_listing {s : Finset V} {l : List V} (h : Prunes G s l) :
    l.Nodup ∧ l.toFinset = s ∧ l.length = s.card := by
  exact Agglomeration.prunes_listing G h

theorem mem_enumerate_iff (k : ℕ) (s : Finset V) (l : List V) :
    l ∈ enumerate G k s ↔ Prunes G s l ∧ l.length ≤ k := by
  exact Agglomeration.mem_enumerate_iff G k s l

theorem card_enumerate (k : ℕ) (s : Finset V) :
    (enumerate G k s).card = dp G k s := by
  exact Agglomeration.card_enumerate G k s

theorem count_eq_card (s : Finset V) :
    count G s = (enumerate G s.card s).card := by
  exact Agglomeration.count_eq_card G s

theorem count_recurrence {s : Finset V} (hs : s.Nonempty) :
    count G s = ∑ v ∈ leaves G s, count G (s.erase v) := by
  exact Agglomeration.count_recurrence G hs

theorem tree_erase {s : Finset V} {v : V} (hT : TreeOn G s)
    (hsize : 2 ≤ s.card) (hv : v ∈ leaves G s) : TreeOn G (s.erase v) := by
  exact Agglomeration.tree_erase G hT hsize hv

theorem leaf_excess {s : Finset V} (hT : TreeOn G s) (hsize : 2 ≤ s.card) :
    (leaves G s).card = 2 + ∑ v ∈ s, ((neighbors G s v).card - 2) := by
  exact Agglomeration.leaf_excess G hT hsize

theorem two_leaves_iff_path {s : Finset V} (hT : TreeOn G s) (hsize : 2 ≤ s.card) :
    (leaves G s).card = 2 ↔ PathOn G s := by
  exact Agglomeration.two_leaves_iff_path G hT hsize

theorem path_erase {s : Finset V} {v : V} (hP : PathOn G s)
    (hsize : 2 ≤ s.card) (hv : v ∈ leaves G s) : PathOn G (s.erase v) := by
  exact Agglomeration.path_erase G hP hsize hv

theorem count_lower {s : Finset V} (hT : TreeOn G s) :
    2 ^ (s.card - 1) ≤ count G s := by
  exact Agglomeration.count_lower G hT

theorem count_path {s : Finset V} (hP : PathOn G s) :
    count G s = 2 ^ (s.card - 1) := by
  exact Agglomeration.count_path G hP

theorem count_eq_lower_iff_path {s : Finset V} (hT : TreeOn G s) :
    count G s = 2 ^ (s.card - 1) ↔ PathOn G s := by
  exact Agglomeration.count_eq_lower_iff_path G hT

theorem leaf_factor_lower {s : Finset V} (hT : TreeOn G s) (hsize : 2 ≤ s.card) :
    (leaves G s).card * 2 ^ (s.card - 2) ≤ count G s := by
  exact Agglomeration.leaf_factor_lower G hT hsize

theorem phylogenetic_minimum {s : Finset V} {n : ℕ}
    (hT : TreeOn G s) (hn : 3 ≤ n) (hcard : s.card + 2 = n) :
    2 ^ (n - 3) ≤ count G s ∧ (count G s = 2 ^ (n - 3) ↔ PathOn G s) := by
  exact Agglomeration.phylogenetic_minimum G hT hn hcard

variable [Fintype V]

theorem source_order_iff_enumerated (hT : G.IsTree) (hinj : Function.Injective rank)
    (r : V) (hmax : ∀ v ≠ r, rank v < rank r)
    (l : List V) (hsorted : l.Pairwise (fun a b => rank a < rank b))
    (hfull : ∀ v, v ∈ l) :
    l ∈ enumerate G (Fintype.card V) Finset.univ ↔ PathDecreasing G rank r := by
  exact Agglomeration.source_order_iff_enumerated G rank hT hinj r hmax l hsorted hfull

end AgglomerationChallenge
