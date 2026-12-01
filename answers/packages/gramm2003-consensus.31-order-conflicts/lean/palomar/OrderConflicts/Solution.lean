module
public import OrderConflicts.Results
@[expose] public section
namespace OrderConflictsChallenge
open OrderConflicts

theorem budget_decision (a : Data) (n m k s : ℕ) (hk : 0 < k) (hs : 0 < s)
    (hkn : k ≤ n) (hsm : s ≤ m) (orders : ℕ → List ℕ)
    (horders : ∀ i < n, Reference a i m (orders i)) :
    OPSM a n m k s ↔ ∃ i < n - k + 1,
      (search a i k s (n - k + (m - s)) (List.range n) (orders i)).1 = true := by
  exact OrderConflicts.budget_decision a n m k s hk hs hkn hsm orders horders

theorem search_nodes (a : Data) (anchor k s fuel : ℕ) (rows cols : List ℕ) :
    (search a anchor k s fuel rows cols).2 < 3^(fuel+1) := by
  exact OrderConflicts.search_nodes a anchor k s fuel rows cols

theorem row_clique (v t : ℕ) (edges : List Edge) (hg : graphOn v edges)
    (ht : 2 ≤ t) (hv : t ≤ v) (he : t.choose 2 ≤ edges.length) :
    Clique v edges t ↔
      OPSM (rowConstruction t edges) (t+1+v) (2*edges.length) (v+1)
        (edges.length + t.choose 2) := by
  exact OrderConflicts.row_clique v t edges hg ht hv he

theorem column_clique (v t : ℕ) (edges : List Edge) (hg : graphOn v edges)
    (ht : 2 ≤ t) (hv : t ≤ v) (he : t.choose 2 ≤ edges.length) :
    Clique v edges t ↔
      OPSM (colConstruction edges) (2*edges.length+1) (2*v)
        (edges.length+1+t.choose 2) (2*v-t) := by
  exact OrderConflicts.column_clique v t edges hg ht hv he

theorem cover_decision (a : Data) (n m k s : ℕ) (hk : 0 < k) (hs : 0 < s)
    (hkn : k ≤ n) (hsm : s ≤ m) (pairs : Finset Edge) (hp : DisjointDisputes a n m pairs)
    (orders : ℕ → List ℕ) (ho : ∀ i < n, Reference a i m (orders i))
    (cr : ℕ → Finset ℕ) (cp : ℕ → Finset Edge)
    (hc : ∀ i < n, cr i ⊆ Finset.range n ∧ cp i ⊆ pairs ∧
      Covers a n pairs (orders i) (cr i) (cp i)) :
    OPSM a n m k s ↔ ∃ i < n-k+1, ∃ rs ⊆ cr i, ∃ ps ⊆ cp i,
      (∀ j ∈ rs, ∀ e ∈ ps, SupportsPair a j (orders i) e) ∧
      let rows := closeRows a n (orders i) (cr i) rs ps
      let fullPairs := closePairs a pairs (cp i) (orders i) rs ps
      i ∈ rows ∧ k ≤ rows.card ∧ s ≤ m - pairs.card + fullPairs.card := by
  exact OrderConflicts.cover_decision a n m k s hk hs hkn hsm pairs hp orders ho cr cp hc

end OrderConflictsChallenge
