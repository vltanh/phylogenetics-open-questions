module
public import SiteConsistency.Results
public noncomputable section

namespace SiteConsistencyChallenge
open SiteConsistency

theorem tail_order {α : Type} {a b : Arm α} (h : Tail a b) :
    ∃ x y : List α, a.down = x ++ b.down ∧ a.up = b.up ++ y :=
  SiteConsistency.tail_order h

theorem gain_interval {α : Type} {n : Net α} {s : List α} (h : Gain n s) :
    contiguous s n.order :=
  SiteConsistency.gain_interval h

theorem arm_interval {α : Type} {a : Arm α} {s : List α} (h : ArmGain a s) :
    contiguous s a.down ∧ contiguous s a.up :=
  SiteConsistency.arm_interval h

theorem conflict_iff {α : Type} (A B : Set α) :
    (¬(Disjoint A B ∨ A ⊆ B ∨ B ⊆ A)) ↔
      (∃ x, x ∈ A ∧ x ∈ B) ∧ (∃ y, y ∈ A ∧ y ∉ B) ∧ (∃ z, z ∈ B ∧ z ∉ A) :=
  SiteConsistency.conflict_iff A B

theorem endpoint_order (E : Finset ℕ) (r : ↥E → ℕ) (hr : StrictMono r)
    (a b c d : ↥E) : compat (r a,r b) (r c,r d) ↔ compat (a.val,b.val) (c.val,d.val) :=
  SiteConsistency.endpoint_order E r hr a b c d

theorem cut_dichotomy (a k : ℕ) (e : Span) (left : a ≤ e.1)
    (c : compat (a,k) e) (maximal : e.1 = a → e.2 ≤ k) :
    e.2 ≤ k ∨ k < e.1 :=
  SiteConsistency.cut_dichotomy a k e left c maximal

theorem forced_whole (B : Finset Span) (w : Span → ℕ)
    (pos : ∀ e ∈ B, 0 < w e) (a b : ℕ) (edge : (a,b) ∈ B)
    (H : Finset Span) (best : H ∈ bestSets B w a b) : (a,b) ∈ H :=
  SiteConsistency.forced_whole B w pos a b edge H best

theorem value_rec (B : Finset Span) (w : Span → ℕ) (ok : ∀ e ∈ B, valid e)
    (pos : ∀ e ∈ B, 0 < w e) (a b : ℕ) (hab : a ≤ b) :
    optimum B w a b = whole B w a b + bestChild B w a b :=
  SiteConsistency.value_rec B w ok pos a b hab

theorem table_correct (B : Finset Span) (w : Span → ℕ) (ok : ∀ e ∈ B, valid e)
    (pos : ∀ e ∈ B, 0 < w e) (fuel a b : ℕ) (depth : b+1-a ≤ fuel) :
    table B w fuel a b = optimum B w a b :=
  SiteConsistency.table_correct B w ok pos fuel a b depth

theorem count_rec (B : Finset Span) (w : Span → ℕ) (ok : ∀ e ∈ B, valid e)
    (pos : ∀ e ∈ B, 0 < w e) (a b : ℕ) (hab : a ≤ b) :
    let d := optimum B w
    let c := countSets B w
    let v := bestChild B w a b
    c a b = (if d (a+1) b = v then c (a+1) b else 0) +
      (ends B a b).sum (fun k => if d a k + d (k+1) b = v
        then c a k * c (k+1) b else 0) :=
  SiteConsistency.count_rec B w ok pos a b hab

theorem marginal (B : Finset Span) (w : Span → ℕ) (ok : ∀ e ∈ B, valid e)
    (pos : ∀ e ∈ B, 0 < w e) (a b : ℕ) (hab : a ≤ b)
    (e : Span) (mem : e ∈ available B a b) :
    ((bestSets B w a b).filter fun H => e ∈ H).card =
      contexts B w e (b-a+1) a b * countSets B w e.1 e.2 :=
  SiteConsistency.marginal B w ok pos a b hab e mem

theorem table_bound (n m t : ℕ) (hn : t ≤ n) (hm : t ≤ 2*m) :
    t*t + t*m ≤ 3*(n*m) :=
  SiteConsistency.table_bound n m t hn hm

end SiteConsistencyChallenge
