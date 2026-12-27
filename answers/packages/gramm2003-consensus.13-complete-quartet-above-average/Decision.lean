module
public import CompleteKernel

@[expose] public section
namespace CompleteQuartets
open Finset
variable {X : Type*} [DecidableEq X] [Fintype X]

def depth : Tree X → ℕ
  | .leaf _ => 0
  | .fork l r => max (depth l) (depth r)+1

omit [Fintype X] in
private theorem leaves_pos (t:Tree X) : 0<(leaves t).card := by
  induction t with
  | leaf x => simp [leaves]
  | fork l r hl _ => exact lt_of_lt_of_le hl (card_le_card (subset_union_left ..))

omit [Fintype X] in
theorem depth_lt_size (t:Tree X) (ht:Proper t) : depth t<(leaves t).card := by
  induction t with
  | leaf x => simp [depth,leaves]
  | fork l r il ir =>
    obtain ⟨pl,pr,dis⟩ := ht
    simp only [depth,leaves,card_union_of_disjoint dis]
    have := il pl; have := ir pr; have := leaves_pos l; have := leaves_pos r
    omega

/-- All proper binary trees of bounded depth with leaf labels drawn from U. -/
def candidates (U:Finset X) : ℕ→Finset (Tree X)
  | 0 => U.image Tree.leaf
  | d+1 =>
    let prev := candidates U d
    U.image Tree.leaf ∪ ((prev.product prev).filter (fun p=>Disjoint (leaves p.1) (leaves p.2))).image
      (fun p=>Tree.fork p.1 p.2)

omit [Fintype X] in
theorem candidates_iff (U:Finset X) (d:ℕ) (t:Tree X) :
    t∈candidates U d ↔ Proper t ∧ leaves t⊆U ∧ depth t≤d := by
  induction d generalizing t with
  | zero => cases t with
    | leaf => simp [candidates,Proper,leaves,depth]
    | fork => simp [candidates,depth]
  | succ d ih =>
    cases t with
    | leaf x => simp [candidates,Proper,leaves,depth]
    | fork l r =>
      simp [candidates,ih,Proper,leaves,depth,union_subset_iff,max_le_iff,and_assoc]
      tauto

def displaysB (q:Vote X) : Tree X→Bool
  | .leaf x => decide ((q 0=x ∧ q 1=x ∧ q 2≠x ∧ q 3≠x) ∨ (q 2=x ∧ q 3=x ∧ q 0≠x ∧ q 1≠x))
  | .fork l r => let S := leaves l ∪ leaves r
                 decide ((q 0∈S ∧ q 1∈S ∧ q 2∉S ∧ q 3∉S) ∨ (q 2∈S ∧ q 3∈S ∧ q 0∉S ∧ q 1∉S)) ||
                   displaysB q l || displaysB q r

omit [Fintype X] in
theorem displaysB_iff (q:Vote X) (T:Tree X) : displaysB q T=true ↔ shows q T := by
  induction T with
  | leaf => simp [displaysB,shows,cut]
  | fork l r hl hr => simp [displaysB,shows,cut,hl,hr,or_assoc]

def pointsB (B:Complete X) (T:Tree X) := (B.rows.filter (fun q=>displaysB q T)).card

theorem pointsB_eq (B:Complete X) (T:Tree X) : pointsB B T=score B (some T) := by
  classical
  unfold pointsB score
  congr 1
  exact filter_congr (fun q _=>displaysB_iff q T)

def retained (B:Complete X) (k:ℕ) : Bool :=
  decide (((candidates univ (Fintype.card X)).filter (fun T=>leaves T=univ ∧ B.rows.card+3*k≤3*pointsB B T)).Nonempty)

def feasible (B:Complete X) (k:ℕ) : Prop :=
  ∃T:Tree X,Proper T ∧ leaves T=univ ∧ B.rows.card+3*k≤3*score B (some T)

theorem retained_iff (B:Complete X) (k:ℕ) : retained B k=true ↔ feasible B k := by
  classical
  unfold retained
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨T,ht⟩
    obtain ⟨cand,full,ok⟩ := mem_filter.mp ht
    exact ⟨T,((candidates_iff ..).mp cand).1,full,by simpa only [pointsB_eq] using ok⟩
  · rintro ⟨T,pt,ft,ok⟩
    have bound := depth_lt_size T pt
    rw [ft,card_univ] at bound
    exact ⟨T,mem_filter.mpr ⟨(candidates_iff ..).mpr ⟨pt,subset_univ _,bound.le⟩,ft,by simpa only [pointsB_eq] using ok⟩⟩

def kernelDecide (B:Complete X) (k:ℕ) : Bool :=
  if 96*k≤(Fintype.card X/4)^2 then true else retained B k

theorem kernel_correct (B:Complete X) (k:ℕ) (hn:4≤Fintype.card X) :
    kernelDecide B k=true ↔ feasible B k := by
  unfold kernelDecide
  split
  · rename_i enough
    exact iff_of_true rfl (square_cutoff B hn k enough)
  · exact retained_iff B k

theorem retained_size (n k :ℕ) (keep:¬96*k≤(n/4)^2) : n≤4*Nat.sqrt (96*k-1)+3 := by
  have s : n/4≤Nat.sqrt (96*k-1) := Nat.le_sqrt.mpr (by nlinarith [show (n/4)^2≤96*k-1 by omega,sq (n/4)])
  omega

end CompleteQuartets
