module
public import StackOrientation.Count
@[expose] public noncomputable section
namespace StackOrientation
open Finset

variable {H : Graph} {r : ℕ} {T : Decomp}

theorem child_iff {i j} : j ∈ children T i ↔ j < T.count ∧ 0 < j ∧ T.parent j = i := by
  simp [children]

theorem tally (ht : Valid H T) (S : ℕ → State) (d : ℕ → ℕ)
    (rec : ∀ i < T.count, d i = charge H T i (S i) + ∑ j ∈ children T i, d j) :
    d 0 = familyCost H T S := by
  let F := (range T.count).erase 0
  have eq (i) : children T i = F.filter fun j => T.parent j = i := by
    ext j; simp only [child_iff,F,mem_filter,mem_erase,mem_range]; omega
  have child_sum : (∑ i ∈ range T.count, ∑ j ∈ children T i, d j) = ∑ j ∈ F, d j := by
    simp_rw [eq,sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro j h
    obtain ⟨ne,m⟩ := mem_erase.mp h
    have b := ht.2.1 _ (mem_range.mp m) (Nat.pos_of_ne_zero ne)
    have : T.parent j < T.count := b.trans (mem_range.mp m)
    simp [this]
  have h := sum_congr (s₁ := range T.count) rfl fun i hi => rec i (mem_range.mp hi)
  rw [sum_add_distrib,child_sum,←add_sum_erase _ d (mem_range.mpr ht.1)] at h
  exact Nat.add_right_cancel h

def total (H : Graph) (T : Decomp) (S : ℕ → State) (ht : Valid H T) (i : ℕ) : ℕ :=
  charge H T i (S i) + ∑ j ∈ (children T i).attach, total H T S ht j.val
termination_by T.count - i
decreasing_by
  obtain ⟨a,b,c⟩ := child_iff.mp j.property
  have := ht.2.1 _ a b
  omega

theorem total_step (ht : Valid H T) (S : ℕ → State) (i) :
    total H T S ht i = charge H T i (S i) + ∑ j ∈ children T i, total H T S ht j := by
  rw [total]
  exact congrArg (_ + ·) (sum_attach _ _)

theorem total_reach (ht : Valid H T) {S : ℕ → State} (hs : Compatible H r T S)
    (h i : ℕ) (hi : i < T.count) (limit : T.count ≤ i+h) :
    TableReach H r T h i (S i) (total H T S ht i) := by
  induction h generalizing i with
  | zero => omega
  | succ h ih =>
    rw [TableReach]
    refine ⟨hs.1 _ hi,S,total H T S ht,?_,total_step _ _ _⟩
    intro j hj
    obtain ⟨a,b,rfl⟩ := child_iff.mp hj
    have lt := ht.2.1 j a b
    refine ⟨?_,ih j a (by omega)⟩
    unfold Agree
    rw [inter_comm]
    exact (hs.2 j a b).symm

abbrev Row := State × ℕ × ℕ

def active (H : Graph) (r : ℕ) (T : Decomp) (i : ℕ) (x : Row) : Prop :=
  TableReach H r T x.2.2 i x.1 x.2.1

theorem unfold_row (i) (x : Row) (h : active H r T i x) :
    Fits H r (T.bag i) x.1 ∧ ∃ y : ℕ → Row,
      (∀ j ∈ children T i, Agree T i j x.1 (y j).1 ∧ active H r T j (y j)) ∧
      x.2.1 = charge H T i x.1 + ∑ j ∈ children T i, (y j).2.1 := by
  rcases x with ⟨s,d,k⟩
  cases k with
  | zero =>
    obtain ⟨a,b,c⟩ := h
    exact ⟨a,fun _ => ([],0,0),by simp [b],by simpa [b] using c⟩
  | succ k =>
    change TableReach H r T (k+1) i s d at h
    rw [TableReach] at h
    obtain ⟨a,S,D,b,c⟩ := h
    exact ⟨a,fun j => (S j,D j,k),b,c⟩

open Classical in
def expand (H : Graph) (r : ℕ) (T : Decomp) (i : ℕ) (x : Row) : ℕ → Row :=
  if a : active H r T i x then (unfold_row i x a).2.choose else fun _ => ([],0,0)

theorem expand_spec (i) (x : Row) (a : active H r T i x) :
    (∀ j ∈ children T i, Agree T i j x.1 (expand H r T i x j).1 ∧
      active H r T j (expand H r T i x j)) ∧
    x.2.1 = charge H T i x.1 + ∑ j ∈ children T i, (expand H r T i x j).2.1 := by
  rw [expand,dite_eq_left a]
  exact (unfold_row i x a).2.choose_spec

def assign (H : Graph) (r : ℕ) (T : Decomp) (ht : Valid H T) (root : Row) (i : ℕ) : Row :=
  if _h : i < T.count ∧ 0 < i then
    expand H r T (T.parent i) (assign H r T ht root (T.parent i)) i
  else root
termination_by i
decreasing_by exact ht.2.1 _ _h.1 _h.2

theorem recover (ht : Valid H T) (root : Row) (a : active H r T 0 root) :
    ∃ S, Compatible H r T S ∧ familyCost H T S = root.2.1 := by
  let X := assign H r T ht root
  let S := fun i => (X i).1
  let d := fun i => (X i).2.1
  have start : X 0 = root := by simp [X,assign]
  have down (i j) (m : j ∈ children T i) : X j = expand H r T i (X i) j := by
    obtain ⟨u,v,rfl⟩ := child_iff.mp m
    unfold X
    rw [assign,dite_eq_left ⟨u,v⟩]
  have legal (i) (hi : i < T.count) : active H r T i (X i) := by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      by_cases z : i = 0
      · subst i; rw [start]; exact a
      have p := Nat.pos_of_ne_zero z
      have b := ht.2.1 i hi p
      have m : i ∈ children T (T.parent i) := child_iff.mpr ⟨hi,p,rfl⟩
      rw [down _ _ m]
      exact ((expand_spec _ _ (ih _ b (b.trans hi))).1 i m).2
  refine ⟨S,⟨fun i hi => (unfold_row _ _ (legal _ hi)).1,?_⟩,?_⟩
  · intro i hi p
    have b := ht.2.1 i hi p
    have m : i ∈ children T (T.parent i) := child_iff.mpr ⟨hi,p,rfl⟩
    have q := ((expand_spec _ _ (legal _ (b.trans hi))).1 i m).1
    rw [←down _ _ m] at q
    unfold Agree
    rw [inter_comm]
    exact q.symm
  have eq (i) (hi : i < T.count) : d i = charge H T i (S i) + ∑ j ∈ children T i, d j := by
    rw [show d i = _ from (expand_spec _ _ (legal _ hi)).2]
    congr 1
    exact sum_congr rfl fun j hj => congrArg (fun z : Row => z.2.1) (down _ _ hj).symm
  rw [←tally ht S d eq]
  simp [d,start]

theorem table_exact {G : Graph} {e : Arc} {r : ℕ} {T : Decomp}
    (hG : Binary G) (he : e ∈ G.edges) (hr : r ∉ G.vertices)
    (hT : Valid (split G e r) T) (c : ℕ) :
    (∃ s, TableReach (split G e r) r T T.count 0 s c) ↔
      ∃ A, oriented (split G e r) r A ∧ «stacks» A = c := by
  rw [←compatible_cost_iff hG he hr hT]
  constructor
  · rintro ⟨s,h⟩
    exact recover hT (s,c,T.count) (r:=r) h
  rintro ⟨S,hs,rfl⟩
  rw [←tally hT S (total _ _ _ hT) (fun i _ => total_step hT S i)]
  exact ⟨_,total_reach hT hs _ _ hT.1 (by omega)⟩

end StackOrientation
