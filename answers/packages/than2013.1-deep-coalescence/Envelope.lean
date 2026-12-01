import Profiles

/-! Arbitrary-size species-tree bound. A clade omitting d taxa can hit at
most min(d,k) gene clades in a layer of width k. -/
namespace HeightProfile

def hit (ks : List Nat) (d : Nat) := (ks.map (min d)).sum
def loss (ks : List Nat) (d : Nat) := (ks.map (fun k => k-d)).sum
def penalty (ks : List Nat) := (ks.map triangle).sum
def envelope (ks : List Nat) (n s : Nat) := s-1-loss ks (n-s)

theorem hit_loss (ks : List Nat) (d : Nat) : hit ks d + loss ks d = ks.sum := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    simp only [hit,loss,List.map_cons,List.sum_cons] at *; omega

theorem hit_ge (ks : List Nat) (d : Nat) : min d ks.sum ≤ hit ks d := by
  induction ks with
  | nil => simp [hit]
  | cons k ks ih =>
    simp only [hit,List.map_cons,List.sum_cons] at *; omega

theorem no_loss (ks : List Nat) (d : Nat) (h : ∀ k ∈ ks, k ≤ d) : loss ks d = 0 := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    have a := h k (by simp)
    have b := ih (fun j hj => h j (by simp [hj]))
    simp only [loss,List.map_cons,List.sum_cons] at *; omega

theorem envelope_tent {ks : List Nat} {c n s : Nat} (hm : c+ks.sum+1 = n)
    (hc : 2*c ≤ n) (cap : ∀ k ∈ ks, k ≤ c) (hs : s ≤ n) :
    min (s-1) (n-s) ≤ envelope (c::ks) n s := by
  by_cases hd : c ≤ n-s
  · have allsmall : ∀ k ∈ c::ks, k ≤ n-s := by
      intro k h
      cases List.mem_cons.mp h with
      | inl eq => omega
      | inr mem => exact Nat.le_trans (cap _ mem) hd
    rw [envelope, no_loss _ _ allsmall, Nat.sub_zero]; omega
  · have h1 := hit_loss (c::ks) (n-s)
    have h2 := hit_ge ks (n-s)
    simp only [hit,List.map_cons,List.sum_cons] at h1 h2
    unfold envelope; omega

/-- Sum of a size-dependent bound over sizes 1 through m. -/
def capSum (f : Nat → Nat) (m : Nat) := total (fun i => f (i+1)) m

private theorem shiftSum (f : Nat → Nat) (b k : Nat) :
    capSum f (b+k) = capSum f b + total (fun i => f (b+i+1)) k := by
  induction k with
  | zero => simp [total]
  | succ k ih =>
    change capSum f (b+k) + f (b+k+1) = capSum f b + (total _ k + f (b+k+1))
    rw [ih]; omega

private theorem triangular_lower (f : Nat → Nat) (k : Nat)
    (h : ∀ j, j < k → k-j ≤ f j) : triangle (k+1) ≤ total f k := by
  induction k generalizing f with
  | zero => simp [triangle,total]
  | succ k ih =>
    have tail := ih (fun j => f (j+1)) (by
      intro j hj
      have hh := h (j+1) (by omega)
      simpa using hh)
    have lead := h 0 (by omega)
    have shift : ∀ t, total f (t+1) = f 0 + total (fun j => f (j+1)) t := by
      intro t
      induction t with
      | zero => simp [total]
      | succ t ht =>
        change total f (t+1) + f (t+1) = f 0 + (total _ t + f (t+1))
        rw [ht]; omega
    rw [shift]; simp only [triangle] at *; omega

private theorem smallSum (f : Nat → Nat) (a : Nat) (h : ∀ i, 1 ≤ i → i ≤ a → f i ≤ i-1) :
    capSum f a ≤ triangle a := by
  induction a with
  | zero => exact Nat.le_refl _
  | succ a ih =>
    have h1 := ih (fun i hi hj => h i hi (by omega))
    have h2 := h (a+1) (by omega) (by omega)
    change capSum f a + f (a+1) ≤ triangle a + a
    omega

theorem split_bound (f : Nat → Nat) (n a b : Nat) (ha : 0 < a) (hab : a ≤ b)
    (hn : a+b ≤ n) (upper : ∀ i, f i ≤ i-1)
    (tent : ∀ s, s ≤ n → min (s-1) (n-s) ≤ f s) :
    capSum f a + capSum f b + f (a+b) ≤ capSum f (a+b) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
  have small := smallSum f (k+1) (fun i _ _ => upper i)
  have large := triangular_lower (fun j => f (b+j+1)) k (by
    intro j hj
    change k-j ≤ f (b+j+1)
    have ht := tent (b+j+1) (by omega)
    omega)
  have he : k+1+b = b+k+1 := by omega
  rw [he]
  change _ ≤ capSum f (b+k) + f (b+k+1)
  change capSum f (k+1) + capSum f b + f (b+k+1) ≤ capSum f (b+k) + f (b+k+1)
  rw [shiftSum f b k]; omega

inductive BranchTree (α : Type) where
  | leaf (taxon : α)
  | fork (left right : BranchTree α)
deriving Repr

namespace BranchTree
def size : BranchTree α → Nat
  | .leaf _ => 1
  | .fork l r => l.size+r.size

theorem size_pos (s : BranchTree α) : 0 < s.size := by
  induction s with
  | leaf => simp [size]
  | fork _ _ _ _ => simp only [size]; omega

def score (w : BranchTree α → Nat) : BranchTree α → Nat
  | .leaf _ => 0
  | .fork l r => score w l + score w r + w (.fork l r)

def CladeBound (w : BranchTree α → Nat) (f : Nat → Nat) : BranchTree α → Prop
  | .leaf _ => True
  | .fork l r => w (.fork l r) ≤ f (l.size+r.size) ∧ CladeBound w f l ∧ CladeBound w f r

theorem score_le (w : BranchTree α → Nat) (f : Nat → Nat) (n : Nat)
    (upper : ∀ i, f i ≤ i-1) (tent : ∀ s, s ≤ n → min (s-1) (n-s) ≤ f s)
    (s : BranchTree α) (hn : s.size ≤ n) (hb : CladeBound w f s) :
    score w s ≤ capSum f s.size := by
  induction s with
  | leaf => simp [score]
  | fork l r hl hr =>
    change l.size+r.size ≤ n at hn
    obtain ⟨h,bl,br⟩ := hb
    have lbound := hl (by omega) bl
    have rbound := hr (by omega) br
    simp only [score,size]
    by_cases ord : l.size ≤ r.size
    · have := split_bound f n _ _ l.size_pos ord hn upper tent; omega
    · have hh := split_bound f n _ _ r.size_pos (by omega : r.size ≤ l.size)
          (by omega) upper tent
      rw [Nat.add_comm r.size l.size] at hh
      omega
end BranchTree

/-- The arithmetic identity turning the caterpillar's accumulated deficits
into the number of equal-height pairs. -/
theorem summed_loss (ks : List Nat) (bound : Nat) (h : ∀ k ∈ ks, k ≤ bound+1) :
    total (fun j => loss ks (j+1)) bound = penalty ks := by
  induction ks with
  | nil =>
    simp only [loss,List.map_nil,List.sum_nil,penalty]
    induction bound with
    | zero => rfl
    | succ b ih => simp [total,ih (by simp)]
  | cons k ks ih =>
    have hk := h k (by simp)
    have ht := ih (fun x hx => h x (by simp [hx]))
    change total (fun j => k-(j+1) + loss ks (j+1)) bound = triangle k + penalty ks
    rw [total_add, ht]
    suffices total (fun j => k-(j+1)) bound = triangle k by omega
    have diag : ∀ m, total (fun j => k-(j+1)) m + triangle (k-m) = triangle k := by
      intro m
      induction m with
      | zero => simp [total]
      | succ m ih =>
        by_cases hmk : m < k
        · have eq : k-m = (k-(m+1))+1 := by omega
          rw [eq] at ih; simp only [total,triangle] at *; omega
        · have e : k-m=0 := by omega
          have e' : k-(m+1)=0 := by omega
          simp only [e,e',triangle,total,Nat.add_zero] at *; exact ih
    have x := diag bound
    have : k-bound=0 ∨ k-bound=1 := by omega
    rcases this with e | e <;> rw [e] at x <;> simpa [triangle] using x

private theorem sum_reverse_index (f : Nat → Nat) (N : Nat) :
    total (fun i => f (N-1-i)) N = total f N := by
  have peel (q : Nat → Nat) : ∀ k, total q (k+1) = q 0 + total (fun j => q (j+1)) k := by
    intro k
    induction k with
    | zero => simp [total]
    | succ k ih =>
      change total q (k+1)+q (k+1) = q 0 + (total _ k + q (k+1))
      rw [ih]; omega
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [peel _ N]
    simp only [Nat.add_sub_cancel,Nat.sub_zero,total]
    have e : (fun j => f (N-(j+1))) = (fun j => f (N-1-j)) := by
      funext j; congr 1; omega
    rw [e,ih]; omega

theorem budget_identity (ks : List Nat) (n : Nat) (hn : 0<n) (mass : ks.sum+1=n)
    (leaves : ∀ k ∈ ks, k ≤ n-1) :
    capSum (envelope ks n) n + penalty ks = triangle (n-1) := by
  have H (s : Nat) (lo : 0<s) (hi : s<n) :
      envelope ks n s + loss ks (n-s) = s-1 := by
    have a := hit_loss ks (n-s)
    have b := hit_ge ks (n-s)
    -- For d omitted leaves, hit ≥ d (up to the total mass).
    unfold envelope; omega
  have root : envelope ks n n = 0 := by
    have eq := hit_loss ks 0
    have hzero : ∀ ps : List Nat, hit ps 0 = 0 := by
      intro ps
      induction ps with
      | nil => rfl
      | cons k ks ih => simpa [hit] using ih
    have hz := hzero ks
    unfold envelope; simp only [Nat.sub_self]; omega
  let N := n-1
  have e : n = N+1 := by dsimp [N]; omega
  have eqroot : capSum (envelope ks n) n = capSum (envelope ks n) N := by
    calc
      _ = capSum (envelope ks n) (N+1) := congrArg (capSum (envelope ks n)) e
      _ = capSum (envelope ks n) N := by
        change capSum _ N + envelope ks n (N+1) = _
        rw [← e,root,Nat.add_zero]
  have point : ∀ j, j<N → envelope ks n (j+1)+loss ks (n-(j+1))=j := by
    intro j hj
    simpa using H (j+1) (by omega) (by omega)
  have acc : ∀ t ≤ N, total (fun j => envelope ks n (j+1) + loss ks (n-(j+1))) t = triangle t := by
    intro t ht
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [total,triangle,ih (by omega),point t (by omega)]
  have massLoss := summed_loss ks N (by intro k hk; have := leaves k hk; omega)
  have rev := sum_reverse_index (fun j => loss ks (j+1)) N
  have same : total (fun j => loss ks (n-(j+1))) N = penalty ks := by
    rw [← massLoss,← rev]
    apply Nat.le_antisymm
    all_goals apply total_le <;> intro j hj <;> dsimp only
    all_goals have he : n-(j+1)=N-1-j+1 := by omega
    all_goals rw [he] <;> exact Nat.le_refl _
  rw [eqroot]
  have agg := acc N (by omega)
  rw [total_add,same] at agg
  exact agg

end HeightProfile
