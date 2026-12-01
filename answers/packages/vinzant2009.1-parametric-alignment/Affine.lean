import Std

/-! Global alignments with substitution costs and affine gaps.
A gap run of length l costs opening + l * extension. -/
namespace ParametricAlignment.Affine
open List

inductive State where | neutral | del | ins
  deriving DecidableEq
inductive Col (α : Type) where | diag (a b : α) | del (a : α) | ins (b : α)
  deriving DecidableEq

def top : List (Col α) → List α
  | [] => []
  | .diag a _ :: t | .del a :: t => a :: top t
  | .ins _ :: t => top t

def bottom : List (Col α) → List α
  | [] => []
  | .diag _ b :: t | .ins b :: t => b :: bottom t
  | .del _ :: t => bottom t

def fee (g : Nat) (prev next : State) := if prev = next then 0 else g

def cost (c : α → α → Nat) (e g : Nat) : State → List (Col α) → Nat
  | _, [] => 0
  | _, .diag a b :: t => c a b + cost c e g .neutral t
  | s, .del _ :: t => e + fee g s .del + cost c e g .del t
  | s, .ins _ :: t => e + fee g s .ins + cost c e g .ins t

private theorem state_diff (c : α → α → Nat) (e g : Nat) (s t : State) (cs : List (Col α)) :
    cost c e g s cs ≤ g + cost c e g t cs := by
  cases cs with
  | nil => simp [cost]
  | cons h cs => cases h <;> cases s <;> cases t <;> simp [cost, fee] <;> omega

private theorem from_del (c : α → α → Nat) (e g : Nat) (cs : List (Col α)) :
    cost c e g .del cs ≤ cost c e g .neutral cs := by
  cases cs with
  | nil => simp [cost]
  | cons h ts => cases h <;> simp [cost, fee] <;> omega

private theorem del_run (c : α → α → Nat) (e g : Nat) (xs : List α) (tail : List (Col α)) :
    cost c e g .del (xs.map Col.del ++ tail) = xs.length * e + cost c e g .del tail := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [cost, fee, ih, Nat.succ_mul]; omega

private theorem del_start (c : α → α → Nat) (e g : Nat) (xs : List α) (tail : List (Col α)) :
    cost c e g .neutral (xs.map Col.del ++ tail) ≤
      xs.length * e + g + cost c e g .del tail := by
  cases xs with
  | nil => simpa using state_diff c e g .neutral .del tail
  | cons a xs => simp [cost, fee, del_run, Nat.succ_mul]; omega

private theorem rows_del (xs : List α) (tail : List (Col α)) :
    top (xs.map Col.del ++ tail) = xs ++ top tail ∧
    bottom (xs.map Col.del ++ tail) = bottom tail := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [top, bottom, ih]

private theorem first_lower {t : List (Col α)} (h : bottom t = a :: y) :
    (∃ xs : List α, ∃ b r, t = xs.map Col.del ++ .diag b a :: r) ∨
    (∃ xs : List α, ∃ r, t = xs.map Col.del ++ .ins a :: r) := by
  induction t with
  | nil => simp [bottom] at h
  | cons p t ih =>
    cases p with
    | diag b a' => simp [bottom] at h; exact Or.inl ⟨[], b, t, by simp [h.1]⟩
    | ins a' => simp [bottom] at h; exact Or.inr ⟨[], t, by simp [h.1]⟩
    | del b =>
      rcases ih h with ⟨xs,b',r,ht⟩ | ⟨xs,r,ht⟩
      · exact Or.inl ⟨b :: xs,b',r,by simp [ht]⟩
      · exact Or.inr ⟨b :: xs,r,by simp [ht]⟩

private theorem peel_del (c : α → α → Nat) (e g : Nat)
    {t : List (Col α)} (h : bottom t = a :: y) (credit : Nat)
    (hgap : credit ≤ 2*e) (hdiag : ∀ b, credit ≤ c b a) :
    ∃ u, top u = top t ∧ bottom u = y ∧
      credit + cost c e g .neutral u ≤ cost c e g .neutral (.del a :: t) := by
  rcases first_lower h with ⟨xs,b,r,rfl⟩ | ⟨xs,r,rfl⟩
  · let v := xs ++ [b]
    refine ⟨v.map Col.del ++ r, ?_, ?_, ?_⟩
    · simp [rows_del, v, top]
    · simpa [rows_del, bottom] using (List.cons.inj (by simpa [rows_del, bottom] using h : a :: bottom r = a :: y)).2
    · have hb := hdiag b
      have hd := del_start c e g v r
      have ht := from_del c e g r
      simp only [v, length_append, length_cons, length_nil, Nat.zero_add, Nat.succ_mul,
        Nat.add_mul, Nat.one_mul] at hd
      simp only [v, cost, fee, del_run]; simp at *; omega
  · refine ⟨xs.map Col.del ++ r, ?_, ?_, ?_⟩
    · simp [rows_del, top]
    · simpa [rows_del] using (List.cons.inj (by simpa [rows_del, bottom] using h : a :: bottom r = a :: y)).2
    · have hd := del_start c e g xs r
      have ht := state_diff c e g .del .ins r
      simp [cost, fee, del_run]; omega

def swap : Col α → Col α
  | .diag a b => .diag b a
  | .del a => .ins a
  | .ins b => .del b

def flip : State → State
  | .neutral => .neutral
  | .del => .ins
  | .ins => .del

private theorem swap_rows (t : List (Col α)) :
    top (t.map swap) = bottom t ∧ bottom (t.map swap) = top t := by
  induction t with
  | nil => simp [top, bottom]
  | cons p t ih => cases p <;> simp [top, bottom, swap, ih]

private theorem swap_cost (c : α → α → Nat) (e g : Nat) (s : State) (t : List (Col α)) :
    cost (fun b a => c a b) e g (flip s) (t.map swap) = cost c e g s t := by
  induction t generalizing s with
  | nil => rfl
  | cons p t ih =>
    cases p <;> cases s <;> simp [cost, fee, flip, swap, ← ih .neutral, ← ih .ins, ← ih .del]

/-- Delete a common first letter from an arbitrary competing path, obtaining
a path of the two tails with no greater cost from a neutral state. -/
theorem peel_with_credit (c : α → α → Nat) (e g : Nat) {a : α} {x y : List α}
    (t : List (Col α)) (hx : top t = a :: x) (hy : bottom t = a :: y)
    (credit : Nat) (hgap : credit ≤ 2*e)
    (hleft : ∀ b, credit ≤ c b a) (hright : ∀ b, credit ≤ c a b) :
    ∃ u, top u = x ∧ bottom u = y ∧ credit + cost c e g .neutral u ≤ cost c e g .neutral t := by
  cases t with
  | nil => simp [top] at hx
  | cons p t =>
    cases p with
    | diag b d =>
      simp [top] at hx; simp [bottom] at hy
      exact ⟨t,hx.2,hy.2,by simpa only [cost, hx.1, hy.1] using Nat.add_le_add_right (hleft a) _⟩
    | del b =>
      simp [top] at hx
      simpa [hx.1,hx.2] using peel_del c e g (t := t) hy credit hgap hleft
    | ins b =>
      simp [bottom] at hy
      obtain ⟨heq, htail⟩ := hy
      subst b
      have h : bottom (t.map swap) = a :: x := (swap_rows t).2.trans hx
      obtain ⟨v,ht,hb,hc⟩ := peel_del (fun b a => c a b) e g h credit hgap hright
      refine ⟨v.map swap,(swap_rows v).1.trans hb,(swap_rows v).2.trans (ht.trans ((swap_rows t).1.trans htail)),?_⟩
      have h1 := swap_cost (fun b a => c a b) e g .neutral v
      have h2 := swap_cost c e g .neutral (.ins a :: t)
      simp only [flip, List.map_cons, swap] at h1 h2
      rw [h1, ← h2]; exact hc

theorem peel (c : α → α → Nat) (e g : Nat) {a : α} {x y : List α}
    (t : List (Col α)) (hx : top t = a :: x) (hy : bottom t = a :: y) :
    ∃ u, top u = x ∧ bottom u = y ∧ cost c e g .neutral u ≤ cost c e g .neutral t := by
  simpa using peel_with_credit c e g t hx hy 0 (Nat.zero_le _) (fun _ => Nat.zero_le _)
    (fun _ => Nat.zero_le _)

/-- The lower bound for every alignment after adding an arbitrary common prefix. -/
theorem peel_prefix (c : α → α → Nat) (e g : Nat) (p x y : List α)
    (t : List (Col α)) (hx : top t = p ++ x) (hy : bottom t = p ++ y) :
    ∃ u, top u = x ∧ bottom u = y ∧ cost c e g .neutral u ≤ cost c e g .neutral t := by
  induction p generalizing t with
  | nil => exact ⟨t,hx,hy,Nat.le_refl _⟩
  | cons a p ih =>
    obtain ⟨u,hx',hy',hc⟩ := peel c e g t hx hy
    obtain ⟨v,hx'',hy'',hd⟩ := ih u hx' hy'
    exact ⟨v,hx'',hy'',Nat.le_trans hd hc⟩

def exactPairs [DecidableEq α] : List (Col α) → Nat
  | [] => 0
  | .diag a b :: t => (if a = b then 1 else 0) + exactPairs t
  | _ :: t => exactPairs t

def excess [DecidableEq α] (c : α → α → Nat) (e : Nat) : List (Col α) → Nat
  | [] => 0
  | .diag a b :: t => (if a = b then 0 else c a b - 2 * e) + excess c e t
  | _ :: t => excess c e t

def runs : State → List (Col α) → Nat
  | _, [] => 0
  | _, .diag _ _ :: t => runs .neutral t
  | s, .del _ :: t => fee 1 s .del + runs .del t
  | s, .ins _ :: t => fee 1 s .ins + runs .ins t

/-- Conservation identity for any actual affine alignment in the region
where every mismatch costs at least two extension units. -/
theorem accounting [DecidableEq α] (c : α → α → Nat) (e g : Nat)
    (hdiag : ∀ a, c a a = 0) (hmin : ∀ a b, a ≠ b → 2*e ≤ c a b)
    (s : State) (t : List (Col α)) :
    cost c e g s t + (2*e) * exactPairs t =
      e * ((top t).length + (bottom t).length) + excess c e t + g * runs s t := by
  induction t generalizing s with
  | nil => simp [cost, exactPairs, top, bottom, excess, runs]
  | cons p t ih =>
    cases p with
    | diag a b =>
      have ht := ih .neutral
      have hlen : (top t).length + 1 + ((bottom t).length + 1) =
          ((top t).length + (bottom t).length) + 2 := by omega
      by_cases hab : a = b
      · subst b; simp [cost, top, bottom, runs, excess, exactPairs, hdiag,
          hlen, Nat.mul_add, Nat.mul_comm e 2, Nat.add_mul] at *; omega
      · have := hmin a b hab
        simp [cost, top, bottom, runs, excess, exactPairs, hab, hlen, Nat.mul_add,
          Nat.mul_comm e 2] at *; omega
    | del a =>
      have ht := ih .del
      have hlen : (top t).length + 1 + (bottom t).length =
          ((top t).length + (bottom t).length) + 1 := by omega
      cases s <;> simp [cost, exactPairs, top, bottom, excess, runs, hlen,
        fee, Nat.mul_add] at * <;> omega
    | ins a =>
      have ht := ih .ins
      cases s <;> simp [cost, exactPairs, top, bottom, excess, runs, fee,
        ← Nat.add_assoc, Nat.mul_add] at * <;> omega

/-- Wall comparing the two realized arms with one mismatch-class cost.
The equalities use cross multiplication, so natural subtraction is absent. -/
theorem switch_comparison (e g c p r h L k : Nat) (hL : L + k = h) :
    2 * L * e + 2 * g + 2 * p * c + 2 * r * (e + g) ≤ 2 * h * e + 2 * g ↔
      p * c + r * (e + g) ≤ k * e := by
  subst h
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc]
  omega

/-- The three legal first moves, with the preceding gap state made explicit. -/
def distance (c : α → α → Nat) (e g : Nat) (s : State) (x y : List α) : Nat :=
  match x, y with
  | [], [] => 0
  | _ :: u, [] => e + fee g s .del + distance c e g .del u []
  | [], _ :: v => e + fee g s .ins + distance c e g .ins [] v
  | a :: u, b :: v => min (c a b + distance c e g .neutral u v)
      (min (e + fee g s .del + distance c e g .del u (b :: v))
           (e + fee g s .ins + distance c e g .ins (a :: u) v))
termination_by x.length + y.length

theorem distance_le_cost (c : α → α → Nat) (e g : Nat) (s : State) (t : List (Col α)) :
    distance c e g s (top t) (bottom t) ≤ cost c e g s t := by
  induction t generalizing s with
  | nil => simp [top, bottom, cost, distance]
  | cons p t ih =>
    cases p with
    | diag a b =>
      have h := ih .neutral
      simp only [top, bottom, cost, distance]; omega
    | del a =>
      have h := ih .del
      cases hb : bottom t <;> rw [hb] at h <;>
        simp only [top, bottom, cost, hb, distance] <;> omega
    | ins a =>
      have h := ih .ins
      cases ht : top t <;> rw [ht] at h <;>
        simp only [top, bottom, cost, ht, distance] <;> omega

theorem distance_attained (c : α → α → Nat) (e g : Nat) (s : State) (x y : List α) :
    ∃ t, top t = x ∧ bottom t = y ∧ cost c e g s t = distance c e g s x y := by
  cases x with
  | nil =>
    cases y with
    | nil => exact ⟨[], rfl, rfl, by simp [cost, distance]⟩
    | cons b v =>
      obtain ⟨t,ht,hb,hc⟩ := distance_attained c e g .ins [] v
      exact ⟨.ins b :: t, ht, by simp [bottom,hb], by simp [cost,distance,hc]⟩
  | cons a u =>
    cases y with
    | nil =>
      obtain ⟨t,ht,hb,hc⟩ := distance_attained c e g .del u []
      exact ⟨.del a :: t, by simp [top,ht], hb, by simp [cost,distance,hc]⟩
    | cons b v =>
      rw [distance]
      by_cases hp : c a b + distance c e g .neutral u v ≤
          min (e + fee g s .del + distance c e g .del u (b::v))
              (e + fee g s .ins + distance c e g .ins (a::u) v)
      · obtain ⟨t,ht,hb,hc⟩ := distance_attained c e g .neutral u v
        exact ⟨.diag a b :: t, by simp [top,ht], by simp [bottom,hb], by simp [cost,hc,Nat.min_eq_left hp]⟩
      · rw [Nat.min_eq_right (by omega)]
        by_cases hd : e + fee g s .del + distance c e g .del u (b :: v) ≤
                       e + fee g s .ins + distance c e g .ins (a :: u) v
        · obtain ⟨t,ht,hb,hc⟩ := distance_attained c e g .del u (b::v)
          exact ⟨.del a :: t, by simp [top,ht], hb, by simp [cost,hc,Nat.min_eq_left hd]⟩
        · obtain ⟨t,ht,hb,hc⟩ := distance_attained c e g .ins (a::u) v
          exact ⟨.ins b :: t, ht, by simp [bottom,hb], by simp only [cost,hc]; omega⟩
termination_by x.length + y.length
decreasing_by all_goals simp_wf <;> omega

theorem distance_prefix {α : Type} (c : α → α → Nat) (e g : Nat) (hdiag : ∀ a, c a a = 0)
    (p x y : List α) :
    distance c e g .neutral (p ++ x) (p ++ y) = distance c e g .neutral x y := by
  apply Nat.le_antisymm
  · induction p with
    | nil => simp
    | cons a p ih =>
      simp only [cons_append, distance, hdiag, Nat.zero_add]
      exact Nat.le_trans (Nat.min_le_left ..) ih
  · obtain ⟨t,hx,hy,hc⟩ := distance_attained c e g .neutral (p ++ x) (p ++ y)
    obtain ⟨u,ux,uy,hu⟩ := peel_prefix c e g p x y t hx hy
    have h := distance_le_cost c e g .neutral u
    rw [ux,uy] at h
    omega

private def mode : Col α → State
  | .diag _ _ => .neutral
  | .del _ => .del
  | .ins _ => .ins

private def rebate (g : Nat) : State → State → Nat
  | .del, .del | .ins, .ins => g
  | _, _ => 0

private theorem rebate_symm (g : Nat) (s t : State) : rebate g s t = rebate g t s := by
  cases s <;> cases t <;> rfl

private theorem cost_head (c : α → α → Nat) (e g : Nat) (s : State)
    (p : Col α) (t : List (Col α)) :
    cost c e g s (p::t) + rebate g s (mode p) =
      cost c e g .neutral [p] + cost c e g (mode p) t := by
  cases p <;> cases s <;> simp [cost, fee, mode, rebate, Nat.add_assoc] <;> omega

private theorem cost_snoc (c : α → α → Nat) (e g : Nat) (s : State)
    (t : List (Col α)) (p q : Col α) :
    cost c e g s (t ++ [p,q]) + rebate g (mode p) (mode q) =
      cost c e g s (t ++ [p]) + cost c e g .neutral [q] := by
  induction t generalizing s with
  | nil =>
    have h₁ := cost_head c e g s p [q]
    have h₂ := cost_head c e g s p []
    have h₃ := cost_head c e g (mode p) q []
    simp only [nil_append, cost, Nat.add_zero] at h₁ h₂ h₃ ⊢
    omega
  | cons h t ih =>
    cases h <;> simp only [cons_append,cost] <;>
      first | have := ih .neutral; omega | have := ih .del; omega | have := ih .ins; omega

theorem cost_reverse (c : α → α → Nat) (e g : Nat) (t : List (Col α)) :
    cost c e g .neutral t.reverse = cost c e g .neutral t := by
  induction t with
  | nil => rfl
  | cons p t ih =>
    cases t with
    | nil => rfl
    | cons q r =>
      have hu := cost_head c e g (mode p) q r
      have hv := cost_head c e g .neutral q r
      have hw := cost_head c e g .neutral p (q::r)
      have ht := cost_snoc c e g .neutral r.reverse q p
      rw [rebate_symm g (mode q) (mode p)] at ht
      simp only [reverse_cons, append_assoc, singleton_append, rebate, Nat.add_zero] at *
      omega

private theorem rows_snoc (t : List (Col α)) (p : Col α) :
    top (t ++ [p]) = top t ++ top [p] ∧ bottom (t ++ [p]) = bottom t ++ bottom [p] := by
  induction t with
  | nil => simp [top,bottom]
  | cons q t ih => cases q <;> simp [top,bottom,ih]

private theorem rows_reverse (t : List (Col α)) :
    top t.reverse = (top t).reverse ∧ bottom t.reverse = (bottom t).reverse := by
  induction t with
  | nil => simp [top,bottom]
  | cons p t ih =>
    rw [reverse_cons]
    cases p <;> simp [rows_snoc, ih, top, bottom]

theorem distance_reverse {α : Type} (c : α → α → Nat) (e g : Nat) (x y : List α) :
    distance c e g .neutral x.reverse y.reverse = distance c e g .neutral x y := by
  have forward (u v : List α) :
      distance c e g .neutral u.reverse v.reverse ≤ distance c e g .neutral u v := by
    obtain ⟨t,hx,hy,hc⟩ := distance_attained c e g .neutral u v
    have h := distance_le_cost c e g .neutral t.reverse
    simpa only [rows_reverse, hx, hy, cost_reverse, hc] using h
  exact Nat.le_antisymm (forward x y) (by simpa using forward x.reverse y.reverse)

theorem distance_flanks {α : Type} (c : α → α → Nat) (e g : Nat) (hdiag : ∀ a, c a a = 0)
    (p x y q : List α) :
    distance c e g .neutral (p ++ x ++ q) (p ++ y ++ q) = distance c e g .neutral x y := by
  rw [append_assoc, append_assoc, distance_prefix c e g hdiag, ← distance_reverse,
    reverse_append, reverse_append, distance_prefix c e g hdiag, distance_reverse]

theorem substitution_atom (c : α → α → Nat) (a b : α) (e g : Nat) :
    distance c e g .neutral [a] [b] = min (c a b) (2*(e+g)) := by
  simp [distance, fee]; omega

theorem one_sided_atom (c : α → α → Nat) (a : α) (e g : Nat) :
    distance c e g .neutral [a] [] = e + g ∧ distance c e g .neutral [] [a] = e + g := by
  simp [distance, fee]

/-- The marker alternative bounds any actual alignment with at most L
equal pairs and at least two gap runs on rows of length h+L. -/
theorem marker_bound [DecidableEq α] (c : α → α → Nat) (e g h L : Nat)
    (hdiag : ∀ a, c a a = 0) (hmin : ∀ a b, a ≠ b → 2*e ≤ c a b)
    (t : List (Col α)) (hx : (top t).length = h + L) (hy : (bottom t).length = h + L)
    (hm : exactPairs t ≤ L) (hr : 2 ≤ runs .neutral t) :
    2*h*e + 2*g ≤ cost c e g .neutral t := by
  have hac := accounting c e g hdiag hmin .neutral t
  have he := Nat.mul_le_mul_left (2*e) hm
  have hg := Nat.mul_le_mul_left g hr
  rw [hx, hy] at hac
  simp only [Nat.mul_add, Nat.mul_assoc, Nat.mul_comm h e, Nat.mul_comm g 2] at *
  omega

/-- The smallest switch compares two substitutions against two one-letter gap runs. -/
theorem dinucleotide (m e g : Nat) :
    distance (fun a b : Bool => if a = b then 0 else m) e g .neutral
      [false,true] [true,false] = min (2*m) (2*(e+g)) := by
  simp [distance, fee]; omega

end ParametricAlignment.Affine
