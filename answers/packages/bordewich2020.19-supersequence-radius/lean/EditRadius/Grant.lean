module
public import EditRadius.Reward
@[expose] public noncomputable section
namespace EditRadius
open Finset

variable {l m : ℕ} {V : Finset ℕ} {E : Finset Link} {x : Text} {b n : ℕ}

def paid (l m : ℕ) (x : Text) (i : ℕ) (r : Row) :=
  x i = Sum.inr r ∨
  match r with
  | .inl (v,_) => x i = Sum.inl v ∧ (l ≠ m ∨ i = v.1)
  | .inr (.inl _) => True
  | .inr (.inr _) => False

open Classical in
def coins (l m : ℕ) (x : Text) (i : ℕ) (r : Row) : ℕ := if paid l m x i r then 1 else 0

theorem offsite (r : Row) {p : ℕ × ℕ} (eq : x p.1 = rowText r p.2) (no : ¬ paid l m x p.1 r) :
    l = m ∧ p.1 ≠ p.2 ∧ ∃ v, r = Sum.inl v ∧ p.2 = v.1.1 := by
  rcases r with ⟨v,k⟩|e|i
  · simp [paid] at no
    simp [rowText] at eq
    split at eq <;> grind
  · simp [paid] at no
  simp [rowText] at eq
  simp [paid,eq] at no

theorem paid_bound (l m : ℕ) (x : Text) (r : Row) :
    max l m ≤ edit l m x (rowText r) + ∑ i ∈ range l, coins l m x i r := by
  classical
  obtain ⟨a,h,e⟩ := optimal l m x (rowText r)
  let A := exactPairs x (rowText r) a
  let ok := fun p : ℕ × ℕ => paid l m x p.1 r
  let P := A.filter ok
  let Q := A.filter fun p => ¬ok p
  have step (p) (hp : p ∈ Q) := offsite (l:=l) (m:=m) (x:=x) (p:=p) r
    (mem_filter.mp (mem_filter.mp hp).1).2 (mem_filter.mp hp).2
  have sub : A ⊆ a := filter_subset ..
  have total : edit l m x (rowText r) + a.card + (P.card + Q.card) = l+m := by
    rw [e,show P.card + Q.card = A.card from card_filter_add_card_filter_not ..]
    exact accounting h _ _
  have paidCount : P.card ≤ ∑ i ∈ range l, coins l m x i r := by
    unfold coins
    rw [sum_boole,Nat.cast_id]
    apply card_le_card_of_injOn Prod.fst
    · intro p hp
      exact mem_filter.mpr ⟨mem_range.mpr (h.bounds (sub (mem_filter.mp hp).1)).1,(mem_filter.mp hp).2⟩
    intro p hp q hq
    exact h.left (sub (mem_filter.mp hp).1) (sub (mem_filter.mp hq).1)
  have size := h.size
  by_cases z : Q.card = 0
  · omega
  obtain ⟨p,hp⟩ := card_pos.mp (Nat.pos_of_ne_zero z)
  obtain ⟨eq,ne,v,rfl,ev⟩ := step p hp
  subst l
  have strict : a.card ≠ m := fun c => ne (h.straight c (sub (mem_filter.mp hp).1))
  have one : Q.card ≤ 1 := by
    apply card_le_one.mpr
    intro u hu w hw
    obtain ⟨_,_,i,ei,eu⟩ := step u hu
    obtain ⟨_,_,j,ej,ew⟩ := step w hw
    apply h.right (sub (mem_filter.mp hu).1) (sub (mem_filter.mp hw).1)
    simp only [Sum.inl.injEq] at ei ej
    grind
  omega

def eligible (l m : ℕ) (V : Finset ℕ) (x : Text) (i : ℕ) :=
  ∃ v ∈ range m ×ˢ V, x i = Sum.inl v ∧ (l ≠ m ∨ i = v.1)

open Classical in
def activeSlots (l m : ℕ) (V : Finset ℕ) (x : Text) :=
  (range l).filter (eligible l m V x)

theorem slot_bound (l m) (V : Finset ℕ) (E : Finset Link) (b n) (x : Text) (i : ℕ) (hi : i < l) :
    (∑ r ∈ corpus m V E b n, coins l m x i r) ≤ E.card+1 +
      (if i ∈ activeSlots l m V x then b else 0) := by
  classical
  let S := corpus m V E b n
  let F := S.filter fun r => x i = Sum.inr r
  let D := E.image fun e => (Sum.inr (Sum.inl e) : Row)
  let A := (votes m V b).filter fun v => x i = Sum.inl v.1 ∧ (l ≠ m ∨ i = v.1.1)
  have ff : F.card ≤ 1 := card_le_one.mpr fun _ u _ v =>
    Sum.inr.inj ((mem_filter.mp u).2.symm.trans (mem_filter.mp v).2)
  have dd : D.card ≤ E.card := card_image_le
  have aa : A.card ≤ if i ∈ activeSlots l m V x then b else 0 := by
    split
    · apply count_by Prod.snd
      · exact fun _ h => mem_range.mp (mem_product.mp (mem_filter.mp h).1).2
      intro a ha c hc eq
      exact Prod.ext (Sum.inl.inj ((mem_filter.mp ha).2.1.symm.trans (mem_filter.mp hc).2.1)) eq
    next no =>
      rw [nonpos_iff_eq_zero,card_eq_zero,eq_empty_iff_forall_notMem]
      intro v h
      obtain ⟨memb,q⟩ := mem_filter.mp h
      exact no (mem_filter.mpr ⟨mem_range.mpr hi,_,(mem_product.mp memb).1,q⟩)
  let U := A.image (Sum.inl : Vote → Row)
  have sub : S.filter (paid l m x i) ⊆ D ∪ F ∪ U := by
    intro r hr
    obtain ⟨h,p⟩ := mem_filter.mp hr
    rcases p with yes|p
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨h,yes⟩))
    rcases mem_disjSum.mp h with ⟨a,ha,rfl⟩|⟨t,ht,rfl⟩
    · exact mem_union_right _ (mem_image.mpr ⟨a,mem_filter.mpr ⟨ha,p⟩,rfl⟩)
    rcases mem_disjSum.mp ht with ⟨e,he,rfl⟩|⟨u,_,rfl⟩
    · exact mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨e,he,rfl⟩))
    exact False.elim p
  unfold coins
  rw [sum_boole,Nat.cast_id]
  exact (card_le_card sub).trans ((card_union_le ..).trans
    (Nat.add_le_add ((card_union_le ..).trans (Nat.add_le_add dd ff)) (card_image_le.trans aa)))

/-- **Equation 7** (`eq:credits`). Summed credit inequality for arbitrary texts of arbitrary length. -/
theorem total_budget (l m) (V : Finset ℕ) (E : Finset Link) (b n) (x : Text) :
    (corpus m V E b n).card * max l m ≤
      priced l m x (corpus m V E b n) + (l*(E.card+1) + (activeSlots l m V x).card*b) := by
  classical
  have a := sum_le_sum (s:=corpus m V E b n) fun r _ => paid_bound l m x r
  rw [sum_const,smul_eq_mul,sum_add_distrib,sum_comm (s:=corpus m V E b n) (t:=range l)] at a
  have c := sum_le_sum (s:=range l) fun i hi => slot_bound l m V E b n x i (mem_range.mp hi)
  rw [sum_add_distrib,sum_const,smul_eq_mul,card_range,←sum_filter,sum_const,smul_eq_mul] at c
  have sub : activeSlots l m V x ⊆ range l := filter_subset ..
  have eq : (range l).filter (fun i => i ∈ activeSlots l m V x) = activeSlots l m V x := by
    ext i; simp only [mem_filter]; exact and_iff_right_of_imp fun g => sub g
  rw [eq] at c
  exact a.trans (Nat.add_le_add_left c _)

theorem enough (l m e b N P c : ℕ) (small : c ≤ l) (boost : m*e < b)
    (pad : (m+1)*(b+e) < N)
    (budget : N * max l m ≤ P + (l*e + c*b)) (ok : P + m*b ≤ N*m) :
    l = m ∧ c = m := by
  have len : l ≤ m := by
    by_contra! bad
    rw [max_eq_left bad.le] at budget
    have a := Nat.mul_le_mul_right b small
    have q := Nat.mul_lt_mul_of_pos_left pad (Nat.sub_pos_of_lt bad)
    have d : l ≤ (l-m)*(m+1) := by
      have := Nat.mul_le_mul_right m (show 1 ≤ l-m by omega)
      nlinarith [Nat.sub_add_cancel bad.le]
    have f := Nat.mul_le_mul_right (b+e) d
    have t : (l-m)*N + N*m = N*l := by
      rw [mul_comm _ N,←mul_add,Nat.sub_add_cancel bad.le]
    nlinarith
  rw [max_eq_right len] at budget
  have cl : m ≤ c := by
    by_contra! no
    have := Nat.mul_le_mul_right b no
    have := Nat.mul_le_mul_right e len
    nlinarith
  omega

theorem normalize {l m : ℕ} {b n : ℕ}
    (v : Finset ℕ) (e : Finset Link) (x : Text)
    (boost : m*(e.card+1) < b) (pad : (m+1)*(b+(e.card+1)) < n)
    (ok : priced l m x (corpus m v e b n) + m*b ≤ (corpus m v e b n).card*m) :
    l = m ∧ ∃ f, assignment m v f ∧ ∀ i < m, x i = choiceText f i := by
  classical
  have big : n ≤ (corpus m v e b n).card := by simp [corpus];omega
  have sub : activeSlots l m v x ⊆ range l := filter_subset ..
  have small := card_le_card sub
  rw [card_range] at small
  obtain ⟨rfl,all⟩ := enough _ _ _ _ _ _ _ small boost (pad.trans_le big)
    (total_budget l m v e b n x) ok
  have eq := eq_of_subset_of_card_le sub (by rw [card_range,all])
  have each (i) (hi : i < l) : ∃ w ∈ v, x i = Sum.inl (i,w) := by
    have s : i ∈ activeSlots l l v x := eq.symm ▸ mem_range.mpr hi
    obtain ⟨⟨j,w⟩,p,a,d⟩ := (mem_filter.mp s).2
    have z : i = j := d.resolve_left (not_not.mpr rfl)
    exact ⟨w,(mem_product.mp p).2,by rw [a,z]⟩
  let f := fun i => if h : i < l then (each i h).choose else 0
  refine ⟨rfl,f,fun i hi => ?_,fun i hi => ?_⟩
  · simp only [f,dite_eq_left hi]; exact (each i hi).choose_spec.1
  simp only [choiceText,f,dite_eq_left hi]; exact (each i hi).choose_spec.2

end EditRadius
