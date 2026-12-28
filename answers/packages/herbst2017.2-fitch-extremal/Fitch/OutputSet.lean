import Fitch.Construction

namespace Fitch
variable {α : Type*} [DecidableEq α]

private theorem zero_copies {S : Finset α} {a : α} {h : Nat} (t : Character α h)
    (v : valid S t) (am : a ∉ S) : copies a t = 0 := by
  induction t with
  | leaf b =>
    have ne : a ≠ b := fun eq => am (eq ▸ v)
    simp [copies, ne]
  | fork l r hl hr => simp [copies, hl v.1, hr v.2]

omit [DecidableEq α] in
private theorem expand_valid {S U : Finset α} (su : S ⊆ U) {h : Nat} (t : Character α h)
    (v : valid S t) : valid U t := by
  induction t with
  | leaf => exact su v
  | fork _ _ hl hr => exact ⟨hl v.1,hr v.2⟩

/-- Partition a prescribed set, specifying the size and one contained letter
of the first piece. -/
private theorem partition_size {S : Finset α} {a : α} (ha : a ∈ S) {i : Nat}
    (hi : 0 < i) (hc : i < S.card) :
    ∃ B C : Finset α, a ∈ B ∧ a ∉ C ∧ B.card = i ∧ C.card = S.card-i ∧
      B ∩ C = ∅ ∧ B ∪ C = S := by
  obtain ⟨D,ds,dc⟩ := Finset.exists_subset_card_eq (s := S.erase a) (n:=i-1)
    (by rw [Finset.card_erase_of_mem ha]; omega)
  let B := insert a D
  have ad : a ∉ D := fun m => (Finset.mem_erase.mp (ds m)).1 rfl
  have bs : B ⊆ S := Finset.insert_subset_iff.mpr ⟨ha,ds.trans (Finset.erase_subset _ _)⟩
  have bc : B.card = i := by simp [B,ad,dc]; omega
  refine ⟨B,S \ B, Finset.mem_insert_self _ _, ?_,bc, by rw [Finset.card_sdiff bs,bc], ?_, ?_⟩
  · simp [B]
  · ext z; simp
  · ext z
    simp only [Finset.mem_union, Finset.mem_sdiff]
    by_cases mem : z ∈ B
    · simp [mem, bs mem]
    · simp [mem]

private theorem monochrome_valid {S : Finset α} {a : α} (ha : a ∈ S) (h : Nat) :
    valid S (constant a h) ∧ states (constant a h) = {a} := by
  induction h with
  | zero => exact ⟨ha,rfl⟩
  | succ h ih => simp [constant, valid, states, merge, ih.1, ih.2]

/-- Any feasible nonempty prescribed set can be produced using only its letters. -/
theorem realize (h : Nat) (S : Finset α) (hs : S.Nonempty) (cap : S.card ≤ 2^h) :
    ∃ t : Character α h, valid S t ∧ states t = S := by
  induction h generalizing S with
  | zero =>
    have card1 : S.card = 1 := by have := hs.card_pos; simp only [Nat.pow_zero] at cap; omega
    obtain ⟨a,e⟩ := Finset.card_eq_one.mp card1
    subst S; exact ⟨.leaf a, by simp [valid], rfl⟩
  | succ h ih =>
    by_cases small : S.card = 1
    · obtain ⟨a,rfl⟩ := Finset.card_eq_one.mp small
      exact ⟨constant a (h+1), monochrome_valid (by simp) _⟩
    obtain ⟨a,ha⟩ := hs
    let i := min (2^h) (S.card-1)
    have powpos : 0 < 2^h := Nat.two_pow_pos _
    have hc := Finset.card_pos.mpr (show S.Nonempty from ⟨a,ha⟩)
    simp only [Nat.pow_succ] at cap
    obtain ⟨B,C,ab,_,bc,cc,dis,un⟩ := partition_size ha (i:=i)
      (by dsimp [i]; omega) (by dsimp [i]; omega)
    obtain ⟨l,vl,sl⟩ := ih B ⟨a,ab⟩ (by dsimp [i] at bc; omega)
    obtain ⟨r,vr,sr⟩ := ih C (Finset.card_pos.mp (by dsimp [i] at cc; omega))
      (by dsimp [i] at cc; omega)
    refine ⟨.fork l r, ⟨expand_valid (un ▸ Finset.subset_union_left) l vl,
      expand_valid (un ▸ Finset.subset_union_right) r vr⟩, ?_⟩
    simp [states, merge, sl,sr,dis,un]

private theorem tall_set (h : Nat) {S : Finset α} {a : α} (ha : a ∈ S)
    (large : h+1 ≤ S.card) (cap : S.card ≤ 2^h) :
    ∃ t : Character α h, valid S t ∧ states t = S ∧ copies a t = 1 := by
  induction h generalizing S with
  | zero =>
    have card1 : S.card = 1 := by simp only [Nat.pow_zero] at cap; omega
    obtain ⟨b,e⟩ := Finset.card_eq_one.mp card1
    subst S
    have eq : a = b := by simpa using ha
    exact ⟨.leaf b,by simp [valid],rfl,by simp [copies,eq]⟩
  | succ h ih =>
    let i := min (2^h) (S.card-1)
    have powbound : h+1 ≤ 2^h := Nat.lt_two_pow_self
    simp only [Nat.pow_succ] at cap
    obtain ⟨B,C,ab,ac,bc,cc,dis,un⟩ := partition_size ha (i:=i)
      (by dsimp [i]; omega) (by dsimp [i]; omega)
    obtain ⟨l,vl,sl,cl⟩ := ih ab (by dsimp [i] at bc; omega) (by dsimp [i] at bc; omega)
    obtain ⟨r,vr,sr⟩ := realize h C (Finset.card_pos.mp (by dsimp [i] at cc; omega))
      (by dsimp [i] at cc; omega)
    refine ⟨.fork l r, ⟨expand_valid (un ▸ Finset.subset_union_left) l vl,
      expand_valid (un ▸ Finset.subset_union_right) r vr⟩, ?_, ?_⟩
    · simp [states, merge, sl,sr,dis,un]
    · simp [copies,cl,zero_copies r vr ac]

/-- The full inverse support theorem, including ambiguity at the root and the
boundary where the target set is larger than the tree height plus one. -/
theorem odd_exact_set {p h : Nat} (hp : 2 ≤ p) {u S : Finset α} (hu : u.card = 2*p-1)
    (su : S ⊆ u) {a : α} (ha : a ∈ S) (cap : S.card ≤ 2^h) (n : Nat) :
    (∃ t : Character α h, valid u t ∧ states t = S ∧ copies a t ≤ n) ↔
      profile p (h+1-S.card) ≤ p*n := by
  constructor
  · rintro ⟨t,v,s,c⟩
    have lo := profile_lower hp hu t v (s ▸ ha)
    rw [s] at lo
    exact lo.trans (Nat.mul_le_mul_left p c)
  · intro budget
    by_cases large : h+1 ≤ S.card
    · obtain ⟨t,v,e,c⟩ := tall_set h ha large cap
      rw [Nat.sub_eq_zero_of_le large, profile_zero] at budget
      have pos : 1 ≤ n := by cases n <;> simp_all
      exact ⟨t,expand_valid su t v,e, by omega⟩
    · let x := h+1-S.card
      obtain ⟨l,v,s,c⟩ := attainable hp hu (su ha) x n budget
      have P := pad l v s (S.erase a) ((Finset.erase_subset _ _).trans su) (by simp)
      have C := Finset.card_erase_of_mem ha
      have pos := Finset.card_pos.mpr (show S.Nonempty from ⟨a,ha⟩)
      have e : x+(S.erase a).card = h := by dsimp [x]; omega
      rw [e, Finset.insert_erase ha] at P
      obtain ⟨t,v',s',c'⟩ := P
      exact ⟨t,v',s',by omega⟩

end Fitch
