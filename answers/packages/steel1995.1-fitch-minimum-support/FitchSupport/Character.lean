import FitchSupport.Recurrence

namespace FitchSupport
variable {α : Type} [DecidableEq α]

/-- A leaf coloring of the complete binary tree, indexed by its height. -/
inductive Coloring (α : Type) : ℕ → Type where
  | leaf : α → Coloring α 0
  | fork {h} : Coloring α h → Coloring α h → Coloring α (h+1)

def call {h} : Coloring α h → Finset α
  | .leaf a => {a}
  | .fork l r => if (call l ∩ call r).Nonempty then call l ∩ call r else call l ∪ call r

def count (a : α) {h} : Coloring α h → ℕ
  | .leaf b => if a=b then 1 else 0
  | .fork l r => count a l + count a r

theorem call_nonempty {h} (t : Coloring α h) : (call t).Nonempty := by
  induction t with
  | leaf => simp [call]
  | fork l r hl hr =>
    simp only [call]; split <;> rename_i h
    · exact h
    · exact hl.mono Finset.subset_union_left

def constant (b : α) : (h : ℕ) → Coloring α h
  | 0 => .leaf b
  | h+1 => .fork (constant b h) (constant b h)

@[simp] theorem call_const (b : α) (h : ℕ) : call (constant b h) = {b} := by
  induction h with | zero => rfl | succ h ih => simp [constant, call, ih]

theorem count_const {a b : α} (ne : a ≠ b) (h : ℕ) : count a (constant b h) = 0 := by
  induction h with | zero => simp [constant,count,ne] | succ h ih => simp [constant,count,ih]

private theorem positive_count {h a} (t : Coloring α h) (ha : a ∈ call t) : 0 < count a t := by
  induction t with
  | leaf b => simp [count, Finset.mem_singleton.mp ha]
  | fork l r il ir =>
    simp only [call] at ha
    simp only [count]
    split at ha
    · have := il (Finset.mem_inter.mp ha).1; omega
    · rcases Finset.mem_union.mp ha with h | h
      · have := il h; omega
      · have := ir h; omega

variable [Fintype α]

/-- An actual Fitch message of cardinality c containing a needs f((h+1-c)₊) copies. -/
theorem support_lower {f} (L : Law (Fintype.card α) f) {h a} (t : Coloring α h)
    (ha : a ∈ call t) : f (h+1-(call t).card) ≤ count a t := by
  induction t with
  | leaf b =>
    have := Finset.mem_singleton.mp ha
    simp [count,call,this,L.initial]
  | @fork h l r il ir =>
    simp only [call] at ha ⊢
    simp only [count]
    by_cases nonempty : (call l ∩ call r).Nonempty
    · rw [if_pos nonempty] at ha ⊢
      let c := (call l ∩ call r).card
      let i := (call l).card
      let j := (call r).card
      have hci : c ≤ i := Finset.card_le_card Finset.inter_subset_left
      have hcj : c ≤ j := Finset.card_le_card Finset.inter_subset_right
      have hc : 0 < c := Finset.card_pos.mpr nonempty
      have capacity : i+j ≤ Fintype.card α + c := by
        have := Finset.card_union_add_card_inter (call l) (call r)
        have := Finset.card_le_univ (call l ∪ call r)
        dsimp [i,j,c]; omega
      let d : Split (Fintype.card α) := ⟨i+1-c,j+1-c,by omega,by omega,by omega⟩
      have xl := il (Finset.mem_inter.mp ha).1
      have xr := ir (Finset.mem_inter.mp ha).2
      change f (h+1+1-c) ≤ _
      by_cases small : h+1+1-c=0
      · rw [small,L.initial]
        have := positive_count l (Finset.mem_inter.mp ha).1; omega
      have hu := L.upper (h+1+1-c) (by omega) d
      have e₁ : h+1+1-c-d.left = h+1-i := by dsimp [d]; omega
      have e₂ : h+1+1-c-d.right = h+1-j := by dsimp [d]; omega
      rw [e₁,e₂] at hu
      exact hu.trans (Nat.add_le_add xl xr)
    · rw [if_neg nonempty] at ha ⊢
      have dis : Disjoint (call l) (call r) := Finset.disjoint_iff_inter_eq_empty.mpr
        (Finset.not_nonempty_iff_eq_empty.mp nonempty)
      rw [Finset.card_union_of_disjoint dis]
      have lc := Finset.card_pos.mpr (call_nonempty l)
      have rc := Finset.card_pos.mpr (call_nonempty r)
      rcases Finset.mem_union.mp ha with hl | hr
      · exact (L.mono (show h+1+1-((call l).card+(call r).card) ≤ h+1-(call l).card by omega)).trans
          ((il hl).trans (by omega))
      · exact (L.mono (show h+1+1-((call l).card+(call r).card) ≤ h+1-(call r).card by omega)).trans
          ((ir hr).trans (by omega))

private theorem choose_sides (a : α) {i j : ℕ} (hi : 0 < i) (hj : 0 < j)
    (budget : i+j ≤ Fintype.card α + 1) :
    ∃ B C : Finset α, a ∈ B ∧ a ∈ C ∧ B.card=i ∧ C.card=j ∧ B ∩ C={a} := by
  let pool := ({a} : Finset α)ᶜ
  have size : pool.card = Fintype.card α - 1 := by simp [pool,Finset.card_compl]
  obtain ⟨X,hX,cX⟩ := Finset.exists_subset_card_eq
    (show i-1 ≤ pool.card by omega)
  obtain ⟨Y,hY,cY⟩ := Finset.exists_subset_card_eq
    (show j-1 ≤ (pool \ X).card by rw [Finset.card_sdiff hX]; omega)
  have ax : a ∉ X := fun h => by simpa [pool] using hX h
  have ay : a ∉ Y := fun h => by simpa [pool] using (Finset.mem_sdiff.mp (hY h)).1
  refine ⟨insert a X, insert a Y, by simp, by simp, ?_, ?_, ?_⟩
  · rw [Finset.card_insert_of_not_mem ax,cX]; omega
  · rw [Finset.card_insert_of_not_mem ay,cY]; omega
  · ext x
    simp only [Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ⟨h,k⟩
      rcases h with h|h
      · exact h
      rcases k with k|k
      · exact k
      exact ((Finset.mem_sdiff.mp (hY k)).2 h).elim
    · intro e; exact ⟨Or.inl e,Or.inl e⟩

/-- Literal labeled witnesses for all prescribed sets up to the spine length. -/
theorem support_attained {f} (L : Law (Fintype.card α) f) (a : α) (h : ℕ)
    (S : Finset α) (ha : a ∈ S) (hs : S.card ≤ h+1) :
    ∃ t : Coloring α h, call t = S ∧ count a t = f (h+1-S.card) := by
  induction h generalizing S with
  | zero =>
    have pos := Finset.card_pos.mpr ⟨a,ha⟩
    obtain ⟨b,rfl⟩ := Finset.card_eq_one.mp (by omega : S.card=1)
    have eq := Finset.mem_singleton.mp ha
    subst b
    exact ⟨.leaf a,rfl,by simp [count,L.initial]⟩
  | succ h ih =>
    by_cases one : S.card=1
    · obtain ⟨b,rfl⟩ := Finset.card_eq_one.mp one
      have eq := Finset.mem_singleton.mp ha
      subst b
      obtain ⟨d,hd⟩ := L.attain (h+1) (by omega)
      let i := min d.left (h+1)
      let j := min d.right (h+1)
      have lp := d.left_pos
      have rp := d.right_pos
      have bd := d.budget
      obtain ⟨B,C,ab,ac,bc,cc,inter⟩ := choose_sides a
        (i:=i) (j:=j) (by dsimp [i]; omega) (by dsimp [j]; omega)
        (by dsimp [i,j]; omega)
      obtain ⟨l,cl,nl⟩ := ih B ab (by rw [bc]; exact min_le_right _ _)
      obtain ⟨r,cr,nr⟩ := ih C ac (by rw [cc]; exact min_le_right _ _)
      refine ⟨.fork l r,by simp [call,cl,cr,inter],?_⟩
      simp only [count,nl,nr,bc,cc,Finset.card_singleton,Nat.add_sub_cancel]
      dsimp [i,j]
      rw [show h+1-min d.left (h+1)=h+1-d.left by omega,
          show h+1-min d.right (h+1)=h+1-d.right by omega]
      exact hd.symm
    · have pos := Finset.card_pos.mpr ⟨a,ha⟩
      obtain ⟨b,hb,ne⟩ := Finset.exists_ne_of_one_lt_card (by omega : 1 < S.card) a
      have ce := Finset.card_erase_of_mem hb
      obtain ⟨l,cl,nl⟩ := ih (S.erase b) (Finset.mem_erase.mpr ⟨ne.symm,ha⟩) (by omega)
      refine ⟨.fork l (constant b h),?_,?_⟩
      · simpa [call,cl,Finset.insert_eq,Finset.union_comm] using Finset.insert_erase hb
      · rw [count,nl,count_const ne.symm,Nat.add_zero]
        congr 1; omega

theorem exact_singleton (a : α) (h : ℕ) :
    let f := value (Fintype.card α) (Fintype.card_pos_iff.mpr ⟨a⟩)
    (∀ t : Coloring α h, call t = {a} → f h ≤ count a t) ∧
    (∃ t : Coloring α h, call t = {a} ∧ count a t = f h) := by
  let L := value_law (Fintype.card_pos_iff.mpr ⟨a⟩)
  constructor
  · intro t ht
    simpa [ht] using support_lower L t (a:=a) (by simp [ht])
  · simpa using support_attained L a h {a} (by simp) (by simp)

end FitchSupport
