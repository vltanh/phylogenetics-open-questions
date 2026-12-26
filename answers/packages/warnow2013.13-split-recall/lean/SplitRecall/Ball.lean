module

public import SplitRecall.Refinements

open scoped Classical

@[expose] public section

namespace SplitRecall.Shape

open Finset



variable {n : ℕ} {a : Fin n} {S T : Clades (Fin n)}

def ground (a : Fin n) := univ.erase a

def close (a : Fin n) (S : Clades (Fin n)) : Clades (Fin n) :=
  insert (ground a) (((ground a).image fun x => {x}) ∪ S.image compl)

def Admiss (a : Fin n) (S : Clades (Fin n)) :=
  (∀ A ∈ S, a ∈ A ∧ 2 ≤ A.card ∧ A.card + 2 ≤ n) ∧
    (∀ A ∈ S, ∀ B ∈ S, A ⊆ B ∨ B ⊆ A ∨ A ∪ B = Finset.univ)

theorem Admiss.mono (h : Admiss a S) (s : T ⊆ S) : Admiss a T :=
  ⟨fun _ ha => h.1 _ (s ha),fun _ ha _ hb => h.2 _ (s ha) _ (s hb)⟩

theorem closed_mem {A : Finset (Fin n)} : A ∈ close a S ↔
    A = ground a ∨ (∃ x ∈ ground a, {x} = A) ∨ ∃ B ∈ S, Bᶜ = A := by
  simp only [close,mem_insert,mem_union,mem_image]

@[simp] theorem ground_size (a : Fin n) : (ground a).card = n-1 := by
  simp [ground]

theorem Admiss.size (h : Admiss a S) {A} (ha : A ∈ S) :
    2 ≤ Aᶜ.card ∧ Aᶜ.card < (ground a).card := by
  obtain ⟨_,i,j⟩ := h.1 A ha
  simp only [card_compl,Fintype.card_fin,ground_size]
  omega

theorem Admiss.sub (h : Admiss a S) {A} (ha : A ∈ close a S) :
    A ⊆ ground a := by
  rcases closed_mem.mp ha with rfl|⟨x,hx,rfl⟩|⟨B,b,rfl⟩
  · exact Subset.rfl
  · exact singleton_subset_iff.mpr hx
  intro x hx
  exact mem_erase.mpr ⟨fun e => mem_compl.mp hx (e.symm ▸ (h.1 _ b).1),mem_univ _⟩

private theorem single {x : Fin n} {A : Finset (Fin n)} : {x} ⊆ A ∨ Disjoint {x} A := by
  by_cases g : x ∈ A
  · exact .inl (singleton_subset_iff.mpr g)
  exact .inr (disjoint_singleton_left.mpr g)

theorem Admiss.tree (h : Admiss a S) (hn : 4 ≤ n) : Tree (ground a) (close a S) := by
  constructor
  · exact mem_insert_self _ _
  · exact fun x hx => closed_mem.mpr (.inr (.inl ⟨x,hx,rfl⟩))
  · exact fun _ => h.sub
  · intro A ha
    rcases closed_mem.mp ha with rfl|⟨x,hx,rfl⟩|⟨B,b,rfl⟩
    · exact card_pos.mp (by rw [ground_size]; omega)
    · exact singleton_nonempty _
    exact card_pos.mp (lt_of_lt_of_le (by decide) (h.size b).1)
  intro A ha B hb
  rcases closed_mem.mp ha with rfl|⟨x,hx,rfl⟩|⟨C,c,rfl⟩
  · exact .inr (.inl (h.sub hb))
  · exact single.imp_right Or.inr
  rcases closed_mem.mp hb with rfl|⟨x,hx,rfl⟩|⟨D,d,rfl⟩
  · exact .inl (h.sub ha)
  · exact .inr (single.imp_right (fun d => d.symm))
  rcases h.2 _ c _ d with cd|dc|u
  · exact .inr (.inl (compl_subset_compl.mpr cd))
  · exact .inl (compl_subset_compl.mpr dc)
  refine .inr (.inr (disjoint_left.mpr ?_))
  intro x hx hy
  have l : x ∈ C ∪ D := by rw [u]; exact mem_univ _
  exact (mem_union.mp l).elim (mem_compl.mp hx) (mem_compl.mp hy)

theorem Admiss.count (h : Admiss a S) (hn : 4 ≤ n) : (close a S).card = n + S.card := by
  have g : ground a ∉ ((ground a).image fun x => {x}) ∪ S.image compl := by
    intro hi
    rcases mem_union.mp hi with s|s
    · obtain ⟨x,hx,e⟩ := mem_image.mp s
      have g := ground_size a
      rw [← e,card_singleton] at g
      omega
    obtain ⟨B,b,e⟩ := mem_image.mp s
    exact (h.size b).2.ne (congrArg card e)
  have d : Disjoint ((ground a).image (fun x => ({x} : Finset (Fin n)))) (S.image compl) := by
    apply disjoint_left.mpr
    intro A x y
    obtain ⟨x,hx,rfl⟩ := mem_image.mp x
    obtain ⟨B,b,e⟩ := mem_image.mp y
    have k := (h.size b).1
    rw [e,card_singleton] at k
    omega
  have f : Function.Injective (fun x : Fin n => ({x} : Finset (Fin n))) := by
    intro x y; simp
  rw [close,card_insert_of_notMem g,card_union_of_disjoint d,card_image_of_injective _ f,
    card_image_of_injective _ compl_injective,ground_size]
  omega

theorem Admiss.reflect (h : Admiss a S) (k : close a S ⊆ close a T) : S ⊆ T := by
  intro A ha
  have g := k (closed_mem.mpr (.inr (.inr ⟨_,ha,rfl⟩)))
  obtain ⟨i,j⟩ := h.size ha
  rcases closed_mem.mp g with e|⟨x,hx,e⟩|⟨B,b,e⟩
  · exact False.elim (j.ne (congrArg card e))
  · rw [← e,card_singleton] at i; omega
  exact compl_injective e ▸ b

noncomputable def extending (a : Fin n) (B : Clades (Fin n)) :=
  univ.filter fun S => binarySplitEncoding n a S ∧ B ⊆ S

theorem extend_bound (hn : 4 ≤ n) (a : Fin n) (B : Clades (Fin n)) :
    (extending a B).card ≤ oddProduct (n-3-B.card) := by
  by_cases k : (extending a B).Nonempty
  · obtain ⟨U,hU⟩ := k
    obtain ⟨⟨_,u⟩,b⟩ := (mem_filter.mp hU).2
    have t := Admiss.mono (a := a) u b
    have c := refinements_bound (t.tree hn)
    rw [t.count hn,ground_size,show 2*(n-1)-1-(n+B.card)=n-3-B.card by omega] at c
    refine le_trans (card_le_card_of_injOn (close a) ?_ ?_) c
    · intro S hs
      obtain ⟨⟨e,g⟩,s⟩ := (mem_filter.mp hs).2
      have h : Admiss a S := g
      refine refined.mpr ⟨⟨h.tree hn,?_⟩,?_⟩
      · rw [h.count hn,ground_size,e]; omega
      intro A ha
      rcases closed_mem.mp ha with k|k|⟨C,c,rfl⟩
      · exact closed_mem.mpr (.inl k)
      · exact closed_mem.mpr (.inr (.inl k))
      exact closed_mem.mpr (.inr (.inr ⟨_,s c,rfl⟩))
    intro S hs T ht e
    exact Subset.antisymm (Admiss.reflect (a := a) (mem_filter.mp hs).2.1.2 e.subset)
      (Admiss.reflect (a := a) (mem_filter.mp ht).2.1.2 e.symm.subset)
  simp [not_nonempty_iff_eq_empty.mp k]

end SplitRecall.Shape

namespace SplitRecallResult

open SplitRecall SplitRecall.Shape Finset

theorem split_ball_choose (n b : ℕ) (hn : 4 ≤ n) (_hb : b ≤ n - 3)
    (anchor : Fin n) (report : Finset (Finset (Fin n))) (hreport : report.card ≤ n - 3) :
    (Finset.univ.filter fun splits : Finset (Finset (Fin n)) =>
      binarySplitEncoding n anchor splits ∧ b ≤ (splits ∩ report).card).card ≤
        (n - 3).choose b * oddProduct (n - 3 - b) := by
  let good := univ.filter fun S => binarySplitEncoding n anchor S ∧ b ≤ (S ∩ report).card
  have cover : good ⊆ (report.powersetCard b).biUnion (extending anchor) := by
    intro S hs
    obtain ⟨e,s⟩ := (mem_filter.mp hs).2
    obtain ⟨B,hB,hc⟩ := exists_subset_card_eq s
    exact mem_biUnion.mpr ⟨B,mem_powersetCard.mpr ⟨hB.trans inter_subset_right,hc⟩,
      mem_filter.mpr ⟨mem_univ _,e,hB.trans inter_subset_left⟩⟩
  have p (B) (h : B ∈ report.powersetCard b) :
      (extending anchor B).card ≤ oddProduct (n-3-b) := by
    rw [← (mem_powersetCard.mp h).2]
    exact extend_bound hn _ _
  have x := sum_le_sum p
  simp only [sum_const,smul_eq_mul,card_powersetCard] at x
  exact ((card_le_card cover).trans card_biUnion_le).trans
    (x.trans (Nat.mul_le_mul_right _ (Nat.choose_le_choose _ hreport)))

theorem split_ball_count (n b : ℕ) (hn : 4 ≤ n) (hb : b ≤ n - 3)
    (anchor : Fin n) (report : Finset (Finset (Fin n))) (hreport : report.card ≤ n - 3) :
    (Finset.univ.filter fun splits : Finset (Finset (Fin n)) =>
      binarySplitEncoding n anchor splits ∧ b ≤ (splits ∩ report).card).card ≤
        2 ^ (n - 3) * oddProduct (n - 3 - b) := by
  exact (split_ball_choose n b hn hb anchor report hreport).trans
    (Nat.mul_le_mul_right _ (Nat.choose_le_two_pow _ _))

end SplitRecallResult
