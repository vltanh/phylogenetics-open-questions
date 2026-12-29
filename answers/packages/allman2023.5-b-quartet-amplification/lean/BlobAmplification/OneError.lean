module

public import BlobAmplification.Closure

@[expose] public section

namespace BlobAmplification

variable {α : Type*} [DecidableEq α]

theorem polytomySeeds_comm (L R : Finset α) :
    polytomySeeds L R = polytomySeeds R L := by
  ext q
  simp [polytomySeeds, Finset.union_comm, or_comm]

omit [DecidableEq α] in
theorem disjoint_ne {L R : Finset α} (hd : Disjoint L R)
    {a b : α} (ha : a ∈ L) (hb : b ∈ R) : a ≠ b := by
  intro h
  subst b
  exact Finset.disjoint_left.mp hd ha hb

theorem two_two_valid {L R : Finset α} (hd : Disjoint L R)
    {a b d e : α} (ha : a ∈ L) (hb : b ∈ L)
    (hdR : d ∈ R) (heR : e ∈ R) (hab : a ≠ b) (hde : d ≠ e) :
    ({a, b, d, e} : Finset α) ∈ quartets (L ∪ R) := by
  have hpair : Disjoint ({a, b} : Finset α) {d, e} := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have hxL : x ∈ L := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hxR : x ∈ R := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl <;> assumption
    exact Finset.disjoint_left.mp hd hxL hxR
  have heq : ({a, b, d, e} : Finset α) = {a, b} ∪ {d, e} := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union]
    tauto
  refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> simp [ha, hb, hdR, heR]
  · rw [heq, Finset.card_union_of_disjoint hpair]
    simp [hab, hde]

theorem three_one_seed {L R : Finset α} (hd : Disjoint L R)
    {a b c d : α} (ha : a ∈ L) (hb : b ∈ L) (hc : c ∈ L) (hdR : d ∈ R)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ({a, b, c, d} : Finset α) ∈ polytomySeeds L R := by
  have ht : ({a, b, c} : Finset α).card = 3 :=
    Finset.card_triple_eq_three_iff.mpr ⟨hab, hac, hbc⟩
  have hdN : d ∉ ({a, b, c} : Finset α) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    have hda := (disjoint_ne hd ha hdR).symm
    have hdb := (disjoint_ne hd hb hdR).symm
    have hdc := (disjoint_ne hd hc hdR).symm
    tauto
  have heq : ({a, b, c, d} : Finset α) = insert d {a, b, c} := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  apply Finset.mem_filter.mpr
  constructor
  · apply Finset.mem_powersetCard.mpr
    constructor
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> simp [ha, hb, hc, hdR]
    · simp [heq, hdN, ht]
  · left
    rw [← ht]
    apply Finset.card_le_card
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> simp [ha, hb, hc]

/-- A three-B application replaces one member of a left pair while keeping the
right pair fixed.  No condition on the quartet-resolution table is used. -/
theorem replace_left {L R : Finset α} {T : Table α} {B : Finset (Finset α)}
    (hd : Disjoint L R) (hC : Closed (L ∪ R) T B)
    (hs : polytomySeeds L R ⊆ B)
    {a b c d e : α} (ha : a ∈ L) (hb : b ∈ L) (hc : c ∈ L)
    (hdR : d ∈ R) (heR : e ∈ R)
    (hab : a ≠ b) (hac : a ≠ c) (hde : d ≠ e)
    (hq : ({a, b, d, e} : Finset α) ∈ B) :
    ({a, c, d, e} : Finset α) ∈ B := by
  by_cases hbc : b = c
  · simpa [hbc] using hq
  let S : Finset α := insert e (insert d {a, b, c})
  have ht : ({a, b, c} : Finset α).card = 3 :=
    Finset.card_triple_eq_three_iff.mpr ⟨hab, hac, hbc⟩
  have had := disjoint_ne hd ha hdR
  have hbd := disjoint_ne hd hb hdR
  have hcd := disjoint_ne hd hc hdR
  have hae := disjoint_ne hd ha heR
  have hbe := disjoint_ne hd hb heR
  have hce := disjoint_ne hd hc heR
  have hdN : d ∉ ({a, b, c} : Finset α) := by
    simp [had.symm, hbd.symm, hcd.symm]
  have heN : e ∉ insert d ({a, b, c} : Finset α) := by
    simp [hde.symm, hae.symm, hbe.symm, hce.symm]
  have hS : S.card = 5 := by simp [S, heN, hdN, ht]
  have hSU : S ⊆ L ∪ R := by
    intro x hx
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> simp [ha, hb, hc, hdR, heR]
  have hSd : S.erase d = {a, b, c, e} := by
    ext x
    simp only [S, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    aesop
  have hSe : S.erase e = {a, b, c, d} := by
    ext x
    simp only [S, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    aesop
  have hSc : S.erase c = {a, b, d, e} := by
    ext x
    simp only [S, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    aesop
  apply hC S hSU hS d (by simp [S]) e (by simp [S]) hde
  · rw [hSd]
    exact hs (three_one_seed hd ha hb hc heR hab hac hbc)
  · rw [hSe]
    exact hs (three_one_seed hd ha hb hc hdR hab hac hbc)
  · exact ⟨c, by simp [S], hcd, hce, Or.inl (by simpa [hSc] using hq)⟩
  · apply Finset.mem_powersetCard.mpr
    constructor
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> simp [S]
    · exact (Finset.mem_powersetCard.mp (two_two_valid hd ha hc hdR heR hac hde)).2

theorem all_left_pairs {L R : Finset α} {T : Table α} {B : Finset (Finset α)}
    (hd : Disjoint L R) (hC : Closed (L ∪ R) T B)
    (hs : polytomySeeds L R ⊆ B)
    {a b x y d e : α} (ha : a ∈ L) (hb : b ∈ L)
    (hx : x ∈ L) (hy : y ∈ L) (hdR : d ∈ R) (heR : e ∈ R)
    (hab : a ≠ b) (hxy : x ≠ y) (hde : d ≠ e)
    (hq : ({a, b, d, e} : Finset α) ∈ B) :
    ({x, y, d, e} : Finset α) ∈ B := by
  by_cases hax : a = x
  · subst x
    exact replace_left hd hC hs ha hb hy hdR heR hab hxy hde hq
  · have haxq := replace_left hd hC hs ha hb hx hdR heR hab hax hde hq
    have hxaq : ({x, a, d, e} : Finset α) ∈ B := by
      simpa only [Finset.insert_comm] using haxq
    exact replace_left hd hC hs hx ha hy hdR heR (Ne.symm hax) hxy hde hxaq

/-- Uniform catastrophic example: one false 2+2 B label saturates the exact
B-quartets of a two-polytomy tree, for every resolution table. -/
theorem one_false_seed_saturates {L R : Finset α} (T : Table α)
    (hd : Disjoint L R) {a b d e : α}
    (ha : a ∈ L) (hb : b ∈ L) (hdR : d ∈ R) (heR : e ∈ R)
    (hab : a ≠ b) (hde : d ≠ e) :
    closure (L ∪ R) T (insert {a, b, d, e} (polytomySeeds L R)) =
      quartets (L ∪ R) := by
  let seeds := insert ({a, b, d, e} : Finset α) (polytomySeeds L R)
  let B := closure (L ∪ R) T seeds
  have hvalid : seeds ⊆ quartets (L ∪ R) := by
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact two_two_valid hd ha hb hdR heR hab hde
    · exact (Finset.mem_filter.mp hq).1
  have hseeds : seeds ⊆ B := seeds_subset_closure hvalid
  have hs : polytomySeeds L R ⊆ B := fun q hq => hseeds (Finset.mem_insert_of_mem hq)
  have hq : ({a, b, d, e} : Finset α) ∈ B := hseeds (by simp [seeds])
  have hC : Closed (L ∪ R) T B := closure_closed _ _ _
  have hall : ∀ x ∈ L, ∀ y ∈ L, x ≠ y →
      ∀ u ∈ R, ∀ v ∈ R, u ≠ v → ({x, y, u, v} : Finset α) ∈ B := by
    intro x hx y hy hxy u hu v hv huv
    have hxyq := all_left_pairs hd hC hs ha hb hx hy hdR heR hab hxy hde hq
    have hswap : ({d, e, x, y} : Finset α) ∈ B := by
      convert hxyq using 1
      ext z
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    have hCs : Closed (R ∪ L) T B := by simpa [Finset.union_comm] using hC
    have hss : polytomySeeds R L ⊆ B := by simpa only [polytomySeeds_comm R L] using hs
    have hout := all_left_pairs hd.symm hCs hss hdR heR hu hv hx hy hde huv hxy hswap
    convert hout using 1
    ext z
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  apply Finset.Subset.antisymm
  · exact fun q hq => (mem_closure_iff.mp hq).1
  · intro q hq
    by_cases hp : q ∈ polytomySeeds L R
    · exact hs hp
    · obtain ⟨hqU, hq4⟩ := Finset.mem_powersetCard.mp hq
      have hsmall : (q ∩ L).card < 3 ∧ (q ∩ R).card < 3 := by
        simpa [polytomySeeds, hq] using hp
      have heq : (q ∩ L) ∪ (q ∩ R) = q := by
        ext x
        have hx : x ∈ q → x ∈ L ∪ R := fun h => hqU h
        simp only [Finset.mem_union, Finset.mem_inter] at hx ⊢
        tauto
      have hdi : Disjoint (q ∩ L) (q ∩ R) :=
        hd.mono Finset.inter_subset_right Finset.inter_subset_right
      have hsum : (q ∩ L).card + (q ∩ R).card = 4 := by
        rw [← Finset.card_union_of_disjoint hdi, heq, hq4]
      have hl2 : (q ∩ L).card = 2 := by omega
      have hr2 : (q ∩ R).card = 2 := by omega
      obtain ⟨x, y, hxy, hL⟩ := Finset.card_eq_two.mp hl2
      obtain ⟨u, v, huv, hR⟩ := Finset.card_eq_two.mp hr2
      have hx : x ∈ L := (Finset.mem_inter.mp (show x ∈ q ∩ L by rw [hL]; simp)).2
      have hy : y ∈ L := (Finset.mem_inter.mp (show y ∈ q ∩ L by rw [hL]; simp)).2
      have hu : u ∈ R := (Finset.mem_inter.mp (show u ∈ q ∩ R by rw [hR]; simp)).2
      have hv : v ∈ R := (Finset.mem_inter.mp (show v ∈ q ∩ R by rw [hR]; simp)).2
      have hqq : q = {x, y, u, v} := by
        rw [← heq, hL, hR]
        ext z
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        tauto
      rw [hqq]
      exact hall x hx y hy hxy u hu v hv huv

/-- The inserted quartet really is a false positive relative to the exact
unresolved-quartet set of the two-polytomy tree. -/
theorem two_two_not_seed {L R : Finset α} (hd : Disjoint L R)
    {a b d e : α} (ha : a ∈ L) (hb : b ∈ L)
    (hdR : d ∈ R) (heR : e ∈ R) (hab : a ≠ b) (hde : d ≠ e) :
    ({a, b, d, e} : Finset α) ∉ polytomySeeds L R := by
  have hdL : d ∉ L := fun h => Finset.disjoint_left.mp hd h hdR
  have heL : e ∉ L := fun h => Finset.disjoint_left.mp hd h heR
  have haR : a ∉ R := fun h => Finset.disjoint_left.mp hd ha h
  have hbR : b ∉ R := fun h => Finset.disjoint_left.mp hd hb h
  have hL : ({a, b, d, e} : Finset α) ∩ L = {a, b} := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    aesop
  have hR : ({a, b, d, e} : Finset α) ∩ R = {d, e} := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    aesop
  simp [polytomySeeds, hL, hR, hab, hde]

/-- `thm:one` A single false two-plus-two quartet saturates the table. -/
theorem one_false_seed_collapse {L R : Finset α} (T : Table α)
    (hd : Disjoint L R) {a b d e : α}
    (ha : a ∈ L) (hb : b ∈ L) (hdR : d ∈ R) (heR : e ∈ R)
    (hab : a ≠ b) (hde : d ≠ e) :
    ({a, b, d, e} : Finset α) ∉ polytomySeeds L R ∧
    closure (L ∪ R) T (insert {a, b, d, e} (polytomySeeds L R)) =
      quartets (L ∪ R) := by
  exact ⟨two_two_not_seed hd ha hb hdR heR hab hde,
    one_false_seed_saturates T hd ha hb hdR heR hab hde⟩

end BlobAmplification
