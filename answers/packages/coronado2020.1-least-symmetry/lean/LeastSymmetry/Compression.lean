import LeastSymmetry.Pairing

namespace LeastSymmetry
open Finset

variable {α : Type*} [DecidableEq α]

/-- The witness form of preserving the first three scores, with multiplicity
of distinct unordered shapes. No assumption says the desired optimum already
lies in the retained family. -/
def ThreeBelow (f : α → ℕ) (A : Finset α) (x : α) : Prop :=
  ∃ a b c, a∈A ∧ b∈A ∧ c∈A ∧ a≠b ∧ a≠c ∧ b≠c ∧
    f a≤f x ∧ f b≤f x ∧ f c≤f x

def Covers (f : α → ℕ) (S A : Finset α) : Prop :=
  A⊆S ∧ ∀ x∈S, x∉A → ThreeBelow f A x

/-- Coverage preserves the optimum, since every omitted shape has an
actually retained shape with no greater symmetry score. -/
theorem covers_minimum (f : α → ℕ) (S A : Finset α) (h : Covers f S A)
    (m : ℕ) :
    (∀ x∈S, m≤f x) ↔ ∀ x∈A, m≤f x := by
  constructor
  · exact fun hs x hx => hs x (h.1 hx)
  · intro ha x hx
    by_cases hxa : x∈A
    · exact ha x hxa
    · obtain ⟨a,b,c,ham,hbm,hcm,hab,hac,hbc,hax,hbx,hcx⟩ := h.2 x hx hxa
      exact (ha a ham).trans hax

theorem covers_attainment (f : α → ℕ) (S A : Finset α) (h : Covers f S A)
    (m : ℕ) (hlo : ∀ x∈S, m≤f x) :
    (∃ x∈S, f x=m) ↔ ∃ x∈A, f x=m := by
  constructor
  · rintro ⟨x,hx,he⟩
    by_cases hxa : x∈A
    · exact ⟨x,hxa,he⟩
    · obtain ⟨a,b,c,ham,hbm,hcm,hab,hac,hbc,hax,hbx,hcx⟩ := h.2 x hx hxa
      exact ⟨a,ham,le_antisymm (he ▸ hax) (hlo a (h.1 ham))⟩
  · rintro ⟨x,hx,he⟩
    exact ⟨x,h.1 hx,he⟩

private theorem anchored_three (f : α → ℕ) (A : Finset α)
    (a b c x : α) (ha : a∈A) (hb : b∈A) (hc : c∈A)
    (hab : a≠b) (hac : a≠c) (hbc : b≠c)
    (hax : f a≤f x) (hbx : f b≤f x) (hcx : f c≤f x) :
    ThreeBelow (pairScore f) A.sym2 s(x,a) := by
  by_cases hlt : f a<f x
  · refine ⟨s(a,a),s(a,b),s(a,c), ?_,?_,?_, ?_,?_,?_, ?_,?_,?_⟩
    · simp [ha]
    · simp [ha,hb]
    · simp [ha,hc]
    · simp only [ne_eq,Sym2.eq_iff]; aesop
    · simp only [ne_eq,Sym2.eq_iff]; aesop
    · simp only [ne_eq,Sym2.eq_iff]; aesop
    · simp only [pairScore_mk,if_pos rfl]; split_ifs <;> omega
    · simp only [pairScore_mk,if_neg hab,add_zero]; split_ifs <;> omega
    · simp only [pairScore_mk,if_neg hac,add_zero]; split_ifs <;> omega
  · have he : f a=f x := by omega
    have hd := three_pairs_distinct a b c hab hac hbc
    refine ⟨s(a,b),s(a,c),s(b,c), ?_,?_,?_,hd.1,hd.2.1,hd.2.2,?_,?_,?_⟩
    · simp [ha,hb]
    · simp [ha,hc]
    · simp [hb,hc]
    · simp only [pairScore_mk,if_neg hab,add_zero]; split_ifs <;> omega
    · simp only [pairScore_mk,if_neg hac,add_zero]; split_ifs <;> omega
    · simp only [pairScore_mk,if_neg hbc,add_zero]; split_ifs <;> omega

/-- The key collision case. Three alternatives suffice even if one retained
child is identical to the other child of the old root. -/
theorem one_child_exchange (f : α → ℕ) (A : Finset α) (x y : α)
    (hx : ThreeBelow f A x) (hy : y∈A) :
    ThreeBelow (pairScore f) A.sym2 s(x,y) := by
  obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc,hax,hbx,hcx⟩ := hx
  by_cases hya : y=a
  · subst y
    exact anchored_three f A a b c x ha hb hc hab hac hbc hax hbx hcx
  by_cases hyb : y=b
  · subst y
    exact anchored_three f A b a c x hb ha hc hab.symm hbc hac hbx hax hcx
  by_cases hyc : y=c
  · subst y
    exact anchored_three f A c a b x hc ha hb hac.symm hbc.symm hab hcx hax hbx
  refine ⟨s(a,y),s(b,y),s(c,y), ?_,?_,?_, ?_,?_,?_, ?_,?_,?_⟩
  · simp [ha,hy]
  · simp [hb,hy]
  · simp [hc,hy]
  · simp only [ne_eq,Sym2.eq_iff]; aesop
  · simp only [ne_eq,Sym2.eq_iff]; aesop
  · simp only [ne_eq,Sym2.eq_iff]; aesop
  · simp only [pairScore_mk, ite_eq_right (Ne.symm hya), add_zero]; split_ifs <;> omega
  · simp only [pairScore_mk, ite_eq_right (Ne.symm hyb), add_zero]; split_ifs <;> omega
  · simp only [pairScore_mk, ite_eq_right (Ne.symm hyc), add_zero]; split_ifs <;> omega

/-- A square of retained families preserves the first three symmetry scores.
In particular, no collision or accidental child ordering is ignored. -/
theorem covers_square (f : α → ℕ) (S A : Finset α) (h : Covers f S A) :
    Covers (pairScore f) S.sym2 A.sym2 := by
  refine ⟨Finset.sym2_mono h.1, ?_⟩
  intro q hq hn
  induction q using Sym2.ind with | _ x y =>
    have hxy := Finset.mk_mem_sym2_iff.mp hq
    by_cases hx : x∈A
    · have hy : y∉A := by intro hy; exact hn (by simp [hx,hy])
      have hh := one_child_exchange f A y x (h.2 y hxy.2 hy) hx
      simpa only [Sym2.eq_swap] using hh
    by_cases hy : y∈A
    · exact one_child_exchange f A x y (h.2 x hxy.1 hx) hy
    rcases le_total (f x) (f y) with hle | hle
    · obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc,hax,hbx,hcx⟩ := h.2 x hxy.1 hx
      have hd := three_pairs_distinct a b c hab hac hbc
      have hbnd := three_pairs_below f a b c x y hab hac hbc hax hbx hcx hle
      exact ⟨s(a,b),s(a,c),s(b,c),by simp [ha,hb],by simp [ha,hc],
        by simp [hb,hc],hd.1,hd.2.1,hd.2.2,hbnd.1,hbnd.2.1,hbnd.2.2⟩
    · obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc,hay,hby,hcy⟩ := h.2 y hxy.2 hy
      have hd := three_pairs_distinct a b c hab hac hbc
      have hbnd := three_pairs_below f a b c y x hab hac hbc hay hby hcy hle
      have hh : ThreeBelow (pairScore f) A.sym2 s(y,x) :=
        ⟨s(a,b),s(a,c),s(b,c),by simp [ha,hb],by simp [ha,hc],
        by simp [hb,hc],hd.1,hd.2.1,hd.2.2,hbnd.1,hbnd.2.1,hbnd.2.2⟩
      simpa only [Sym2.eq_swap] using hh

/-- Contributions from different admissible root splits can be combined. -/
theorem covers_union (f : α → ℕ) (S T A B : Finset α)
    (ha : Covers f S A) (hb : Covers f T B) : Covers f (S∪T) (A∪B) := by
  refine ⟨Finset.union_subset_union ha.1 hb.1, ?_⟩
  intro x hx hn
  have hna : x∉A := fun hm => hn (Finset.mem_union_left B hm)
  have hnb : x∉B := fun hm => hn (Finset.mem_union_right A hm)
  rcases Finset.mem_union.mp hx with hs | ht
  · obtain ⟨a,b,c,ham,hbm,hcm,hab,hac,hbc,hax,hbx,hcx⟩ := ha.2 x hs hna
    exact ⟨a,b,c,by simp [ham],by simp [hbm],by simp [hcm],hab,hac,hbc,hax,hbx,hcx⟩
  · obtain ⟨a,b,c,ham,hbm,hcm,hab,hac,hbc,hax,hbx,hcx⟩ := hb.2 x ht hnb
    exact ⟨a,b,c,by simp [ham],by simp [hbm],by simp [hcm],hab,hac,hbc,hax,hbx,hcx⟩

/-- Trimming a covered candidate family again does not lose the optimum. -/
theorem covers_trans (f : α → ℕ) (S A B : Finset α)
    (ha : Covers f S A) (hb : Covers f A B) : Covers f S B := by
  refine ⟨fun _ hm => ha.1 (hb.1 hm), ?_⟩
  intro x hx hn
  by_cases hxa : x∈A
  · exact hb.2 x hxa hn
  obtain ⟨a,b,c,ham,hbm,hcm,hab,hac,hbc,hax,hbx,hcx⟩ := ha.2 x hx hxa
  have lift : ∀ y∈A, y∉B → f y≤f x → ThreeBelow f B x := by
    intro y hy hny hyx
    obtain ⟨u,v,w,hu,hv,hw,huv,huw,hvw,huy,hvy,hwy⟩ := hb.2 y hy hny
    exact ⟨u,v,w,hu,hv,hw,huv,huw,hvw,huy.trans hyx,hvy.trans hyx,hwy.trans hyx⟩
  by_cases haB : a∈B
  · by_cases hbB : b∈B
    · by_cases hcB : c∈B
      · exact ⟨a,b,c,haB,hbB,hcB,hab,hac,hbc,hax,hbx,hcx⟩
      · exact lift c hcm hcB hcx
    · exact lift b hbm hbB hbx
  · exact lift a ham haB hax

end LeastSymmetry

namespace LeastSymmetry
open Finset
variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- A minimum element of a finite family, with arbitrary deterministic tie
choices permitted. The mathematical optimizer never needs a tree order. -/
theorem exists_least (f : α → ℕ) (S : Finset α) (hne : S.Nonempty) :
    ∃ a∈S, ∀ x∈S, f a≤f x := by
  have hne' : (S.image f).Nonempty := hne.image f
  obtain ⟨a,ha,he⟩ := Finset.mem_image.mp (Finset.min'_mem (S.image f) hne')
  refine ⟨a,ha,?_⟩
  intro x hx
  rw [he]
  exact Finset.min'_le (S.image f) (f x) (Finset.mem_image.mpr ⟨x,hx,rfl⟩)

noncomputable def least (f : α → ℕ) (S : Finset α) (h : S.Nonempty) : α :=
  Classical.choose (exists_least f S h)

theorem least_mem (f : α → ℕ) (S : Finset α) (h : S.Nonempty) : least f S h∈S :=
  (Classical.choose_spec (exists_least f S h)).1

theorem least_le (f : α → ℕ) (S : Finset α) (h : S.Nonempty) (x : α) (hx : x∈S) :
    f (least f S h)≤f x := (Classical.choose_spec (exists_least f S h)).2 x hx

/-- A concrete finite selector. The Python implementation maintains the same
three-score summary with numeric shape identifiers for tie handling. -/
noncomputable def takeLeast (f : α → ℕ) : ℕ → Finset α → Finset α
  | 0, _ => ∅
  | k+1, S => if h : S.Nonempty then
      insert (least f S h) (takeLeast f k (S.erase (least f S h))) else ∅

theorem takeLeast_subset (f : α → ℕ) (k : ℕ) (S : Finset α) : takeLeast f k S⊆S := by
  induction k generalizing S with
  | zero => simp [takeLeast]
  | succ k ih =>
    by_cases h : S.Nonempty
    · rw [takeLeast,dif_pos h]
      exact Finset.insert_subset (least_mem f S h) ((ih _).trans (Finset.erase_subset _ _))
    · simp [takeLeast,h]

theorem takeLeast_card (f : α → ℕ) (k : ℕ) (S : Finset α) :
    (takeLeast f k S).card≤k := by
  induction k generalizing S with
  | zero => simp [takeLeast]
  | succ k ih =>
    by_cases h : S.Nonempty
    · rw [takeLeast,dif_pos h]
      have hs := Finset.card_insert_le (least f S h) (takeLeast f k (S.erase (least f S h)))
      have hi := ih (S.erase (least f S h))
      omega
    · simp [takeLeast,h]

theorem takeLeast_missing (f : α → ℕ) (k : ℕ) (S : Finset α) (x : α)
    (hx : x∈S) (hn : x∉takeLeast f k S) :
    (takeLeast f k S).card=k ∧ ∀ a∈takeLeast f k S, f a≤f x := by
  induction k generalizing S with
  | zero => simp [takeLeast]
  | succ k ih =>
    have h : S.Nonempty := ⟨x,hx⟩
    rw [takeLeast,dif_pos h] at hn ⊢
    have hneq : x≠least f S h := by intro e; exact hn (by simp [e])
    have hx' : x∈S.erase (least f S h) := by simp [hx,hneq]
    have hn' : x∉takeLeast f k (S.erase (least f S h)) :=
      fun hm => hn (Finset.mem_insert_of_mem hm)
    have hi := ih (S.erase (least f S h)) hx' hn'
    have hnot : least f S h∉takeLeast f k (S.erase (least f S h)) := by
      intro hm
      have hm' := takeLeast_subset f k (S.erase (least f S h)) hm
      exact (Finset.mem_erase.mp hm').1 rfl
    constructor
    · rw [Finset.card_insert_of_notMem hnot,hi.1]
    · intro a ha
      rcases Finset.mem_insert.mp ha with he | hm
      · subst a; exact least_le f S h x hx
      · exact hi.2 a hm

/-- Selecting the three smallest distinct shapes is an actual coverage
operation, including size classes containing fewer than three shapes. -/
theorem takeThree_covers (f : α → ℕ) (S : Finset α) : Covers f S (takeLeast f 3 S) := by
  refine ⟨takeLeast_subset f 3 S, ?_⟩
  intro x hx hn
  have ht := takeLeast_missing f 3 S x hx hn
  have hc : 2<(takeLeast f 3 S).card := by omega
  obtain ⟨a,b,c,ha,hb,hcc,hab,hac,hbc⟩ := Finset.two_lt_card_iff.mp hc
  exact ⟨a,b,c,ha,hb,hcc,hab,hac,hbc,ht.2 a ha,ht.2 b hb,ht.2 c hcc⟩

/-- The unequal-size root product has the usual additive score. -/
theorem covers_product (f : α → ℕ) (g : β → ℕ)
    (S A : Finset α) (T B : Finset β)
    (hs : Covers f S A) (ht : Covers g T B) :
    Covers (fun p : α×β => f p.1+g p.2) (S×ˢT) (A×ˢB) := by
  refine ⟨Finset.product_subset_product hs.1 ht.1, ?_⟩
  rintro ⟨x,y⟩ hxy hn
  obtain ⟨hx,hy⟩ := Finset.mem_product.mp hxy
  have amin : ∃ a∈A, f a≤f x := by
    by_cases hxA : x∈A
    · exact ⟨x,hxA,le_rfl⟩
    · obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc,hax,hbx,hcx⟩ := hs.2 x hx hxA
      exact ⟨a,ha,hax⟩
  have bmin : ∃ b∈B, g b≤g y := by
    by_cases hyB : y∈B
    · exact ⟨y,hyB,le_rfl⟩
    · obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc,hay,hby,hcy⟩ := ht.2 y hy hyB
      exact ⟨a,ha,hay⟩
  by_cases hxA : x∈A
  · have hyB : y∉B := by intro hm; exact hn (by simp [hxA,hm])
    obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc,hay,hby,hcy⟩ := ht.2 y hy hyB
    refine ⟨(x,a),(x,b),(x,c),by simp [hxA,ha],by simp [hxA,hb],
      by simp [hxA,hc],?_,?_,?_,?_,?_,?_⟩
    all_goals simp_all
  · obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc,hax,hbx,hcx⟩ := hs.2 x hx hxA
    obtain ⟨v,hv,hvy⟩ := bmin
    refine ⟨(a,v),(b,v),(c,v),by simp [ha,hv],by simp [hb,hv],
      by simp [hc,hv],?_,?_,?_,?_,?_,?_⟩
    · simpa using hab
    · simpa using hac
    · simpa using hbc
    · exact Nat.add_le_add hax hvy
    · exact Nat.add_le_add hbx hvy
    · exact Nat.add_le_add hcx hvy

/-- An injective shape constructor transports a coverage certificate. -/
theorem covers_image (f : α → ℕ) (g : β → ℕ) (e : α → β)
    (he : Function.Injective e) (score : ∀ a, g (e a)=f a)
    (S A : Finset α) (h : Covers f S A) : Covers g (S.image e) (A.image e) := by
  refine ⟨Finset.image_subset_image h.1, ?_⟩
  intro x hx hn
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
  have hyA : y∉A := by intro hm; exact hn (Finset.mem_image.mpr ⟨y,hm,rfl⟩)
  obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc,hay,hby,hcy⟩ := h.2 y hy hyA
  refine ⟨e a, e b, e c, Finset.mem_image_of_mem e ha,
    Finset.mem_image_of_mem e hb, Finset.mem_image_of_mem e hc,
    fun hh => hab (he hh),fun hh => hac (he hh),fun hh => hbc (he hh),?_,?_,?_⟩
  all_goals simp only [score]; assumption

/-- One complete equal-child DP step: expand the retained unordered pairs,
then trim back to three. This combines the collision argument with the actual
finite selector, rather than assuming the retained shapes are optimal. -/
theorem compressed_square_step (f : α → ℕ) (S A : Finset α) (h : Covers f S A) :
    Covers (pairScore f) S.sym2 (takeLeast (pairScore f) 3 A.sym2) := by
  exact covers_trans _ _ _ _ (covers_square f S A h) (takeThree_covers _ _)

end LeastSymmetry
