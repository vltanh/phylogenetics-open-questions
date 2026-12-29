module
public import RankBase

@[expose] public section
namespace QuartetPenalty.AnchorTree
open Finset
variable {X : Type*} [Fintype X] [DecidableEq X]

abbrev Family (X : Type*) := Finset (Finset X)

def Laminar (H : Family X) := ∀ A∈H, ∀ B∈H, A⊆B ∨ B⊆A ∨ Disjoint A B

def away (w : X) (S : Finset X) := if w∈S then Sᶜ else S

def oriented (H : Family X) (w : X) := H.image (away w)

private theorem away_nested (w : X) {A B : Finset X} (h : A ⊆ B) :
    away w A ⊆ away w B ∨ away w B ⊆ away w A ∨ Disjoint (away w A) (away w B) := by
  by_cases a : w∈A
  · have b := h a
    exact Or.inr (Or.inl (by simpa [away,a,b] using compl_subset_compl.mpr h))
  · by_cases b : w∈B
    · refine Or.inr (Or.inr ?_)
      simp only [away,a,b,↓reduceIte]
      exact disjoint_left.mpr (fun _ hx hy => mem_compl.mp hy (h hx))
    · exact Or.inl (by simpa [away,a,b] using h)

theorem reroot_laminar (H : Family X) (lam : Laminar H) (w : X) : Laminar (oriented H w) := by
  rintro _ hA _ hB
  obtain ⟨A,a,rfl⟩ := mem_image.mp hA
  obtain ⟨B,b,rfl⟩ := mem_image.mp hB
  rcases lam A a B b with sub|sub|dis
  · exact away_nested w sub
  · have s := away_nested w sub
    rcases s with h|h|h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h.symm)
  · by_cases x : w∈A
    · have y : w∉B := fun hy => disjoint_left.mp dis x hy
      exact Or.inr (Or.inl (by simpa [away,x,y] using
        (show B⊆Aᶜ from fun _ hb => mem_compl.mpr (fun ha => disjoint_left.mp dis ha hb))))
    · by_cases y : w∈B
      · exact Or.inl (by simpa [away,x,y] using
          (show A⊆Bᶜ from fun _ ha => mem_compl.mpr (fun hb => disjoint_left.mp dis ha hb)))
      · exact Or.inr (Or.inr (by simpa [away,x,y] using dis))

def divides (S : Finset X) (a b c d : X) : Prop :=
  (a∈S ∧ b∈S ∧ c∉S ∧ d∉S) ∨ (a∉S ∧ b∉S ∧ c∈S ∧ d∈S)

def displays (H : Family X) (a b c d : X) := ∃ S∈H, divides S a b c d

attribute [local instance] Classical.propDecidable

noncomputable def outcome (H : Family X) (w z x y : X) : Outcome :=
  if displays H w x y z then .forward else if displays H w y x z then .backward
  else if displays H w z x y then .third else .star

def shared (H : Family X) (w z x : X) := (oriented H w).filter (fun S => z∈S ∧ x∈S)

def rank (H : Family X) (w z x : X) : ℤ := (shared H w z x).card

private theorem witness_iff (H : Family X) (w x y z : X) :
    displays H w x y z ↔ ∃ S∈oriented H w, z∈S ∧ y∈S ∧ x∉S := by
  constructor
  · rintro ⟨A,hA,s⟩
    refine ⟨away w A,mem_image_of_mem _ hA,?_⟩
    rcases s with ⟨wA,xA,yA,zA⟩|⟨wA,xA,yA,zA⟩ <;> simp [away,wA,xA,yA,zA]
  · rintro ⟨_,hS,zS,yS,xS⟩
    obtain ⟨A,hA,rfl⟩ := mem_image.mp hS
    refine ⟨A,hA,?_⟩
    by_cases wA : w∈A
    · simp [away,wA] at zS yS xS
      exact Or.inl ⟨wA,xS,yS,zS⟩
    · simp [away,wA] at zS yS xS
      exact Or.inr ⟨wA,xS,yS,zS⟩

theorem rank_lt_iff (H : Family X) (lam : Laminar H) (w z x y : X) :
    rank H w z x < rank H w z y ↔ displays H w x y z := by
  rw [witness_iff]
  constructor
  · intro h
    have lt : (shared H w z x).card < (shared H w z y).card := by unfold rank at h; exact_mod_cast h
    obtain ⟨A,hA⟩ := sdiff_nonempty_of_card_lt_card lt
    obtain ⟨hy,hx⟩ := mem_sdiff.mp hA
    obtain ⟨atH,zA,yA⟩ := mem_filter.mp hy
    exact ⟨A,atH,zA,yA,fun xA => hx (mem_filter.mpr ⟨atH,zA,xA⟩)⟩
  · rintro ⟨A,a,zA,yA,xA⟩
    have sub : shared H w z x ⊆ shared H w z y := by
      intro B hB
      obtain ⟨b,zB,xB⟩ := mem_filter.mp hB
      rcases reroot_laminar H lam w A a B b with ab|ba|dis
      · exact mem_filter.mpr ⟨b,zB,ab yA⟩
      · exact (xA (ba xB)).elim
      · exact (disjoint_left.mp dis zA zB).elim
    have skip : ¬shared H w z y ⊆ shared H w z x := fun ba =>
      xA (mem_filter.mp (ba (mem_filter.mpr ⟨a,zA,yA⟩))).2.2
    have lt := card_lt_card (ssubset_iff_subset_not_subset.mpr ⟨sub,skip⟩)
    unfold rank; exact_mod_cast lt

/-- Project arbitrary leaves onto the path between two anchors. Equal ranks permit
either an unresolved quartet or two leaves branching off together. -/
theorem path_projection (H : Family X) (lam : Laminar H) (w z x y : X) :
    (rank H w z x < rank H w z y → outcome H w z x y=.forward) ∧
    (rank H w z y < rank H w z x → outcome H w z x y=.backward) ∧
    (rank H w z x = rank H w z y → outcome H w z x y=.third ∨ outcome H w z x y=.star) := by
  have a := rank_lt_iff H lam w z x y
  have b := rank_lt_iff H lam w z y x
  constructor
  · intro h; simp [outcome,a.mp h]
  constructor
  · intro h; simp [outcome,←a,←b,h,not_lt_of_gt h]
  · intro h
    by_cases third : displays H w z x y <;> simp [outcome,←a,←b,h,third]


theorem weak_projection {p : ℚ} (hp:p≤1) (before:Bool) (H : Family X) (lam : Laminar H) (w z x y : X) :
    pairCost p before (rank H w z x) (rank H w z y) ≤ record p before (outcome H w z x y) := by
  obtain ⟨a,b,c⟩ := path_projection H lam w z x y
  exact weak_slice p hp before _ _ _ a b c


section
omit [Fintype X]
/-- Common pendant subtrees on the two anchor sets, with the other leaves on the spine. -/
structure Ends (X : Type*) [DecidableEq X] where
  left : Finset X
  right : Finset X
  ordinary : Finset X
  lr : Disjoint left right
  lo : Disjoint left ordinary
  ro : Disjoint right ordinary
  base : Family X
  left_edge : left∈base
  right_edge : right∈base
  contained : ∀ S∈base, S⊆left ∨ S⊆right
  hierarchy : Laminar base

def suffix (E : Ends X) (τ : X→ℤ) (v : ℤ) := E.right ∪ E.ordinary.filter (fun x => v≤τ x)

def caterpillar (E : Ends X) (τ : X→ℤ) :=
  E.base ∪ E.ordinary.image (fun x => suffix E τ (τ x))

private theorem left_suffix (E : Ends X) (τ : X→ℤ) (v : ℤ) : Disjoint E.left (suffix E τ v) := by
  apply disjoint_left.mpr
  intro x hx h
  rcases mem_union.mp h with z|o
  · exact disjoint_left.mp E.lr hx z
  · exact disjoint_left.mp E.lo hx (mem_filter.mp o).1

private theorem right_suffix (E : Ends X) (τ : X→ℤ) (v : ℤ) : E.right⊆suffix E τ v := subset_union_left

private theorem ordinary_suffix (E : Ends X) (τ : X→ℤ) (v : ℤ) {x:X} (h : x∈E.ordinary) :
    x∈suffix E τ v ↔ v≤τ x := by
  have hz : x∉E.right := fun hr => disjoint_left.mp E.ro hr h
  simp [suffix,h,hz]

theorem caterpillar_laminar (E : Ends X) (τ : X→ℤ) : Laminar (caterpillar E τ) := by
  have join (A) (h:A∈E.base) (v) : A⊆suffix E τ v ∨ Disjoint A (suffix E τ v) := by
    rcases E.contained A h with l|r
    · exact Or.inr ((left_suffix E τ v).mono_left (Finset.coe_subset.mpr l))
    · exact Or.inl (r.trans (right_suffix E τ v))
  intro A ha B hb
  rcases mem_union.mp ha with a|a <;> rcases mem_union.mp hb with b|b
  · exact E.hierarchy _ a _ b
  · obtain ⟨v,_,rfl⟩ := mem_image.mp b
    rcases join A a (τ v) with sub|dis
    · exact Or.inl sub
    · exact Or.inr (Or.inr dis)
  · obtain ⟨v,_,rfl⟩ := mem_image.mp a
    rcases join B b (τ v) with sub|dis
    · exact Or.inr (Or.inl sub)
    · exact Or.inr (Or.inr dis.symm)
  · obtain ⟨v,_,rfl⟩ := mem_image.mp a
    obtain ⟨u,_,rfl⟩ := mem_image.mp b
    have dec (i j : ℤ) (h:i≤j) : suffix E τ j ⊆ suffix E τ i :=
      union_subset_union_right (fun x hx => mem_filter.mpr
        ⟨(mem_filter.mp hx).1,h.trans (mem_filter.mp hx).2⟩)
    rcases le_total (τ u) (τ v) with le|le
    · exact Or.inl (dec _ _ le)
    · exact Or.inr (Or.inl (dec _ _ le))

private theorem base_side (E : Ends X) {w z x y:X} (hw:w∈E.left) (hz:z∈E.right)
    (hx:x∈E.ordinary) (hy:y∈E.ordinary) {A} (ha:A∈E.base) :
    ¬divides A w x y z ∧ ¬divides A w z x y := by
  have nx : x∉A := (E.contained A ha).elim
    (fun l h => disjoint_left.mp E.lo (l h) hx) (fun r h => disjoint_left.mp E.ro (r h) hx)
  have ny : y∉A := (E.contained A ha).elim
    (fun l h => disjoint_left.mp E.lo (l h) hy) (fun r h => disjoint_left.mp E.ro (r h) hy)
  have diff : ¬(w∈A ∧ z∈A) := fun wz => (E.contained A ha).elim
    (fun l => disjoint_left.mp E.lr (l wz.2) hz) (fun r => disjoint_left.mp E.lr hw (r wz.1))
  simp [divides,nx,ny,diff]

theorem caterpillar_split (E : Ends X) (τ : X→ℤ) {w z x y:X} (hw:w∈E.left) (hz:z∈E.right)
    (hx:x∈E.ordinary) (hy:y∈E.ordinary) : displays (caterpillar E τ) w x y z ↔ τ x < τ y := by
  constructor
  · rintro ⟨A,ha,sep⟩
    rcases mem_union.mp ha with b|b
    · exact ((base_side E hw hz hx hy b).1 sep).elim
    · obtain ⟨v,_,rfl⟩ := mem_image.mp b
      have wout := disjoint_left.mp (left_suffix E τ (τ v)) hw
      have zin := right_suffix E τ (τ v) hz
      simp [divides,wout,zin,ordinary_suffix E τ _ hx,ordinary_suffix E τ _ hy] at sep
      omega
  · intro lt
    refine ⟨suffix E τ (τ y),mem_union_right _ (mem_image_of_mem _ hy),Or.inr ⟨?_,?_,?_,?_⟩⟩
    · exact disjoint_left.mp (left_suffix E τ _) hw
    · exact fun h => (not_le_of_gt lt) ((ordinary_suffix E τ _ hx).mp h)
    · exact (ordinary_suffix E τ _ hy).mpr le_rfl
    · exact right_suffix E τ _ hz

/-- Equal ranks are exposed as a genuine multifurcation on the spine. -/
theorem caterpillar_outcome (E : Ends X) (τ : X→ℤ) {w z x y:X} (hw:w∈E.left) (hz:z∈E.right)
    (hx:x∈E.ordinary) (hy:y∈E.ordinary) : outcome (caterpillar E τ) w z x y = comparison (τ x) (τ y) := by
  have n : ¬displays (caterpillar E τ) w z x y := by
    rintro ⟨A,hA,d⟩
    rcases mem_union.mp hA with b|b
    · exact (base_side E hw hz hx hy b).2 d
    · obtain ⟨v,_,rfl⟩ := mem_image.mp b
      have wout := disjoint_left.mp (left_suffix E τ (τ v)) hw
      have zin := right_suffix E τ (τ v) hz
      simp [divides,wout,zin] at d
  simp [outcome,comparison,caterpillar_split E τ hw hz hx hy,caterpillar_split E τ hw hz hy hx,n]

def selected (A : Finset X) (q : Fin 4 → X) := univ.filter (fun i => q i∈A)
private def twoTwo (A : Finset (Fin 4)) := A = {0,1} ∨ A = {2,3}
private instance (A : Finset (Fin 4)) : Decidable (twoTwo A) := by unfold twoTwo; infer_instance

private theorem separate_mask (A : Finset X) (q : Fin 4 → X) :
    divides A (q 0) (q 1) (q 2) (q 3) ↔ twoTwo (selected A q) := by
  have finite (S : Finset (Fin 4)) : divides S 0 1 2 3 ↔ twoTwo S := by
    revert S; unfold divides; decide +kernel
  rw [←finite]; simp [divides,selected]

private theorem anchor_mask (A B : Finset (Fin 4)) (two:2≤A.card) (flat:A⊆B ∨ Disjoint A B)
    (sep:twoTwo B) : twoTwo A := by revert A B; decide +kernel

/-- For every ordered quartet containing at least two taxa from the same anchor
subtree, all three possible displayed-split tests are independent of the spine ranking. -/
theorem anchor_unchanged (E : Ends X) (τ : X→ℤ) (q : Fin 4→X)
    (many : 2≤(selected E.left q).card ∨ 2≤(selected E.right q).card) :
    displays (caterpillar E τ) (q 0) (q 1) (q 2) (q 3) ↔ displays E.base (q 0) (q 1) (q 2) (q 3) := by
  constructor
  · rintro ⟨S,hs,div⟩
    rcases mem_union.mp hs with h|h
    · exact ⟨S,h,div⟩
    · obtain ⟨v,_,rfl⟩ := mem_image.mp h
      have m := (separate_mask _ q).mp div
      rcases many with l|r
      · have d : Disjoint (selected E.left q) (selected (suffix E τ (τ v)) q) :=
          disjoint_left.mpr (fun i x y => disjoint_left.mp (left_suffix E τ (τ v))
            (mem_filter.mp x).2 (mem_filter.mp y).2)
        exact ⟨E.left,E.left_edge,(separate_mask _ q).mpr (anchor_mask _ _ l (Or.inr d) m)⟩
      · have sub : selected E.right q ⊆ selected (suffix E τ (τ v)) q :=
          fun _ h => mem_filter.mpr ⟨mem_univ _,right_suffix E τ (τ v) (mem_filter.mp h).2⟩
        exact ⟨E.right,E.right_edge,(separate_mask _ q).mpr (anchor_mask _ _ r (Or.inl sub) m)⟩
  · rintro ⟨S,h,d⟩; exact ⟨S,mem_union_left _ h,d⟩

end

end QuartetPenalty.AnchorTree
