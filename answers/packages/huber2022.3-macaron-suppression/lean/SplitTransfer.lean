module
public import SplitFilter
public import Mathlib

@[expose] public section
namespace Macaron
open Finset LevelTwo
variable {X I : Type*} [DecidableEq X] [DecidableEq I]

omit [DecidableEq X] in
theorem tests_do_not_cross (D : Matrix X) (A B : Finset X) (hA : BridgeTest D A) (hB : BridgeTest D B)
    (symm : ∀ x y, D x y = D y x)
    (a b c d : X) (aA : a∈A) (aB : a∈B) (bA : b∈A) (bB : b∉B)
    (cA : c∉A) (cB : c∈B) (dA : d∉A) (dB : d∉B) : False := by
  have p := (hA a aA b bA c cA d dA).1
  have q := (hB a aB c cB d dB b bB).2
  rw [symm d b,symm c b] at q
  omega

def leafMatrix (d : Matrix I) (x y : I) := if x=y then 0 else d x y + 2

/-- A quartet passing on the exterior representatives passes on an isolated
blob with a fresh pendant edge at every port. Repeated indices use the local
triangle inequality, so arbitrary lengths of the removed arms do no harm. -/
theorem localize_test (D d : Matrix I) (arms : I → ℤ) (A : Finset I)
    (obs : BridgeTest D A) (tri : ∀ x y z, d y z ≤ d x y + d x z)
    (symm : ∀ x y, d x y = d y x) (pos : ∀ x y, 0 ≤ d x y)
    (cross : ∀ x y, x ≠ y → D x y = arms x + d x y + arms y) :
    BridgeTest (leafMatrix d) A := by
  intro x hx y hy z hz w hw
  have xz : x ≠ z := fun e => hz (e ▸ hx)
  have xw : x ≠ w := fun e => hw (e ▸ hx)
  have yz : y ≠ z := fun e => hz (e ▸ hy)
  have yw : y ≠ w := fun e => hw (e ▸ hy)
  obtain ⟨eq,le⟩ := obs x hx y hy z hz w hw
  rw [cross x z xz,cross x w xw,cross y z yz,cross y w yw] at eq
  simp only [leafMatrix,xz,xw,yz,yw,↓reduceIte]
  refine ⟨by omega,?_⟩
  by_cases xy : x=y
  · subst y
    by_cases zw : z=w
    · subst w; simp; have := pos x z; omega
    · simp [zw]; have := tri x z w; omega
  · by_cases zw : z=w
    · subst w; simp [xy]; have h := tri z x y
      rw [symm z x,symm z y] at h; omega
    · simp only [xy,zw,↓reduceIte]
      rw [cross x y xy,cross z w zw,cross x z xz,cross y w yw] at le
      omega

omit [DecidableEq X] [DecidableEq I] in
theorem restrict_test (D : Matrix X) (A : Finset X) (P : Finset I) (rep : I → X)
    (mem : ∀ i, rep i ∈ A ↔ i ∈ P) (obs : BridgeTest D A) :
    BridgeTest (fun x y => D (rep x) (rep y)) P := by
  intro x hx y hy z hz w hw
  exact obs _ ((mem x).mpr hx) _ ((mem y).mpr hy) _
    (fun h => hz ((mem z).mp h)) _ (fun h => hw ((mem w).mp h))

/-- Minimum-cardinality containment gives the branching point at which a
compatible proposed split would refine a single contracted node. -/
theorem smallest_container (family : Finset (Finset X)) (A : Finset X)
    (existsC : ∃ C∈family, A ⊆ C) :
    ∃ C∈family, A ⊆ C ∧ ∀ K∈family, K ⊂ C → ¬ A ⊆ K := by
  classical
  let above := family.filter (fun C => A ⊆ C)
  have nonempty : above.Nonempty := by
    obtain ⟨C,h,inc⟩ := existsC; exact ⟨C,mem_filter.mpr ⟨h,inc⟩⟩
  let sizes := above.image Finset.card
  obtain ⟨C,hc,minimal⟩ := mem_image.mp (min'_mem sizes (nonempty.image _))
  obtain ⟨hc1,hc2⟩ := mem_filter.mp hc
  refine ⟨C,hc1,hc2,?_⟩
  intro K hk less inc
  have lower := min'_le sizes K.card (mem_image_of_mem _ (mem_filter.mpr ⟨hk,inc⟩))
  have upper := card_lt_card less
  omega

omit [DecidableEq X] in
theorem union_of_children (A C : Finset X) (children : Finset (Finset X))
    (inside : A ⊆ C) (cover : ∀ x∈C, ∃ B∈children, x∈B)
    (least : ∀ B∈children, ¬ A ⊆ B)
    (laminar : ∀ B∈children, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B) :
    ∀ x, x∈A ↔ ∃ B∈children, B⊆A ∧ x∈B := by
  intro x
  constructor
  · intro hx
    obtain ⟨B,hB,xb⟩ := cover x (inside hx)
    rcases laminar B hB with inc|inc|dis
    · exact False.elim (least B hB inc)
    · exact ⟨B,hB,inc,xb⟩
    · exact False.elim (Finset.disjoint_left.mp dis hx xb)
  · rintro ⟨B,_,inc,h⟩; exact inc h

omit [DecidableEq X] in
theorem genuine_bridge_test (D : Matrix X) (A : Finset X) (left right : X → ℤ) (length : ℤ)
    (positive : 1 ≤ length)
    (across : ∀ x∈A, ∀ z∉A, D x z = left x + length + right z)
    (sameL : ∀ x∈A, ∀ y∈A, D x y ≤ left x + left y)
    (sameR : ∀ z∉A, ∀ w∉A, D z w ≤ right z + right w) : BridgeTest D A := by
  intro x hx y hy z hz w hw
  rw [across x hx z hz,across y hy w hw,across x hx w hw,across y hy z hz]
  have l := sameL x hx y hy; have r := sameR z hz w hw
  constructor <;> omega

theorem compatible_tests (D : Matrix X) (symm : ∀ x y, D x y = D y x) (A B : Finset X)
    (hA : BridgeTest D A) (hB : BridgeTest D B) (root : X) (ra : root∉A) (rb : root∉B) :
    A ⊆ B ∨ B ⊆ A ∨ Disjoint A B := by
  classical
  by_cases ab : A ⊆ B
  · exact Or.inl ab
  by_cases ba : B ⊆ A
  · exact Or.inr (Or.inl ba)
  obtain ⟨b,hb,hb'⟩ := Finset.not_subset.mp ab
  obtain ⟨c,hc,hc'⟩ := Finset.not_subset.mp ba
  right; right; apply Finset.disjoint_left.mpr
  intro a ha ha'
  exact tests_do_not_cross D A B hA hB symm a b c root ha ha' hb hb' hc' hc ra rb

/-- A local incidence chart of the contracted bridge tree. The only external
identifiability input here is the single-blob test restricted to pendant splits. -/
structure LocalChart (X : Type*) [DecidableEq X] (fam : Finset (Finset X))
    (C : Finset X) (D : Matrix X) where
  arity : ℕ
  parent : Fin arity
  block : Fin arity → Finset X
  parent_side : ∀ x, x∈block parent ↔ x∉C
  child : ∀ j, j≠parent → block j∈fam ∧ block j ⊂ C
  cover : ∀ x, ∃ j, x∈block j
  rep : Fin arity → X
  is_rep : ∀ j, rep j∈block j
  d : Matrix (Fin arity)
  arm : Fin arity → ℤ
  data : ∀ i j, i ≠ j → D (rep i) (rep j) = arm i + d i j + arm j
  triangle : ∀ x y z, d y z ≤ d x y + d x z
  symmetric : ∀ x y, d x y = d y x
  nonnegative : ∀ x y, 0 ≤ d x y
  isolated : ∀ P : Finset (Fin arity), P.Nonempty → (∃ i, i ∉ P) →
    BridgeTest (leafMatrix d) P →
    (∃ j, ∀ i, i∈P ↔ i=j) ∨ (∃ j, ∀ i, i∉P ↔ i=j)

/-- Completeness of the split test after arbitrary positive bridge elongations.
The charts have the standard pendant-only behavior on their isolated node,
with unrestricted additive arms for the selected taxon representatives. -/
theorem decorated_split_iff [Fintype X] (D : Matrix X) (family : Finset (Finset X)) (root : X)
    (symm : ∀ x y, D x y = D y x)
    (top : univ.erase root ∈ family)
    (sound : ∀ B∈family, root∉B ∧ BridgeTest D B)
    (charts : ∀ C∈family, 1<C.card → LocalChart X family C D)
    (A : Finset X) (nonempty : A.Nonempty) (ra : root∉A) : BridgeTest D A ↔ A∈family := by
  classical
  refine ⟨?_,fun h => (sound A h).2⟩
  intro test
  by_contra missing
  have inTop : A ⊆ univ.erase root := fun x hx => mem_erase.mpr ⟨fun e => ra (e ▸ hx),mem_univ _⟩
  obtain ⟨C,fc,ac,least⟩ := smallest_container family A ⟨_,top,inTop⟩
  have ca : ¬C ⊆ A := fun h => missing (Finset.Subset.antisymm ac h ▸ fc)
  have proper : A ⊂ C := Finset.ssubset_iff_subset_ne.mpr ⟨ac,fun h => ca (h ▸ Finset.Subset.rfl)⟩
  have big : 1<C.card := lt_of_le_of_lt (Finset.card_pos.mpr nonempty) (card_lt_card proper)
  let g := charts C fc big
  let P := univ.filter (fun j => g.block j ⊆ A)
  have uniform (i : Fin g.arity) (x : X) (xi : x∈g.block i) : x∈A ↔ i∈P := by
    change x∈A ↔ i∈univ.filter _
    simp only [mem_filter,mem_univ,true_and]
    refine ⟨?_,fun h=>h xi⟩
    intro xa
    by_cases ip : i=g.parent
    · subst i;exact False.elim ((g.parent_side x).mp xi (ac xa))
    obtain ⟨f,lt⟩ := g.child i ip
    obtain ⟨away,h⟩ := sound _ f
    rcases compatible_tests D symm A _ test h root ra away with one|two|zero
    · exact False.elim (least _ f lt one)
    · exact two
    · exact False.elim (disjoint_left.mp zero xa xi)
  have obs := restrict_test D A P g.rep (fun i=>uniform i _ (g.is_rep i)) test
  have localTest := localize_test _ _ _ P obs g.triangle g.symmetric g.nonnegative g.data
  have parentOut : g.parent ∉ P := by
    intro h; have vals := (uniform _ _ (g.is_rep g.parent)).mpr h
    exact (g.parent_side _).mp (g.is_rep g.parent) (ac vals)
  have inside : P.Nonempty := by
    obtain ⟨x,hx⟩ := nonempty
    obtain ⟨i,hi⟩ := g.cover x
    exact ⟨i,(uniform i x hi).mp hx⟩
  rcases g.isolated P inside ⟨g.parent,parentOut⟩ localTest with ⟨j,alone⟩|⟨j,alone⟩
  · have jp : j∈P := (alone j).mpr rfl
    have notParent : j≠g.parent := fun h => parentOut (h ▸ jp)
    have eq : A = g.block j := by
      ext x
      refine ⟨?_,fun h => (uniform j x h).mpr jp⟩
      intro hx;obtain ⟨i,h⟩ := g.cover x
      obtain rfl := (alone i).mp ((uniform i x h).mp hx)
      exact h
    exact missing (eq ▸ (g.child j notParent).1)
  · obtain rfl := (alone g.parent).mp parentOut
    obtain ⟨x,xc,xa⟩ := Finset.not_subset.mp ca
    obtain ⟨i,xi⟩ := g.cover x
    have ip := (alone i).mp (fun mem => xa ((uniform i x xi).mpr mem))
    exact (g.parent_side x).mp (ip ▸ xi) xc

end Macaron
