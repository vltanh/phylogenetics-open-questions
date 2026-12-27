import Mathlib

/-! Canonical definitions.  The independent challenge copies this file verbatim. -/
noncomputable section
namespace SymmetricMeanChallenge

/-- Leaves of the regular rooted tree with the given successive arities. -/
def Leaves : List ℕ → Type
  | [] => Unit
  | b :: bs => Fin b × Leaves bs

instance leavesFintype : (bs : List ℕ) → Fintype (Leaves bs)
  | [] => inferInstanceAs (Fintype Unit)
  | b :: bs => by
    letI := leavesFintype bs
    exact inferInstanceAs (Fintype (Fin b × Leaves bs))

instance leavesDecidableEq : (bs : List ℕ) → DecidableEq (Leaves bs)
  | [] => inferInstanceAs (DecidableEq Unit)
  | b :: bs => by
    letI := leavesDecidableEq bs
    exact inferInstanceAs (DecidableEq (Fin b × Leaves bs))

/-- Rooted-clade compatibility, with empty sets harmless. -/
def Compatible {α : Type*} [DecidableEq α] (A B : Finset α) : Prop :=
  A ⊆ B ∨ B ⊆ A ∨ Disjoint A B

/-- A hierarchy is a pairwise compatible collection of clades. -/
def Hierarchy {α : Type*} [DecidableEq α] (H : Finset (Finset α)) : Prop :=
  ∀ A ∈ H, ∀ B ∈ H, Compatible A B

/-- All recursive tree automorphisms, represented as literal leaf permutations. -/
def IsAuto : (bs : List ℕ) → Equiv.Perm (Leaves bs) → Prop
  | [], _ => True
  | b :: bs, g => ∃ p : Equiv.Perm (Fin b),
      ∃ e : Fin b → Equiv.Perm (Leaves bs),
        (∀ i, IsAuto bs (e i)) ∧ ∀ x, g x = (p x.1, e x.1 x.2)

/-- A nonempty rooted clade of the source regular tree (including leaves/root). -/
def Cylinder : (bs : List ℕ) → Finset (Leaves bs) → Prop
  | [], S => S = Finset.univ
  | b :: bs, S => S = Finset.univ ∨ ∃ i : Fin b,
      ∃ A : Finset (Leaves bs), Cylinder bs A ∧ S = A.image (fun x => (i, x))

/-- Each relabeling of S is compatible with S. -/
def OrbitCompatible (bs : List ℕ) (S : Finset (Leaves bs)) : Prop :=
  ∀ g : Equiv.Perm (Leaves bs), IsAuto bs g → Compatible S (S.image g)

/-- Invariance of the actual clade collection under all source automorphisms. -/
def InvariantHierarchy (bs : List ℕ) (H : Finset (Finset (Leaves bs))) : Prop :=
  ∀ g : Equiv.Perm (Leaves bs), IsAuto bs g → ∀ S ∈ H, S.image g ∈ H

/-- Apply a suffix permutation only in one root child. -/
def rowPerm {ι β : Type*} [DecidableEq ι] (i : ι) (e : Equiv.Perm β) :
    Equiv.Perm (ι × β) where
  toFun x := (x.1, if x.1 = i then e x.2 else x.2)
  invFun x := (x.1, if x.1 = i then e.symm x.2 else x.2)
  left_inv := by rintro ⟨j, x⟩; by_cases h : j = i <;> simp [h]
  right_inv := by rintro ⟨j, x⟩; by_cases h : j = i <;> simp [h]

@[simp] lemma rowPerm_apply {ι β : Type*} [DecidableEq ι] (i : ι)
    (e : Equiv.Perm β) (x : ι × β) :
    rowPerm i e x = (x.1, if x.1 = i then e x.2 else x.2) := rfl

/-- The occupied leaves in root child i. -/
def sectionAt {ι β : Type*} [DecidableEq ι] [DecidableEq β]
    (S : Finset (ι × β)) (i : ι) : Finset β :=
  (S.filter (fun x => x.1 = i)).image Prod.snd

/-- The occupied root children. -/
def occupied {ι β : Type*} [DecidableEq ι] (S : Finset (ι × β)) : Finset ι :=
  S.image Prod.fst

/-- All source clades: a finite set, useful as a permitted-support certificate. -/
def sourceClades (bs : List ℕ) : Finset (Finset (Leaves bs)) :=
  by classical exact Finset.univ.filter (Cylinder bs)

/-- A unique global minimizer, with no geometric existence hidden in the definition. -/
def UniqueMin {X : Type*} (F : X → ℝ) (m : X) : Prop :=
  (∀ x, F m ≤ F x) ∧ (∀ x, F x = F m → x = m)

/-- A weighted clade tree: positive coordinates have compatible support. -/
structure CladeTree (α : Type*) [Fintype α] [DecidableEq α] where
  length : Finset α → ℝ
  nonnegative : ∀ S, 0 ≤ length S
  empty_zero : length ∅ = 0
  compatible : ∀ A B, 0 < length A → 0 < length B → Compatible A B

def support {α : Type*} [Fintype α] [DecidableEq α] (T : CladeTree α) :
    Finset (Finset α) := by classical exact Finset.univ.filter (fun S => 0 < T.length S)

/-- Coordinate invariance of one actual tree. -/
def FixedTree (bs : List ℕ) (T : CladeTree (Leaves bs)) : Prop :=
  ∀ g : Equiv.Perm (Leaves bs), IsAuto bs g → ∀ S, T.length (S.image g) = T.length S

lemma compatible_image {α β : Type*} [DecidableEq α] [DecidableEq β]
    {S T : Finset α} (h : Compatible S T) (f : α → β) (hf : Function.Injective f) :
    Compatible (S.image f) (T.image f) := by
  rcases h with h | h | h
  · exact Or.inl (Finset.image_subset_image h)
  · exact Or.inr (Or.inl (Finset.image_subset_image h))
  · right; right
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨u,hu,hux⟩ := Finset.mem_image.mp hx
    obtain ⟨v,hv,hvx⟩ := Finset.mem_image.mp hy
    have huv : u = v := hf (hux.trans hvx.symm)
    subst v
    exact Finset.disjoint_left.mp h hu hv


/-- Relabel by pulling the clade coordinates back along an actual leaf permutation. -/
def relabel {α : Type*} [Fintype α] [DecidableEq α]
    (g : Equiv.Perm α) (T : CladeTree α) : CladeTree α where
  length S := T.length (S.image g.symm)
  nonnegative S := T.nonnegative _
  empty_zero := by simp [T.empty_zero]
  compatible A B hA hB := by
    have h := compatible_image (T.compatible _ _ hA hB) g g.injective
    have identity : (⇑g ∘ ⇑g.symm) = id := funext g.apply_symm_apply
    simpa only [Finset.image_image, identity, Finset.image_id] using h

@[simp] lemma relabel_image_length {α : Type*} [Fintype α] [DecidableEq α]
    (g : Equiv.Perm α) (T : CladeTree α) (S : Finset α) :
    (relabel g T).length (S.image g) = T.length S := by
  have identity : (⇑g.symm ∘ ⇑g) = id := funext g.symm_apply_apply
  simp [relabel,Finset.image_image,identity]


end SymmetricMeanChallenge

namespace SymmetricMeanChallenge
/-- Source clades at exactly one depth; depth zero is the full leaf set. -/
def AtLevel : (bs : List ℕ) → ℕ → Finset (Leaves bs) → Prop
  | _, 0, S => S = Finset.univ
  | [], _ + 1, _ => False
  | b :: bs, d + 1, S => ∃ i : Fin b, ∃ A : Finset (Leaves bs),
      AtLevel bs d A ∧ S = A.image (fun x => (i,x))
end SymmetricMeanChallenge

namespace SymmetricMeanChallenge
open MeasureTheory

theorem auto_transitive (bs : List ℕ) (x y : Leaves bs) :
    ∃ g : Equiv.Perm (Leaves bs), IsAuto bs g ∧ g x = y := by
  sorry

lemma orbit_eq_of_overlap (bs : List ℕ) {S : Finset (Leaves bs)}
    (hS : OrbitCompatible bs S) (g : Equiv.Perm (Leaves bs)) (hg : IsAuto bs g)
    {x : Leaves bs} (hx : x ∈ S) (hxg : x ∈ S.image g) : S.image g = S := by
  sorry

theorem full_of_two_rows (b : ℕ) (bs : List ℕ) {S : Finset (Leaves (b :: bs))}
    (hS : OrbitCompatible (b :: bs) S) {i j : Fin b} (hij : i ≠ j)
    {x z : Leaves bs} (hix : (i,x) ∈ S) (hjz : (j,z) ∈ S) : S = Finset.univ := by
  sorry

theorem orbit_clade_iff_cylinder (bs : List ℕ) (S : Finset (Leaves bs))
    (hne : S.Nonempty) : OrbitCompatible bs S ↔ Cylinder bs S := by
  sorry

theorem invariant_hierarchy_refines (bs : List ℕ)
    (H : Finset (Finset (Leaves bs))) (hlam : Hierarchy H)
    (hinv : InvariantHierarchy bs H) :
    ∀ S ∈ H, S.Nonempty → S ∈ sourceClades bs := by
  sorry

theorem source_hierarchy_invariant (bs : List ℕ) :
    Hierarchy (sourceClades bs) ∧ InvariantHierarchy bs (sourceClades bs) := by
  sorry

theorem level_transitive (bs : List ℕ) (d : ℕ) (S T : Finset (Leaves bs))
    (hS : AtLevel bs d S) (hT : AtLevel bs d T) :
    ∃ g : Equiv.Perm (Leaves bs), IsAuto bs g ∧ S.image g = T := by
  sorry

theorem fixed_tree_iff_levels (bs : List ℕ) (T : CladeTree (Leaves bs)) :
    FixedTree bs T ↔
      (∀ S, 0 < T.length S → Cylinder bs S) ∧
      (∀ d A B, AtLevel bs d A → AtLevel bs d B → T.length A = T.length B) := by
  sorry

theorem invariant_risk_classification (bs : List ℕ) (F : CladeTree (Leaves bs) → ℝ)
    (m : CladeTree (Leaves bs)) (hm : UniqueMin F m)
    (hF : ∀ g : Equiv.Perm (Leaves bs), IsAuto bs g → ∀ T, F (relabel g T) = F T) :
    (∀ S, 0 < m.length S → Cylinder bs S) ∧
    (∀ d A B, AtLevel bs d A → AtLevel bs d B → m.length A = m.length B) := by
  sorry

theorem finite_mean_classification (bs : List ℕ) {I : Type*} [Fintype I] [DecidableEq I]
    (d : CladeTree (Leaves bs) → CladeTree (Leaves bs) → ℝ)
    (w : I → ℝ) (sample : I → CladeTree (Leaves bs))
    (m : CladeTree (Leaves bs))
    (hm : UniqueMin (fun T => ∑ i, w i * d T (sample i) ^ 2) m)
    (hsym : ∀ g : Equiv.Perm (Leaves bs), IsAuto bs g →
      ∃ p : Equiv.Perm I, (∀ i, w (p i) = w i) ∧
        (∀ i, sample (p i) = relabel g (sample i)))
    (hiso : ∀ g : Equiv.Perm (Leaves bs), IsAuto bs g →
      ∀ A B, d (relabel g A) (relabel g B) = d A B) :
    (∀ S, 0 < m.length S → Cylinder bs S) ∧
    (∀ k A B, AtLevel bs k A → AtLevel bs k B → m.length A = m.length B) := by
  sorry

theorem population_mean_classification (bs : List ℕ)
    [MeasurableSpace (CladeTree (Leaves bs))]
    (d : CladeTree (Leaves bs) → CladeTree (Leaves bs) → ℝ)
    (μ : MeasureTheory.Measure (CladeTree (Leaves bs))) (m : CladeTree (Leaves bs))
    (hm : UniqueMin (fun T => ∫ Y, d T Y ^ 2 ∂μ) m)
    (hsym : ∀ g : Equiv.Perm (Leaves bs), IsAuto bs g →
      MeasurableEmbedding (relabel g) ∧ MeasureTheory.MeasurePreserving (relabel g) μ μ)
    (hiso : ∀ g : Equiv.Perm (Leaves bs), IsAuto bs g →
      ∀ A B, d (relabel g A) (relabel g B) = d A B) :
    (∀ S, 0 < m.length S → Cylinder bs S) ∧
    (∀ k A B, AtLevel bs k A → AtLevel bs k B → m.length A = m.length B) := by
  sorry

theorem forbidden_clade_witness (bs : List ℕ) (S : Finset (Leaves bs))
    (hne : S.Nonempty) (hbad : ¬ Cylinder bs S) :
    ∃ g : Equiv.Perm (Leaves bs), IsAuto bs g ∧ ¬ Compatible S (S.image g) := by
  sorry

theorem approximate_symmetry_bound (bs : List ℕ) (T : CladeTree (Leaves bs))
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hnear : ∀ g : Equiv.Perm (Leaves bs), IsAuto bs g → ∀ S,
      |T.length (S.image g) - T.length S| ≤ δ) :
    ∀ S, ¬ Cylinder bs S → T.length S ≤ δ := by
  sorry

end SymmetricMeanChallenge
