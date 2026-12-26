module
public import SparseSplits.Model
public import SparseSplits.Realize
public import SparseSplits.Bound
import Mathlib.Tactic
@[expose] public noncomputable section
namespace SparseSplits
open Finset Filter
open scoped Classical

variable {n m g b : ℕ} {ι : Type} [Fintype ι]
  {N : Candidate n} {π : Groups n m ι} {X Z T : Alignment n m}

lemma mem_networks : N ∈ networks n g ↔ N.valid g := by
  simp [networks]

lemma mem_feasible : N ∈ feasible g π X b ↔ N.valid g ∧ N.fits π X b := by
  rw [feasible,mem_filter,mem_networks]

theorem enumerated {n r g : ℕ} (A : Graph n r) (h : A.Valid g) :
    ∃ e : r < n, (⟨⟨r,e⟩,A⟩ : Candidate n) ∈ networks n g := by
  exact ⟨(count_bound A h).1,mem_networks.mpr h⟩

theorem mutationPanel {n m g : ℕ} (N : Candidate n) (h : N.valid g) (Y : Panel n m) :
    N.explains Y ↔ ∀ j, N.2.oneChange (Y j) := by
  exact forall_congr' fun _ => split_iff_mutation N.2 h _

lemma changed_comm (π : Groups n m ι) (X Z : Alignment n m) : changed π X Z = changed π Z X := by
  ext
  simp only [changed,mem_filter,mem_univ,true_and]
  exact exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ => ne_comm

lemma changed_triangle (π : Groups n m ι) (X Z T : Alignment n m) :
    (changed π X T).card ≤ (changed π X Z).card + (changed π Z T).card := by
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro a ha
  obtain ⟨j,i,e,d⟩ := (mem_filter.mp ha).2
  rw [mem_union]
  by_cases eq : X j i = Z j i
  · exact .inr (mem_filter.mpr ⟨mem_univ _, j,i,e,eq ▸ d⟩)
  · exact .inl (mem_filter.mpr ⟨mem_univ _, j,i,e,eq⟩)

lemma repair (fit : N.fits π X b) :
    ∃ Z, sameMask X Z ∧ (changed π X Z).card ≤ b ∧ N.clean Z := by
  obtain ⟨Y,hY,small⟩ := fit
  let Z : Alignment n m := fun j i => if X j i = none then none else some (Y j i)
  refine ⟨Z,fun j i => by simp [Z],le_trans (card_le_card ?_) small,?_⟩
  · intro a ha
    obtain ⟨j,i,e,d⟩ := (mem_filter.mp ha).2
    have k : X j i ≠ none := by intro h; simp [Z,h] at d
    rw [show Z j i = some (Y j i) by simp [Z,k]] at d
    exact mem_filter.mpr ⟨mem_univ _,j,i,e,k,d⟩
  · refine fun j => ⟨Y j,hY j,fun i => ?_⟩
    simp [Z]
    grind

lemma budget (good : N.clean Z) (small : (changed π X Z).card ≤ b) : N.fits π X b := by
  choose Y hY agree using good
  refine ⟨Y,hY,le_trans (card_le_card ?_) small⟩
  intro a ha
  obtain ⟨j,i,e,k,d⟩ := (mem_filter.mp ha).2
  refine mem_filter.mpr ⟨mem_univ _,j,i,e,?_⟩
  intro eq
  rcases agree j i with l|r
  · exact k (eq.trans l)
  · exact d (eq.trans r)

theorem repairSpec {n m g b : ℕ} {ι : Type} [Fintype ι]
    (N : Candidate n) (π : Groups n m ι) (X : Alignment n m) :
    N ∈ feasible g π X b ↔
      N.valid g ∧ ∃ Z, sameMask X Z ∧ (changed π X Z).card ≤ b ∧ N.clean Z := by
  rw [mem_feasible]
  exact and_congr_right fun _ => ⟨repair,fun ⟨_,_,d,c⟩ => budget c d⟩

theorem bestSpec {n m g b : ℕ} {ι : Type} [Fintype ι]
    (π : Groups n m ι) (X : Alignment n m) (h : (feasible g π X b).Nonempty) :
    (best g π X b).Nonempty ∧ ∀ N ∈ best g π X b, N ∈ feasible g π X b ∧
      ∀ M ∈ feasible g π X b, N.1.val ≤ M.1.val := by
  obtain ⟨N,hN,low⟩ := exists_min_image _ (fun A : Candidate n => A.1.val) h
  exact ⟨⟨N,mem_filter.mpr ⟨hN,low⟩⟩,fun _ hM => mem_filter.mp hM⟩

end SparseSplits
