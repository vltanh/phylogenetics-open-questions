module
public import Mathlib.Tactic

@[expose] public noncomputable section
namespace NetworkRankings
open Finset
attribute [local instance] Classical.propDecidable
variable {A : Type*} [DecidableEq A]

/-- Reverse topological orders as lists, so the first item can be deleted. -/
def words (D : A→A→Prop) (S : Finset A) : Finset (List A) :=
  S.toList.permutations.toFinset.filter fun w => w.Pairwise (fun x y => ¬ D x y)

theorem mem_words {D : A→A→Prop} {S : Finset A} {w : List A} :
    w∈words D S ↔ w.Nodup ∧ (∀ i, i∈w ↔ i∈S) ∧ w.Pairwise (fun x y => ¬D x y) := by
  simp only [words,mem_filter,List.mem_toFinset,List.mem_permutations]
  constructor
  · rintro ⟨h,hw⟩
    exact ⟨h.nodup_iff.mpr S.nodup_toList,fun i => by simpa using h.mem_iff (a:=i),hw⟩
  · rintro ⟨hd,hm,hp⟩
    exact ⟨(List.perm_ext_iff_of_nodup hd S.nodup_toList).mpr (by simpa using hm),hp⟩

def terminal (D : A→A→Prop) (S : Finset A) (i : A) := ∀ j∈S, ¬D i j

theorem words_cons {D : A→A→Prop} (irr : ∀ i, ¬D i i) (S : Finset A) (i : A) (l : List A) :
    i::l ∈ words D S ↔ i∈S ∧ terminal D S i ∧ l∈words D (S.erase i) := by
  simp only [mem_words,List.nodup_cons,List.mem_cons,List.pairwise_cons,mem_erase,terminal]
  grind

theorem words_empty (D : A→A→Prop) : words D ∅ = {[]} := by
  ext l
  cases l <;> simp [mem_words]; grind

theorem count_remove (D : A→A→Prop) (irr : ∀ i,¬D i i) (S : Finset A) (ne : S.Nonempty) :
    (words D S).card = ∑ i∈S, if terminal D S i then (words D (S.erase i)).card else 0 := by
  let T := S.filter (terminal D S)
  let add (i : A) := (words D (S.erase i)).image (List.cons i)
  have eq : words D S = T.biUnion add := by
    ext l
    simp only [T,add,mem_biUnion,mem_filter,mem_image]
    cases l with
    | nil =>
      obtain ⟨w,hw⟩ := ne
      simp [mem_words]; grind
    | cons i l => rw [words_cons irr]; grind
  have dis : (↑T : Set A).PairwiseDisjoint add := by
    intro i _ j _ diff
    apply Finset.disjoint_left.mpr
    simp only [add,mem_image]
    grind
  rw [eq,card_biUnion dis]
  simp only [add,card_image_of_injective _ List.cons_injective,T,sum_filter]

end NetworkRankings
