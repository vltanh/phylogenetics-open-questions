module

public import IncompleteDistance.Root

@[expose] public section

namespace IncompleteDistance

open Finset
variable {n : ℕ} {a : Fin n} {T : Tree n a} {U : Tree n a} {S : Clade n} {E : Mask n} {ε : ℝ} {g : ℝ} {x y z r : Fin n}

/-- A spare taxon x has closeness on all its incident pairs, including missing ones. -/
def CloseOn (T U : Tree n a) (S : Clade n) (x : Fin n) (E : Mask n) (ε : ℝ) :=
  ∀ i ∈ insert a S, ∀ j ∈ insert a S, i ≠ j → observed E i j ∨ i = x ∨ j = x →
    |T.distance i j - U.distance i j| ≤ 2*ε

def Witness (a : Fin n) (S : Clade n) (x : Fin n) (E : Mask n) (g ε : ℝ) :=
  ∃ T U : Tree n a, Frame T S g ∧ Frame U S g ∧ T.clades ≠ U.clades ∧ CloseOn T U S x E ε

private theorem close_step {T' U' : Tree n a}
    (h : CloseOn T U S x E ε) (ft : Extends T T' S x r g) (fu : Extends U U' S x r g)
    (hx : x ∈ insert a S) (he : 0 ≤ ε) :
    CloseOn T' U' (insert r S) x E ε := by
  intro i hi j hj ne obs
  rw [insert_comm] at hi hj
  rw [ft i hi j hj ne,fu i hi j hj ne,add_sub_add_right_eq_sub,add_sub_add_right_eq_sub]
  by_cases e : collapse x r i = collapse x r j
  · simp [e,Tree.distance]; linarith
  apply h _ (collapse_mem hx hi) _ (collapse_mem hx hj) e
  unfold collapse
  split_ifs <;> tauto

private theorem add_taxon (w : Witness a S x E g ε) (hx : x ∈ insert a S) (hg : 0 < g)
    (he : 0 ≤ ε) (hr : r ∉ S) (ha : r ≠ a) : Witness a (insert r S) x E g ε := by
  obtain ⟨T,U,f,k,ne,h⟩ := w
  rcases mem_insert.mp hx with e|h'
  · subst x
    refine ⟨_,_,f.above_frame hg hr ha,k.above_frame hg hr ha,?_,
      close_step h (f.above_metric hg hr ha) (k.above_metric hg hr ha) hx he⟩
    intro eq
    apply ne
    ext B
    rw [f.above_recovers hr,k.above_recovers hr,eq]
  refine ⟨_,_,f.graft_frame hg h' hr ha,k.graft_frame hg h' hr ha,?_,
    close_step h (f.graft_metric hg h' hr ha) (k.graft_metric hg h' hr ha) hx he⟩
  intro eq
  apply ne
  ext B
  rw [f.graft_recovers h' hr,k.graft_recovers h' hr,eq]

theorem Witness.full (w : Witness a S x E g ε) (hx : x ∈ insert a S) (hg : 0 < g)
    (he : 0 ≤ ε) :
    ∃ T U : Tree n a, T.Valid g ∧ U.Valid g ∧ T.clades ≠ U.clades ∧
      noise E T.distance U.distance (2*ε) := by
  have hs : S ⊆ rest a := by
    obtain ⟨T,_,f,_⟩ := w
    exact fun {_} h => mem_rest.mpr (f.neq h)
  have grow (B : Clade n) (hb : B ⊆ rest a) : Witness a (B ∪ S) x E g ε := by
    induction B using Finset.induction_on with
    | empty => simpa
    | @insert i B _ ih =>
      rw [insert_union]
      have ih' := ih (Subset.trans (subset_insert _ _) hb)
      by_cases hi : i ∈ B ∪ S
      · rwa [insert_eq_of_mem hi]
      apply add_taxon ih' _ hg he hi (mem_rest.mp (hb (mem_insert_self _ _)))
      grind
  have hall := grow (rest a) Subset.rfl
  rw [union_eq_left.mpr hs] at hall
  obtain ⟨T,U,f,k,ne,h⟩ := hall
  refine ⟨T,U,f.valid hg,k.valid hg,ne,?_⟩
  have all (i : Fin n) : i ∈ insert a (rest a) := by simp [rest]
  exact fun i j d o => h i (all i) j (all j) d (.inl o)

theorem midpoint_noise (h : noise E T.distance U.distance (2*ε)) :
    ∃ D : Distance n, symmetric D ∧ noise E D T.distance ε ∧ noise E D U.distance ε := by
  refine ⟨fun i j => (T.distance i j + U.distance i j)/2,?_,?_,?_⟩
  · intro i j; dsimp; rw [T.distance_symm i j,U.distance_symm i j]
  all_goals
    intro i j d o
    have hs := abs_le.mp (h i j d o)
    rw [abs_le]
    constructor <;> linarith

end IncompleteDistance
