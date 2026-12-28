module
public import FlatRecognition.Graph
public import FlatRecognition.Bridge
@[expose] public noncomputable section
namespace FlatRecognition

theorem anchored_graph {ι α : Type} [Fintype ι] [Fintype α]
    (M : Matrix ι α) (two : onlyPairs M) (simple : simpleRows M) :
    Flat (oppositeTaxa M) ↔ intervalLineGraph M := by
  exact (opposite_characterization M).trans
    ((graph_separation M two simple).trans (separation_interval M two simple))

variable {k : ℕ}

def after (x : Fin k) : Fin k :=
  ⟨(x.val+1)%k,Nat.mod_lt _ (by have := x.isLt;omega)⟩

theorem formula (x : Fin k) :
    (after x).val = if x.val+1=k then 0 else x.val+1 := by
  unfold after
  split
  · rename_i e
    simp [e]
  exact Nat.mod_eq_of_lt (by omega)

theorem cycle_at (i x : Fin k) :
    cycleIncidence k i x = true ↔ x = i ∨ x = after i := by
  simp [cycleIncidence,after,Fin.ext_iff]

theorem no_short (large : 4 ≤ k) (i : Fin k) :
    after i ≠ i ∧ after (after i) ≠ i ∧ after (after (after i)) ≠ i := by
  simp only [Ne,Fin.ext_iff,formula]
  split_ifs <;> omega

theorem cycle_pairs (large : 4 ≤ k) : onlyPairs (cycleIncidence k) := by
  intro i
  apply Finset.card_eq_two.mpr
  exact ⟨i,after i,(no_short large i).1.symm,by ext; simp [cycle_at]⟩

theorem cycle_simple (large : 4 ≤ k) : simpleRows (cycleIncidence k) := by
  intro i j g
  have hi := (cycle_at j i).mp (by rw [←g]; simp [cycle_at])
  have hj := (cycle_at i j).mp (by rw [g]; simp [cycle_at])
  rcases hi with e|e
  · exact e
  rcases hj with f|f
  · exact f.symm
  rw [f] at e
  exact ((no_short large i).2.1 e.symm).elim

theorem overlap (i j : Fin k) :
    (∃ x, cycleIncidence k i x = true ∧ cycleIncidence k j x = true) ↔
      i = j ∨ i = after j ∨ j = after i := by
  simp only [cycle_at]
  have inj : after i = after j → i = j := by
    simp only [Fin.ext_iff,formula]
    intro eq
    split_ifs at eq <;> omega
  constructor
  · rintro ⟨x,a,b⟩
    grind
  rintro (e|e|e)
  · exact ⟨i,.inl rfl,.inl e⟩
  · exact ⟨i,.inl rfl,.inr e⟩
  exact ⟨j,.inr e,.inl rfl⟩

theorem previous (i : Fin k) : ∃ x, after x = i := by
  let x : Fin k := ⟨if i.val=0 then k-1 else i.val-1,by split <;> omega⟩
  exact ⟨x,by simp only [Fin.ext_iff,formula,x]; split_ifs <;> omega⟩

theorem no_intervals (large : 4 ≤ k) : ¬ intervalLineGraph (cycleIncidence k) := by
  rintro ⟨l,r,_,h⟩
  have : NeZero k := ⟨by omega⟩
  obtain ⟨i,_,m⟩ := Finset.exists_min_image Finset.univ r Finset.univ_nonempty
  obtain ⟨x,rfl⟩ := previous i
  have a := (h x (after x)).mp ((overlap _ _).mpr (.inr (.inr rfl)))
  have b := (h (after x) (after (after x))).mp ((overlap _ _).mpr (.inr (.inr rfl)))
  have g := (overlap _ _).mp ((h x (after (after x))).mpr
    ⟨a.1.trans (m _ (Finset.mem_univ _)),b.2.trans (m _ (Finset.mem_univ _))⟩)
  rcases g with e|e|e
  · exact (no_short large x).2.1 e.symm
  · exact (no_short large x).2.2 e.symm
  exact (no_short large (after x)).1 e

def offset (e i : Fin k) : ℕ :=
  if i.val > e.val then i.val-e.val-1 else i.val+k-e.val-1

theorem near_offset (e i j : Fin k) (a : i ≠ e) (b : j ≠ e) :
    (i = j ∨ i = after j ∨ j = after i) ↔
      offset e i ≤ offset e j + 1 ∧ offset e j ≤ offset e i + 1 := by
  simp only [offset,Ne,Fin.ext_iff,formula] at *
  split_ifs <;> omega

theorem path_intervals (e : Fin k) : intervalLineGraph (removeEdge (cycleIncidence k) e) := by
  let f := fun i : {x : Fin k // x ≠ e} => offset e i.val
  refine ⟨fun i => (f i : ℝ),fun i => (f i : ℝ)+1,fun i => by simp,?_⟩
  intro i j
  unfold removeEdge f
  rw [overlap,near_offset e i.val j.val i.property j.property]
  dsimp only
  norm_cast

theorem cycle_obstruction (k : ℕ) (large : 4 ≤ k) :
    ¬ Flat (oppositeTaxa (cycleIncidence k)) ∧
    ∀ e, Flat (oppositeTaxa (removeEdge (cycleIncidence k) e)) := by
  have a := cycle_pairs large
  have b := cycle_simple large
  refine ⟨fun h => no_intervals large ((anchored_graph _ a b).mp h),?_⟩
  intro e
  have c : onlyPairs (removeEdge (cycleIncidence k) e) := fun i => a i.val
  have d : simpleRows (removeEdge (cycleIncidence k) e) := fun _ _ eq => Subtype.ext (b eq)
  exact (anchored_graph _ c d).mpr (path_intervals e)

end FlatRecognition
