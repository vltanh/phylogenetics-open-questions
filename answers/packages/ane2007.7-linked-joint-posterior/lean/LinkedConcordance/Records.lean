module

public import LinkedConcordance.ForestDefs
public import LinkedConcordance.Process

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace LinkedConcordance


variable {n m p : ℕ}

/-- `prop:trees` Singleton carriers give leaf forests. -/
theorem start_records (label : Samples n → Fin p) (m : ℕ) :
    (start label m).traces := by
  intro l
  refine ⟨fun i => {i}, Forest.leaves, ?_⟩
  intro b hb i hi
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hb
  exact congrArg (fun j => ({j} : Finset (Samples n))) (Finset.mem_singleton.mp hi)

/-- `prop:trees` Population relabelling preserves forest records. -/
theorem boundary_records (u : World n m p) (ht : u.val.traces) (φ : Fin p → Fin p) :
    (u.val.relabel φ).traces := by
  intro l
  obtain ⟨D, hh, hm⟩ := ht l
  refine ⟨D, hh, fun b hb i hi => ?_⟩
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
  exact hm a ha i hi

/-- `prop:trees` A legal jump joins distinct marginal blocks or leaves the local forest unchanged. -/
theorem event_records (u : World n m p) (ht : u.val.traces)
    (a : Event n m p) (ha : allowed u a) :
    (nextState u.val a).traces := by
  intro l
  obtain ⟨D, hh, hm⟩ := ht l
  cases a with
  | cross b d =>
    refine ⟨D, hh, fun x hx i hi => ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | h
    · by_cases h : l < d
      · simp only [Chromosome.left, h, ite_true] at hi ⊢
        exact hm b ha.1 i hi
      · simp [Chromosome.left, h] at hi
    rcases Finset.mem_insert.mp h with rfl | h
    · by_cases h : d ≤ l
      · simp only [Chromosome.right, h, ite_true] at hi ⊢
        exact hm b ha.1 i hi
      · simp [Chromosome.right, h] at hi
    exact hm x (Finset.mem_of_mem_erase h) i hi
  | coal b c =>
    obtain ⟨hb, hc, hne⟩ := ha
    let A := b.descendants l
    let B := c.descendants l
    by_cases both : A.Nonempty ∧ B.Nonempty
    · have hd : Disjoint A B := Finset.disjoint_left.mpr fun i h h' =>
        hne ((u.property.2 l i).unique ⟨hb,h⟩ ⟨hc,h'⟩)
      have h' := Forest.join hh both.1 both.2 hd (hm b hb) (hm c hc)
      have he : (nextState u.val (.coal b c)).recorded l = note (u.val.recorded l) (A ∪ B) := by
        simp [nextState, State.merge, Chromosome.join, note, A, B,
          show (b.descendants l).Nonempty from both.1, show (c.descendants l).Nonempty from both.2]
      rw [he]
      refine ⟨_, h', fun x hx i hi => ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | h
      · exact ite_eq_left hi
      · have hx' := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h)
        have hnot : i ∉ A ∪ B := by
          intro hin
          rcases Finset.mem_union.mp hin with hi' | hi'
          · exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase h)).1
              ((u.property.2 l i).unique ⟨hx',hi⟩ ⟨hb,hi'⟩)
          · exact (Finset.mem_erase.mp h).1 ((u.property.2 l i).unique ⟨hx',hi⟩ ⟨hc,hi'⟩)
        rw [fuse, ite_eq_right hnot]
        exact hm x hx' i hi
    · have he : (nextState u.val (.coal b c)).recorded l = u.val.recorded l := by
        exact ite_eq_right (fun h => both ⟨h.1,h.2.1⟩)
      rw [he]
      refine ⟨D, hh, fun x hx i hi => ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | h
      · rcases Finset.mem_union.mp hi with hi' | hi'
        · have hB : B = ∅ := Finset.not_nonempty_iff_eq_empty.mp
            (fun h => both ⟨⟨i,hi'⟩,h⟩)
          change D i = A ∪ B
          rw [hB, Finset.union_empty]
          exact hm b hb i hi'
        · have hA : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp
            (fun h => both ⟨h,⟨i,hi'⟩⟩)
          change D i = A ∪ B
          rw [hA, Finset.empty_union]
          exact hm c hc i hi'
      · exact hm x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h)) i hi

/-- `prop:trees` A single surviving chromosome completes every local tree. -/
theorem terminal_tree (u : World n m p) (ht : u.val.traces) (he : terminal u)
    (l : Loci m) : LocalTree (u.val.recorded l) := by
  obtain ⟨D, hh, hm⟩ := ht l
  have h : D = fun _ => Finset.univ := by
    funext i
    obtain ⟨b, hb, hi⟩ := (u.property.2 l i).exists
    exact (hm b hb i hi).trans (terminal_all u he hb l)
  rw [h] at hh
  exact hh

end LinkedConcordance
