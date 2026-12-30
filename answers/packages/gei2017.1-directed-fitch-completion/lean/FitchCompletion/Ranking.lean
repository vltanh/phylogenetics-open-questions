module

public import FitchCompletion.DeletionDefs
public import FitchCompletion.Trees

@[expose] public section

namespace FitchCompletion

open Finset
variable {n : ℕ} {G : Matrix n} {x y : Vertex n}

/-- `lem:mark` Nonarcs form a transitive relation. -/
theorem missing_trans {V : Type} {H : Digraph V} (h : Fitch H) {a b c : V}
    (u : ¬H a b) (v : ¬H b c) : ¬H a c := by
  obtain ⟨T,f⟩ := h
  intro edge
  obtain ⟨_,p,hp,pc,no⟩ := (f _ _).mp edge
  by_cases pb : p <+: T.path b
  · exact u ((f _ _).mpr ⟨fun eq => no (eq ▸ pb),p,hp,pb,no⟩)
  · exact v ((f _ _).mpr ⟨fun eq => pb (eq ▸ pc),p,hp,pc,pb⟩)

theorem rank_layout (r : Fin n → ℕ) :
    ∃ p : Layout n, ∀ i j, r i < r j → (p i).val < (p j).val := by
  let code (i : Fin n) := r i * n + i.val
  have step (i j : Fin n) (h : r i < r j) : code i < code j := by
    have m := Nat.mul_le_mul_right n h
    rw [Nat.succ_mul] at m
    unfold code
    omega
  have inj : Function.Injective code := by
    intro i j e
    rcases lt_trichotomy (r i) (r j) with h|h|h
    · exact False.elim ((step i j h).ne e)
    · unfold code at e
      rw [h] at e
      exact Fin.ext (Nat.add_left_cancel e)
    · exact False.elim ((step j i h).ne e.symm)
  let before (i : Fin n) := univ.filter fun j => code j < code i
  have le (i : Fin n) : (before i).card < n := by
    have sub : before i ⊂ univ :=
      ⟨subset_univ _,fun h => by simpa [before] using h (mem_univ i)⟩
    simpa using card_lt_card sub
  let f (i : Fin n) : Fin n := ⟨(before i).card,le i⟩
  have strict (i j : Fin n) (d : code i < code j) : f i < f j := by
    change (before i).card < (before j).card
    apply card_lt_card
    constructor
    · intro z hz
      exact mem_filter.mpr ⟨mem_univ _,lt_trans (mem_filter.mp hz).2 d⟩
    · intro bad
      have m : i ∈ before j := mem_filter.mpr ⟨mem_univ _,d⟩
      exact (lt_irrefl (code i)) (mem_filter.mp (bad m)).2
  have fi : Function.Injective f := by
    intro i j e
    rcases lt_trichotomy (code i) (code j) with h|h|h
    · exact False.elim ((strict i j h).ne e)
    · exact inj h
    · exact False.elim ((strict j i h).ne e.symm)
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨fi,rfl⟩),
    fun i j h => strict i j (step i j h)⟩

/-- `lem:input` The deletion instance is a loopless semicomplete digraph. -/
theorem input_structure (G : Matrix n) :
    (∀ x, ¬ deletionInput G x x) ∧ Semicomplete (deletionInput G) := by
  constructor
  · rintro (x|a) <;> simp [deletionInput]
  · rintro (x|a) (y|b) ne
    · exact .inl (fun e => ne (congrArg Sum.inl e))
    · exact .inl ne
    · exact .inr (Ne.symm ne)
    · exact .inl ne

/-- `lem:dominance` The retained original arcs respect a permutation. -/
theorem original_order {H : Digraph (Vertex n)} (ok : Fitch H)
    (sub : Included H (deletionInput G)) :
    ∃ p : Layout n, ∀ i j, H (.inl i) (.inl j) → (p i).val < (p j).val := by
  obtain ⟨T,f⟩ := ok
  let a : Vertex n := .inr (.inl ())
  obtain ⟨r,hr⟩ := anchor_rank T a
  have miss (i : Fin n) : ¬T.arc a (.inl i) :=
    fun h => sub _ _ ((f _ _).mpr h)
  obtain ⟨p,hp⟩ := rank_layout (fun i : Fin n => r (.inl i))
  exact ⟨p,fun i j e => hp i j
    (hr _ _ (by simp [a]) (by simp [a]) (miss i) (miss j) ((f _ _).mp e))⟩

theorem pair_level (G : Matrix n) (p : Layout n) (i j : Fin n) :
    level G p (.inr (.inr (i,j))) =
      if G i j then max (p i).val (p j).val else (p i).val := by
  simp only [level,increment]
  split <;> omega

/-- `lem:input` Every layout retains only input arcs. -/
theorem fit_sub (G : Matrix n) (p : Layout n) :
    Included (fit G p) (deletionInput G) := by
  rintro x (j|a) arc
  · change level G p x < (p j).val at arc
    rcases x with i|(_|⟨u,v⟩)
    · exact fun e => by subst i;exact (lt_irrefl _) arc
    · exact False.elim ((not_lt_of_ge (Nat.le_of_lt (p j).isLt)) arc)
    · rw [pair_level] at arc
      change j ≠ u ∧ (G u v = true → j ≠ v)
      constructor
      · intro e
        subst j
        split at arc <;> omega
      · intro h e
        subst j
        rw [ite_eq_left h] at arc
        omega
  · exact arc

/-- `lem:dominance` Every feasible output is contained in the graph of a layout. -/
theorem fit_dominates {H : Digraph (Vertex n)} (ok : Fitch H)
    (sub : Included H (deletionInput G)) :
    ∃ p : Layout n, Included H (fit G p) := by
  obtain ⟨p,hp⟩ := original_order ok sub
  refine ⟨p,?_⟩
  rintro x (j|a) arc
  · have forced (i : Fin n) (absent : ¬ deletionInput G x (.inl i)) :
        (p i).val < (p j).val := by
      apply hp
      by_contra bad
      exact missing_trans ok (fun v => absent (sub _ _ v)) bad arc
    change level G p x < (p j).val
    rcases x with i|(_|⟨u,v⟩)
    · exact hp _ _ arc
    · exact False.elim (sub _ _ arc)
    · have u₁ := forced u (by simp [deletionInput])
      rw [pair_level]
      split
      · rename_i h
        exact max_lt u₁ (forced v (by simp [deletionInput,h]))
      · exact u₁
  · exact sub _ _ arc

end FitchCompletion
