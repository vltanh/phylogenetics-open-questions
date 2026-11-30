module

public import PLRDiameter.Defs
public import Lean.Elab.Tactic.Omega

@[expose] public section

namespace PLRDiameter

theorem list_sum_map_le {A : Type} (xs : List A) (f g : A → Nat)
    (h : ∀ x ∈ xs, f x ≤ g x) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      exact Nat.add_le_add (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

theorem list_sum_map_add {A : Type} (xs : List A) (f g : A → Nat) :
    (xs.map fun x => f x + g x).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem list_sum_flatMap {A B : Type} (xs : List A) (f : A → List B) (g : B → Nat) :
    ((xs.flatMap f).map g).sum = (xs.map fun x => ((f x).map g).sum).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih]

theorem list_filter_flatMap_length {A B : Type} (xs : List A)
    (f : A → List B) (p : B → Bool) :
    ((xs.flatMap f).filter p).length =
      (xs.map fun x => ((f x).filter p).length).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih]

theorem list_sum_sub_one_le {A : Type} (xs : List A) (n : A → Nat) :
    (xs.map fun x => n x - 1).sum ≤ (xs.map n).sum - 1 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      omega

theorem list_sum_sub_one_add_length {A : Type} (xs : List A) (n : A → Nat)
    (h : ∀ x ∈ xs, 0 < n x) :
    (xs.map fun x => n x - 1).sum + xs.length = (xs.map n).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      have hx := h x (by simp)
      have ht := ih (fun y hy => h y (by simp [hy]))
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega

namespace GeneTree

variable {G : Type}

/-- Ordinary strong structural induction over every child. -/
theorem induct {P : GeneTree G → Prop}
    (leaf : ∀ g, P (.leaf g))
    (node : ∀ p e ts, (∀ t ∈ ts, P t) → P (.node p e ts)) :
    ∀ t, P t := by
  intro t
  apply GeneTree.rec (motive_1 := P) (motive_2 := fun ts => ∀ t ∈ ts, P t)
    leaf node (t := t)
  · simp
  · intro t ts ht hts u hu
    rcases List.mem_cons.mp hu with h | h
    · simpa [h] using ht
    · exact hts u h

theorem reconciled_branching {S : Finset Path} {σ : G → Path} {t : GeneTree G}
    (h : t.Reconciled S σ) : t.Branching := by
  induction t using GeneTree.induct with
  | leaf g => simp [Branching]
  | node p e ts ih =>
      simp only [Reconciled] at h
      simp only [Branching]
      exact ⟨h.1, fun u hu => ih u hu (h.2.1 u hu)⟩

theorem leaves_nonempty {t : GeneTree G} (h : t.Branching) : t.leaves ≠ [] := by
  induction t using GeneTree.induct with
  | leaf g => simp [leaves]
  | node p e ts ih =>
      simp only [Branching] at h
      obtain ⟨u, hu⟩ : ∃ u, u ∈ ts := List.exists_mem_of_ne_nil ts (by
        intro he; have hl := h.1; simp [he] at hl)
      have hn := ih u hu (h.2 u hu)
      obtain ⟨g, hg⟩ := List.exists_mem_of_ne_nil u.leaves hn
      intro he
      have : g ∈ (GeneTree.node p e ts).leaves := by
        simpa only [leaves] using List.mem_flatMap.mpr ⟨u, hu, hg⟩
      simpa [he] using this

theorem containedCount_leaf (p : G → Bool) (g : G) :
    containedCount p (.leaf g) = 0 := by simp [containedCount, internals]

theorem containedCount_node (p : G → Bool) (q : Path) (e : Event)
    (ts : List (GeneTree G)) :
    containedCount p (.node q e ts) =
      (if ((GeneTree.node q e ts).leaves.all p) then 1 else 0) +
      (ts.map (containedCount p)).sum := by
  simp only [containedCount, internals, List.filter_cons]
  split <;> simp_all [list_filter_flatMap_length, Nat.add_comm] <;> rfl

theorem all_marked_positive {t : GeneTree G} (h : t.Branching) (p : G → Bool)
    (hp : t.leaves.all p = true) : 0 < (t.leaves.filter p).length := by
  have he : t.leaves.filter p = t.leaves := List.filter_eq_self.mpr (by
    simpa only [List.all_eq_true] using hp)
  rw [he]
  exact List.length_pos_iff.mpr (leaves_nonempty h)

/-- Capacity bound for every subset of the gene leaves, including an empty
subset. No binary assumption is made on the gene tree. -/
theorem containedCount_le {t : GeneTree G} (h : t.Branching) (p : G → Bool) :
    containedCount p t ≤ (t.leaves.filter p).length - 1 := by
  induction t using GeneTree.induct with
  | leaf g => simp [containedCount, internals]
  | node q e ts ih =>
      simp only [Branching] at h
      rw [containedCount_node]
      have hchildren : (ts.map (containedCount p)).sum ≤
          (ts.map fun u => (u.leaves.filter p).length - 1).sum :=
        list_sum_map_le ts _ _ fun u hu => ih u hu (h.2 u hu)
      have hcount : ((GeneTree.node q e ts).leaves.filter p).length =
          (ts.map fun u => (u.leaves.filter p).length).sum := by
        simpa only [leaves] using list_filter_flatMap_length ts leaves p
      rw [hcount]
      split
      · rename_i hall
        have hp : ∀ u ∈ ts, 0 < (u.leaves.filter p).length := by
          intro u hu
          apply all_marked_positive (h.2 u hu) p
          rw [List.all_eq_true] at hall ⊢
          intro g hg
          exact hall g (by simpa only [leaves] using List.mem_flatMap.mpr ⟨u, hu, hg⟩)
        have hs := list_sum_sub_one_add_length ts
          (fun u => (u.leaves.filter p).length) hp
        have hl := h.1
        omega
      · have hs := list_sum_sub_one_le ts (fun u => (u.leaves.filter p).length)
        omega

theorem internal_count_le {t : GeneTree G} (h : t.Branching) :
    t.internals.length ≤ t.leaves.length - 1 := by
  have hall (u : GeneTree G) : u.leaves.all (fun _ => true) = true := by
    simp only [List.all_eq_true]; intro g hg; trivial
  simpa [containedCount, hall] using containedCount_le h (fun _ => true)

theorem clade_capacity {t : GeneTree G} (h : t.Branching) (σ : G → Path) (p : Path) :
    containedCount (fun g => decide (p.IsPrefix (σ g))) t ≤ capacity σ t.leaves p := by
  exact containedCount_le h _

end GeneTree

end PLRDiameter
