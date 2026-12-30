module

public import LoanCriteria.GridDefs

@[expose] public section

namespace LoanCriteria

open scoped Classical

@[simp] lemma mem_starts {V S : Type*} [Fintype V] {G : Genetic V} {q : V → V}
    {c : V → S} {x : V} :
    x ∈ starts G q c ↔ x = G.root ∨ c (q x) ≠ c x := by
  simp [starts]

@[simp] lemma mem_transmissions {V S : Type*} [Fintype V] {G : Genetic V} {q : V → V}
    {c : V → S} {x : V} :
    x ∈ transmissions G q c ↔ q x ≠ G.parent x ∧ c (q x) = c x := by
  simp [transmissions]

theorem history_normalization {V S : Type*} [Fintype V] (G : Genetic V) (q : V → V)
    (c : V → S) (hq : ConvexHistory G q c) :
    ConvexHistory G (normalize G q c) c ∧
      ∀ x, normalize G q c x ≠ G.parent x ↔ x ∈ transmissions G q c := by
  obtain ⟨⟨hr,phase,hd⟩,hi⟩ := hq
  have use (x) : normalize G q c x ≠ G.parent x ↔ x ∈ transmissions G q c := by
    rw [mem_transmissions]
    unfold normalize
    split <;> simp_all only [and_true, and_false, ne_eq, not_true_eq_false]
  refine ⟨⟨⟨by simp [normalize,hr], phase, ?_⟩, hi.mono ?_⟩, use⟩
  · intro x hx
    obtain ⟨hne,he⟩ := mem_transmissions.mp ((use x).mp hx)
    rw [normalize, ite_eq_left he]
    exact hd x hne
  · intro x hx
    simp only [Finset.mem_coe, mem_starts] at *
    rcases hx with hx | hx
    · exact .inl hx
    · exact .inr fun h => hx (by rw [normalize,ite_eq_left h,h])

theorem genetic_lower_bound {V S : Type*} [Fintype V] [Fintype S] (G : Genetic V)
    (q : V → V) (c : V → S) (hq : ConvexHistory G q c) :
    (starts G G.parent c).card ≤ Fintype.card S + (transmissions G q c).card := by
  have sub : starts G G.parent c ⊆ starts G q c ∪ transmissions G q c := by
    intro x hx
    simp only [mem_starts, Finset.mem_union, mem_transmissions] at *
    rcases hx with hr | hc
    · exact .inl (.inl hr)
    by_cases he : c (q x) = c x
    · exact .inr ⟨fun h => hc (h ▸ he), he⟩
    · exact .inl (.inr he)
  have b : (starts G q c).card ≤ Fintype.card S := by
    rw [← Finset.card_univ]
    exact Finset.card_le_card_of_injOn c (by simp) hq.2
  exact (Finset.card_le_card sub).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_right b _))

theorem optimum_exists {V S : Type*} [Fintype V] [Fintype S] (G : Genetic V)
    (h : ℕ) (tip : V → S) : ∃ c, OptimalColor G h tip c := by
  let A := Finset.univ.filter fun c => Extension G h tip c
  have ha : A.Nonempty := ⟨tip, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ => rfl⟩⟩
  obtain ⟨c,hc,best⟩ := A.exists_min_image (geneticKey G) ha
  exact ⟨c,(Finset.mem_filter.mp hc).2,fun d hd => best d (by simp [A,hd])⟩

theorem optimal_continues {V S : Type*} [Fintype V] (G : Genetic V) (h : ℕ)
    (grid : Grid G h) (tip c : V → S) (best : OptimalColor G h tip c) :
    Continues G h c := by
  intro x hx
  by_contra bad
  obtain ⟨y,hy,py⟩ := grid.grows x hx
  have dy : G.date y = G.date x + 1 := by rw [grid.step y hy,py]
  have yx : y ≠ x := by intro he; rw [he] at dy; omega
  let d : V → S := Function.update c x (c y)
  have dx : d x = c y := by simp [d]
  have du (u) (hu : u ≠ x) : d u = c u := Function.update_of_ne hu _ _
  have ed : Extension G h tip d := by
    intro u hu
    rw [du u (by intro e; rw [e] at hu; omega),best.1 u hu]
  have before (u) (hu : u ≠ G.root) (pu : G.parent u = x) : c x ≠ c u := by
    intro he
    exact bad ⟨u,pu,by rw [grid.step u hu,pu],he.symm⟩
  let A := starts G G.parent c
  let B := starts G G.parent d
  have ya : y ∈ A := mem_starts.mpr (.inr (by rw [py]; exact before y hy py))
  have yb : y ∉ B := by simp [B,hy,py,dx,du y yx]
  have sub : B ⊆ insert x (A.erase y) := by
    intro u hu
    by_cases ux : u = x
    · exact Finset.mem_insert.mpr (.inl ux)
    refine Finset.mem_insert.mpr (.inr (Finset.mem_erase.mpr ⟨?_,?_⟩))
    · intro e
      exact yb (e ▸ hu)
    by_cases ur : u = G.root
    · exact mem_starts.mpr (.inl ur)
    have hne := (mem_starts.mp hu).resolve_left ur
    refine mem_starts.mpr (.inr ?_)
    by_cases pu : G.parent u = x
    · rw [pu]
      exact before u ur pu
    rwa [du _ pu, du u ux] at hne
  have count := (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)
  have ca := Finset.card_erase_add_one ya
  have wt : ∑ z ∈ B, G.date z ≤ G.date x + ∑ z ∈ A.erase y, G.date z := by
    refine (Finset.sum_le_sum_of_subset sub).trans ?_
    by_cases hxe : x ∈ A.erase y
    · rw [Finset.insert_eq_of_mem hxe]
      exact Nat.le_add_left _ _
    · rw [Finset.sum_insert hxe]
  have wa := Finset.sum_erase_add A G.date ya
  have cmp := Prod.Lex.le_iff.mp (best.2 d ed)
  change A.card < B.card ∨ A.card = B.card ∧ ∑ z ∈ A, G.date z ≤ ∑ z ∈ B, G.date z at cmp
  omega

end LoanCriteria
