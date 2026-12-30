module

public import SparseBirooted.BalanceDefs
public import SparseBirooted.Cost

@[expose] public section

namespace SparseBirooted

variable {α β : Type}

theorem tagged_use (q : Quartet α) (v : α) :
    (q.map (Sum.inl : α → α ⊕ β)).Uses (.inl v) ↔ q.Uses v := by
  simp [Quartet.Uses, Quartet.map]

theorem tag_injective {q r : Quartet α}
    (h : q.map (Sum.inl : α → α ⊕ β) = r.map Sum.inl) : q = r := by
  cases q
  cases r
  simpa [Quartet.map] using h

/-- `lem:restrict` Tagging preserves and reflects consistency. -/
theorem tag_equivalence (L : List α) (Q : List (Quartet α)) (x : α) (hx : x ∈ L) :
    Consistent (L.map (Sum.inl : α → α ⊕ β)) (Q.map (Quartet.map Sum.inl)) ↔ Consistent L Q := by
  constructor
  · rintro ⟨T,hu,hl,hd⟩
    have hm : optMem (erase T) x := (mem_erase ..).mpr ((hl _).mpr (List.mem_map_of_mem hx))
    cases h : erase T with
    | none => simp [h,optMem] at hm
    | some U =>
      refine ⟨U, by simpa [h,optUnique] using unique_erase T hu, ?_, ?_⟩
      · intro a
        simpa [h,optMem,hl] using mem_erase T a
      · intro t ht
        obtain ⟨V,he,hv⟩ := displays_erase T t (hd _ (List.mem_map_of_mem ht))
        rw [h] at he
        rw [Option.some.inj he]
        exact hv
  · rintro ⟨T,hu,hl,hd⟩
    refine ⟨T.map Sum.inl,(unique_map_inl ..).mpr hu,?_,?_⟩
    · intro w; cases w <;> simp [hl]
    · intro t ht
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ht
      exact (displays_map_inl ..).mpr (hd q hq)

/-- `lem:restrict` Tagging preserves active coverage. -/
theorem tag_active (L : List α) (Q : List (Quartet α)) (x y : α)
    (g : Active L Q x y) :
    Active (L.map (Sum.inl : α → α ⊕ β)) (Q.map (Quartet.map Sum.inl)) (.inl x) (.inl y) := by
  refine ⟨by simp [g.distinct],List.Nodup.map_on
    (fun _ _ _ _ he => Sum.inl.inj he) g.nodup,List.mem_map_of_mem g.first,
    List.mem_map_of_mem g.second,?_,?_,?_,?_⟩
  · intro t ht
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ht
    simpa [Quartet.map, Quartet.Valid] using g.valid q hq
  · intro t ht v hv
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ht
    cases v with
    | inl a => exact List.mem_map_of_mem (g.listed q hq a ((tagged_use ..).mp hv))
    | inr a => simp [Quartet.Uses, Quartet.map] at hv
  · intro t ht
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ht
    simpa only [tagged_use] using g.covered q hq
  · intro a ha
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ha
    obtain ⟨t,ht,hu⟩ := g.used v hv
    exact ⟨t.map Sum.inl,List.mem_map_of_mem ht,(tagged_use ..).mpr hu⟩

private theorem fan_valid (w : α) (i : Nat) (b : Bool) : (fan w i b).Valid := by
  simp [fan, tip, Quartet.Valid]

private theorem fresh_use {L : List (Expanded α)} {Q : List (Quartet (Expanded α))}
    {x y : α} (g : Active L Q (.inl x) (.inl y)) {i : Nat} {b : Bool}
    (h : ∀ j, tip i b j ∉ L) (j : Fin 3) : ∀ q ∈ Q, ¬ q.Uses (tip i b j) :=
  fun q hq hv => h j (g.listed q hq _ hv)

private theorem fan_active (L : List (Expanded α)) (Q : List (Quartet (Expanded α)))
    (x y w : α) (g : Active L Q (.inl x) (.inl y)) (hw : w = x ∨ w = y)
    (i : Nat) (b : Bool) (h : ∀ j, tip i b j ∉ L) :
    Active (fanLabels L i b) (fan w i b :: Q) (.inl x) (.inl y) := by
  have hwL : Sum.inl w ∈ L := hw.elim (fun he => he.symm ▸ g.first) (fun he => he.symm ▸ g.second)
  refine ⟨g.distinct,?_,?_,?_,?_,?_,?_,?_⟩
  · simp only [fanLabels,List.nodup_cons,List.mem_cons]
    simp [h,g.nodup,show tip (α := α) i b 0 ≠ tip i b 1 by simp [tip],
      show tip (α := α) i b 0 ≠ tip i b 2 by simp [tip],
      show tip (α := α) i b 1 ≠ tip i b 2 by simp [tip]]
  · simp [fanLabels,g.first]
  · simp [fanLabels,g.second]
  · intro q hq
    rcases List.mem_cons.mp hq with rfl|hq
    · exact fan_valid w i b
    · exact g.valid q hq
  · intro q hq v hv
    rcases List.mem_cons.mp hq with rfl|hq
    · rcases hv with rfl|rfl|rfl|rfl <;> simp [fanLabels,fan,hwL]
    · have hm := g.listed q hq v hv
      simp [fanLabels,hm]
  · intro q hq
    rcases List.mem_cons.mp hq with rfl|hq
    · rcases hw with rfl|rfl <;> simp [Quartet.Uses, fan]
    · exact g.covered q hq
  · intro v hv
    simp only [fanLabels,List.mem_cons] at hv
    rcases hv with rfl|rfl|rfl|hv
    · exact ⟨_, List.mem_cons_self, .inr (.inl rfl)⟩
    · exact ⟨_, List.mem_cons_self, .inr (.inr (.inl rfl))⟩
    · exact ⟨_, List.mem_cons_self, .inr (.inr (.inr rfl))⟩
    · obtain ⟨q,hq,ht⟩ := g.used v hv
      exact ⟨q,List.mem_cons_of_mem _ hq,ht⟩

private theorem fan_nodup {L : List (Expanded α)} {Q : List (Quartet (Expanded α))}
    {x y : α} (g : Active L Q (.inl x) (.inl y)) (w : α)
    (i : Nat) (b : Bool) (h : ∀ j, tip i b j ∉ L) (hQ : Q.Nodup) :
    (fan w i b :: Q).Nodup :=
  List.nodup_cons.mpr ⟨fun hh => fresh_use g h 0 _ hh (.inr (.inl rfl)), hQ⟩

private theorem fan_equiv [DecidableEq α] (L : List (Expanded α)) (Q : List (Quartet (Expanded α)))
    (x y w : α) (g : Active L Q (.inl x) (.inl y)) (hw : w = x ∨ w = y)
    (i : Nat) (b : Bool) (h : ∀ j, tip i b j ∉ L) :
    Consistent (fanLabels L i b) (fan w i b :: Q) ↔ Consistent L Q := by
  have gg := fan_active L Q x y w g hw i b h
  rw [private_quartet _ Q _ (fan_valid w i b) (gg.listed _ List.mem_cons_self)
    (tip i b 0) (.inr (.inl rfl)) (fresh_use g h 0)]
  let p := fun v => decide (v ∈ L)
  have e : (fanLabels L i b).filter p = L := by
    have hl : L.filter p = L := List.filter_eq_self.mpr (fun _ hv => decide_eq_true hv)
    unfold p at *
    simp [fanLabels,h,hl]
  rw [ignore_unused _ Q p _ gg.first (decide_eq_true g.first)
      (fun q hq v hv => decide_eq_true (g.listed q hq v hv)), e]

private theorem tip_in (L : List α) (i p : Nat) (b : Bool) (j : Fin 3) :
    tip i b j ∈ balancedTaxa L p ↔ i < p := by
  induction p with
  | zero => simp [tip,balancedTaxa]
  | succ p ih =>
    simp only [balancedTaxa, fanLabels, List.mem_cons, ih]
    have hj : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hj with rfl|rfl|rfl <;> cases b <;> simp [tip] <;> omega

private theorem fresh_first (L : List α) (p : Nat) (j : Fin 3) :
    tip p false j ∉ balancedTaxa L p := by simp [tip_in]

private theorem fresh_second (L : List α) (p : Nat) (j : Fin 3) :
    tip p true j ∉ fanLabels (balancedTaxa L p) p false := by
  simp only [fanLabels, List.mem_cons, tip_in]
  simp [tip]

/-- `thm:balanced` Balanced expansion preserves active coverage. -/
theorem balanced_active (L : List α) (Q : List (Quartet α)) (x y : α)
    (g : Active L Q x y) (p : Nat) :
    Active (balancedTaxa L p) (balancedInput Q x y p) (.inl x) (.inl y) := by
  induction p with
  | zero => exact tag_active L Q x y g
  | succ p ih =>
    have hh := fan_active _ _ x y x ih (.inl rfl) p false (fresh_first L p)
    exact fan_active _ _ x y y hh (.inr rfl) p true (fresh_second L p)

/-- `thm:balanced` Balanced expansion preserves distinct records. -/
theorem balanced_nodup (L : List α) (Q : List (Quartet α)) (x y : α)
    (g : Active L Q x y) (hQ : Q.Nodup) (p : Nat) : (balancedInput Q x y p).Nodup := by
  induction p with
  | zero => exact List.Nodup.map_on (fun _ _ _ _ he => tag_injective he) hQ
  | succ p ih =>
    have h := balanced_active L Q x y g p
    have hh := fan_active _ _ x y x h (.inl rfl) p false (fresh_first L p)
    exact fan_nodup hh y p true (fresh_second L p) (fan_nodup h x p false (fresh_first L p) ih)

/-- `thm:balanced` Balanced expansion preserves and reflects compatibility. -/
theorem balanced_equivalence [DecidableEq α] (L : List α) (Q : List (Quartet α)) (x y : α)
    (g : Active L Q x y) (p : Nat) :
    Consistent (balancedTaxa L p) (balancedInput Q x y p) ↔ Consistent L Q := by
  induction p with
  | zero => exact tag_equivalence L Q x g.first
  | succ p ih =>
    have h := balanced_active L Q x y g p
    have hh := fan_active _ _ x y x h (.inl rfl) p false (fresh_first L p)
    exact (fan_equiv _ _ x y y hh (.inr rfl) p true (fresh_second L p)).trans
      ((fan_equiv _ _ x y x h (.inl rfl) p false (fresh_first L p)).trans ih)

/-- `thm:balanced` Balanced expansion preserves the one-reference condition. -/
theorem balanced_single (Q : List (Quartet α)) (x y : α) (hxy : x ≠ y)
    (h : singleCover Q x y) (p : Nat) :
    singleCover (balancedInput Q x y p) (.inl x) (.inl y) := by
  induction p with
  | zero =>
    intro t ht
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ht
    simpa only [tagged_use] using h q hq
  | succ p ih =>
    intro q hq
    simp only [balancedInput,List.mem_cons] at hq
    rcases hq with rfl|rfl|h
    · simp [fan, tip, Quartet.Uses,hxy]
    · simp [fan, tip, Quartet.Uses,hxy.symm]
    · exact ih _ h

end SparseBirooted
