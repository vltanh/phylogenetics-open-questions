module

public import QuotaConsensus.CostDefs
public import QuotaConsensus.Repair

@[expose] public section

open Finset
open scoped BigOperators Classical
noncomputable section

namespace QuotaConsensus

variable {α : Type*} [Fintype α] [DecidableEq α]
variable {F G T : System α} {add drop : SP α → ℝ}


omit [Fintype α] in
theorem missing_ordinary {d : SP α} (hd : d ∈ missing F) : d.2 = ∅ := by
  have h := mem_sdiff.mp hd
  obtain ⟨_, _, rfl⟩ := mem_image.mp ((mem_union.mp h.1).resolve_left h.2)
  rfl

omit [Fintype α] in
theorem mixed_ordinary {a : SP α} (ha : a ∈ F) (h : a.2 = ∅) : a ∈ mixed F T :=
  mem_union_right _ (mem_filter.mpr ⟨ha, Or.inl h⟩)

omit [Fintype α] in
theorem mixed_closed (sub : T ⊆ missing F) {a : SP α} (ha : a ∈ mixed F T)
    (ne : a.2 ≠ ∅) : stem a ∈ mixed F T := by
  rcases mem_union.mp ha with ht | h
  · exact (ne (missing_ordinary (sub ht))).elim
  rcases ((mem_filter.mp h).2.resolve_left ne) with hf | ht
  · exact mixed_ordinary hf rfl
  · exact mem_union_left _ ht

theorem mixed_valid (hc : Compatible (complete F)) (hp : Compatible (prune F))
    (sub : T ⊆ missing F) : Compatible (mixed F T) := by
  have inc : mixed F T ⊆ complete F := by
    intro a ha
    rcases mem_union.mp ha with ht | hf
    · exact (mem_sdiff.mp (sub ht)).1
    · exact complete_contains _ (mem_filter.mp hf).1
  exact ⟨fun a ha => hc.valid a (inc ha), mixed_ordinary (prune_subset _ hp.root) rfl,
    fun x => mixed_ordinary (prune_subset _ (hp.tips x)) rfl,
    fun _ => mixed_closed sub, fun _ ha _ hb => hc.pairs _ (inc ha) _ (inc hb),
    fun _ ha _ hb _ hc' => hc.triples _ (inc ha) _ (inc hb) _ (inc hc')⟩

omit [Fintype α] in
theorem mixed_additions (sub : T ⊆ missing F) : mixed F T \ F = T := by
  ext a
  rw [mem_sdiff, mixed, mem_union, mem_filter]
  exact ⟨fun h => h.1.resolve_right (fun f => h.2 f.1),
    fun ht => ⟨Or.inl ht, (mem_sdiff.mp (sub ht)).2⟩⟩

omit [Fintype α] in
theorem mixed_deletions (sub : T ⊆ missing F) {a : SP α} :
    a ∈ F \ mixed F T ↔ a ∈ F ∧ a.2 ≠ ∅ ∧ stem a ∈ missing F \ T := by
  constructor
  · intro h
    obtain ⟨hf, hn⟩ := mem_sdiff.mp h
    have h' : ¬(a.2 = ∅ ∨ stem a ∈ F ∨ stem a ∈ T) :=
      fun hh => hn (mem_union_right _ (mem_filter.mpr ⟨hf, hh⟩))
    push Not at h'
    have hcomp := complete_closed F a (complete_contains _ hf) h'.1.ne_empty
    exact ⟨hf, h'.1.ne_empty, mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hcomp, h'.2.1⟩, h'.2.2⟩⟩
  · rintro ⟨hf, ne, hmiss⟩
    obtain ⟨hm, ht⟩ := mem_sdiff.mp hmiss
    refine mem_sdiff.mpr ⟨hf, fun mem => ?_⟩
    rcases mem_union.mp mem with t | f
    · exact (mem_sdiff.mp (sub t)).2 hf
    · exact ht (((mem_filter.mp f).2.resolve_left ne).resolve_left (mem_sdiff.mp hm).2)

omit [Fintype α] in
theorem mixed_cost (sub : T ⊆ missing F) (add drop : SP α → ℝ) :
    cost F (mixed F T) add drop =
      ∑ d ∈ missing F, if d ∈ T then add d else dropCost F drop d := by
  have adds : ∑ a ∈ mixed F T \ F, add a =
      ∑ d ∈ missing F, if d ∈ T then add d else 0 := by
    rw [mixed_additions sub, ← sum_filter]
    exact congrArg (fun U => ∑ a ∈ U, add a) (by ext; simp; grind)
  have map : ∀ a ∈ F \ mixed F T, stem a ∈ missing F \ T :=
    fun _ ha => ((mixed_deletions sub).mp ha).2.2
  have drops : ∑ a ∈ F \ mixed F T, drop a =
      ∑ d ∈ missing F, if d ∈ T then 0 else dropCost F drop d := by
    rw [← sum_fiberwise_of_maps_to map drop]
    have filt : missing F \ T = (missing F).filter (fun d => d ∉ T) := by ext; simp
    calc
      _ = ∑ d ∈ missing F \ T, dropCost F drop d := by
        refine sum_congr rfl fun d hd => ?_
        have eq : (F \ mixed F T).filter (fun a => stem a = d) = groupOf F d := by
          ext a
          rw [mem_filter, mixed_deletions sub, groupOf, mem_filter]
          grind
        rw [eq]
        rfl
      _ = _ := by rw [filt, sum_filter]; simp
  rw [cost, adds, drops, ← sum_add_distrib]
  exact sum_congr rfl fun d _ => by split <;> simp

theorem project_deletions (hg : Compatible G) (F : System α) :
    F \ mixed F (missing F ∩ G) ⊆ F \ G := by
  intro a ha
  obtain ⟨hf, ne, hno⟩ := (mixed_deletions (F := F) inter_subset_left).mp ha
  exact mem_sdiff.mpr ⟨hf, fun h => (mem_sdiff.mp hno).2 (mem_inter.mpr
    ⟨(mem_sdiff.mp hno).1, hg.stems _ h ne⟩)⟩

omit [Fintype α] in
theorem project_additions (F G : System α) :
    mixed F (missing F ∩ G) \ F ⊆ G \ F := by
  rw [mixed_additions inter_subset_left]
  exact fun _ h => mem_sdiff.mpr
    ⟨(mem_inter.mp h).2, (mem_sdiff.mp (mem_inter.mp h).1).2⟩

theorem project_bound (hg : Compatible G) (F : System α) (ha : ∀ a, 0 ≤ add a)
    (hd : ∀ a, 0 ≤ drop a) :
    cost F (mixed F (missing F ∩ G)) add drop ≤ cost F G add drop :=
  add_le_add (sum_le_sum_of_subset_of_nonneg (project_additions F G) fun a _ _ => ha a)
    (sum_le_sum_of_subset_of_nonneg (project_deletions hg F) fun a _ _ => hd a)

omit [Fintype α] in
theorem choices_optimal (F : System α) (add drop : SP α → ℝ) :
    cheapest F (choices F add drop) add drop := by
  refine ⟨filter_subset _ _, ?_⟩
  intro d hd
  exact ⟨fun ht => (mem_filter.mp ht).2, fun hn =>
    le_of_not_ge fun le => hn (mem_filter.mpr ⟨hd, le⟩)⟩

omit [Fintype α] in
theorem mixed_price (sub : T ⊆ missing F) (add drop : SP α → ℝ) :
    price F add drop ≤ cost F (mixed F T) add drop ∧
      (price F add drop = cost F (mixed F T) add drop ↔ cheapest F T add drop) := by
  rw [mixed_cost sub, price]
  have le (d : SP α) (_ : d ∈ missing F) :
      min (add d) (dropCost F drop d) ≤ if d ∈ T then add d else dropCost F drop d := by
    split
    · exact min_le_left _ _
    · exact min_le_right _ _
  refine ⟨sum_le_sum le, ?_⟩
  rw [sum_eq_sum_iff_of_le le, cheapest, and_iff_right sub]
  refine forall_congr' fun d => forall_congr' fun _ => ?_
  by_cases h : d ∈ T <;> simp [h]


theorem best_mixed (hc : Compatible (complete F)) (hp : Compatible (prune F))
    (ha : ∀ a, 0 ≤ add a) (hd : ∀ a, 0 ≤ drop a) :
    Compatible (mixed F (choices F add drop)) ∧
    cost F (mixed F (choices F add drop)) add drop = price F add drop ∧
    ∀ G, Compatible G → price F add drop ≤ cost F G add drop := by
  have h := choices_optimal F add drop
  refine ⟨mixed_valid hc hp h.1, ((mixed_price h.1 add drop).2.mpr h).symm, ?_⟩
  intro G hg
  exact (mixed_price (T := missing F ∩ G) inter_subset_left add drop).1.trans
    (project_bound hg F ha hd)

omit [Fintype α] [DecidableEq α] in
theorem positive_sum_rigid {A B : System α} (sub : A ⊆ B) {f : SP α → ℝ}
    (pos : ∀ a, 0 < f a) (eq : ∑ a ∈ A, f a = ∑ a ∈ B, f a) : A = B := by
  apply Subset.antisymm sub
  by_contra hn
  have strict := sum_pos (s := B \ A) (f := f) (fun i _ => pos i) (sdiff_nonempty.mpr hn)
  linarith [sum_sdiff (f := f) sub]

theorem project_exact (hg : Compatible G) (ha : ∀ a, 0 < add a) (hd : ∀ a, 0 < drop a)
    (eq : cost F (mixed F (missing F ∩ G)) add drop = cost F G add drop) :
    G = mixed F (missing F ∩ G) := by
  have extra := project_additions F G
  have omitSet := project_deletions hg F
  have le := sum_le_sum_of_subset_of_nonneg extra fun a _ _ => (ha a).le
  have le' := sum_le_sum_of_subset_of_nonneg omitSet fun a _ _ => (hd a).le
  unfold cost at eq
  have eqAdd := positive_sum_rigid extra ha (by linarith)
  have eqDrop := positive_sum_rigid omitSet hd (by linarith)
  ext a
  by_cases hf : a ∈ F
  · have hx := Finset.ext_iff.mp eqDrop a
    apply not_iff_not.mp
    simpa [hf] using hx.symm
  · have hx := Finset.ext_iff.mp eqAdd a
    simpa [hf] using hx.symm

theorem optimal_iff (hc : Compatible (complete F)) (hp : Compatible (prune F))
    (ha : ∀ a, 0 < add a) (hd : ∀ a, 0 < drop a) (G : System α) :
    (Compatible G ∧ ∀ K, Compatible K → cost F G add drop ≤ cost F K add drop) ↔
      ∃ T, cheapest F T add drop ∧ G = mixed F T := by
  obtain ⟨hb, best, bound⟩ := best_mixed hc hp (fun a => (ha a).le) (fun a => (hd a).le)
  constructor
  · rintro ⟨hg, minG⟩
    have h1 := minG _ hb
    rw [best] at h1
    have h2 := project_bound hg F (fun a => (ha a).le) (fun a => (hd a).le)
    have h3 := mixed_price (F := F) (T := missing F ∩ G) inter_subset_left add drop
    refine ⟨missing F ∩ G, h3.2.mp (le_antisymm h3.1 (h2.trans h1)), ?_⟩
    exact project_exact hg ha hd (le_antisymm h2 (h1.trans h3.1))
  · rintro ⟨T, opt, rfl⟩
    refine ⟨mixed_valid hc hp opt.1, ?_⟩
    rw [← (mixed_price opt.1 add drop).2.mpr opt]
    exact bound

end QuotaConsensus
