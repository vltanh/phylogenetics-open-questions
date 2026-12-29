module

public import TripletMax.Costs
public import TripletMax.Main

@[expose] public section

namespace TripletMax

open Finset
variable {A B X : Clade} {t : Tree}

theorem gene_on (q : Triple) (r : Resolution) : On q.labels (gene q r) := by
  have ab := ne_of_lt q.hab
  have bc := ne_of_lt q.hbc
  have ac := ne_of_lt (lt_trans q.hab q.hbc)
  cases r <;> simp [On, WellFormed, gene, leaves, cherryFirst, cherrySecond, outgroup,
    Triple.labels, ab, bc, ac, Ne.symm ab, Ne.symm ac, Ne.symm bc]
  all_goals ext i; simp [or_comm, or_left_comm]

theorem gene_dup (t : Tree) (q : Triple) (r : Resolution) :
    duplications t (gene q r) = dup t q r := by
  have ch : ({cherryFirst q r} : Clade) ∪ {cherrySecond q r} = cherry q r := by
    cases r <;> simp [cherryFirst, cherrySecond, cherry]
  have whole : cherry q r ∪ {outgroup q r} = q.labels := by
    rw [← ch]
    exact (gene_on q r).2
  simp [duplications, gene, leaves, nodeDup, dup, ch, whole]

theorem gene_induced (q : Triple) (s : Resolution) : induced (gene q s) q = s := by
  have ab := ne_of_lt q.hab
  have bc := ne_of_lt q.hbc
  have ac := ne_of_lt (lt_trans q.hab q.hbc)
  cases s <;> simp [induced, lca, gene, leaves, Triple.labels,
    cherryFirst, cherrySecond, outgroup, insert_subset_iff, -subset_singleton_iff, ab, bc, ac, Ne.symm ab, Ne.symm ac, Ne.symm bc]

theorem gene_dc (q : Triple) (s r : Resolution) :
    coalescence (gene q s) (gene q r) = 4 + if r = s then 0 else 1 := by
  have ab := ne_of_lt q.hab
  have bc := ne_of_lt q.hbc
  have ac := ne_of_lt (lt_trans q.hab q.hbc)
  cases s <;> cases r <;> simp [coalescence, span, depth, lca, gene, leaves,
    cherryFirst, cherrySecond, outgroup, insert_subset_iff, -subset_singleton_iff, ab, bc, ac, Ne.symm ab, Ne.symm ac, Ne.symm bc]

theorem cherry_card (q : Triple) (r : Resolution) : (cherry q r).card = 2 := by
  have ab := ne_of_lt q.hab
  have bc := ne_of_lt q.hbc
  have ac := ne_of_lt (lt_trans q.hab q.hbc)
  cases r <;> simp [cherry, ab, bc, ac]

theorem labels_card (q : Triple) : q.labels.card = 3 := by
  have ab := ne_of_lt q.hab
  have bc := ne_of_lt q.hbc
  have ac := ne_of_lt (lt_trans q.hab q.hbc)
  simp [Triple.labels, ab, bc, ac]

theorem cherry_fresh (q : Triple) (r : Resolution) :
    cherry q r ∉ tipsRoot q := by
  have hc := cherry_card q r
  have hq := labels_card q
  simp only [tipsRoot,mem_insert,mem_singleton]
  rintro (e|e|e|e) <;> rw [e] at hc <;> simp_all

theorem gene_clusters (q : Triple) (r : Resolution) :
    clusters (gene q r) = insert (cherry q r) (tipsRoot q) := by
  have tips : leaves (.leaf (cherryFirst q r)) ∪ leaves (.leaf (cherrySecond q r)) =
      cherry q r := by cases r <;> simp [leaves,cherryFirst,cherrySecond,cherry]
  have hi : leaves (.fork (.leaf (cherryFirst q r)) (.leaf (cherrySecond q r))) ∪
      leaves (.leaf (outgroup q r)) = q.labels := (gene_on q r).2
  rw [gene, clusters, hi, clusters, clusters, tips]
  ext X
  cases r <;> simp [clusters, cherryFirst, cherrySecond, outgroup, tipsRoot,
    or_assoc, or_comm, or_left_comm]

theorem gene_rf (q : Triple) (s r : Resolution) :
    fullRF (gene q s) (gene q r) = if r = s then 0 else 2 := by
  by_cases h : r = s
  · simp [h, fullRF]
  have ne : cherry q r ≠ cherry q s := by
    intro eq
    have u := Finset.ext_iff.mp eq q.a
    have v := Finset.ext_iff.mp eq q.b
    have ab := ne_of_lt q.hab
    have bc := ne_of_lt q.hbc
    have ac := ne_of_lt (lt_trans q.hab q.hbc)
    clear eq
    cases r <;> cases s <;> simp_all [cherry, Ne.symm ab]
  have diff {i j : Resolution} (n : cherry q i ≠ cherry q j) :
      clusters (gene q i) \ clusters (gene q j) = {cherry q i} := by
    ext A
    simp only [gene_clusters, mem_sdiff, mem_insert, mem_singleton]
    constructor
    · rintro ⟨h|h,k⟩
      · exact h
      · exact False.elim (k (.inr h))
    · rintro rfl
      exact ⟨.inl rfl, not_or.mpr ⟨n, cherry_fresh _ _⟩⟩
  rw [fullRF, diff ne.symm, diff ne, ite_eq_right h]
  simp [ne.symm]

theorem proper_pair (q : Triple) (n : A.Nonempty) (sub : A ⊆ q.labels)
    (fresh : A ∉ tipsRoot q) : ∃ r, A = cherry q r := by
  have eq : A = (if q.a ∈ A then ({q.a} : Clade) else ∅) ∪
      ((if q.b ∈ A then ({q.b} : Clade) else ∅) ∪
       (if q.c ∈ A then ({q.c} : Clade) else ∅)) := by
    ext i
    constructor
    · intro h
      have k := sub h
      simp [Triple.labels] at k
      rcases k with rfl|rfl|rfl <;> simp [h]
    · intro h
      have good (j : ℕ) : (if j ∈ A then ({j} : Clade) else ∅) ⊆ A := by
        split <;> simp_all
      exact union_subset (good _) (union_subset (good _) (good _)) h
  by_cases a : q.a ∈ A <;> by_cases b : q.b ∈ A <;> by_cases c : q.c ∈ A <;>
    simp [a,b,c] at eq
  · exact False.elim (fresh (by
      have k : A = q.labels := by rw [eq]; ext y; simp [Triple.labels, or_left_comm]
      simp [tipsRoot,k]))
  · exact ⟨.ab,eq⟩
  · exact ⟨.ac,eq⟩
  · exact False.elim (fresh (by simp [eq,tipsRoot]))
  · exact ⟨.bc,eq⟩
  · exact False.elim (fresh (by simp [eq,tipsRoot]))
  · exact False.elim (fresh (by simp [eq,tipsRoot]))
  · exact False.elim (n.ne_empty eq)

theorem projected_pair (t : Tree) (q : Triple) (r : Resolution) (ht : WellFormed t)
    (sub : q.labels ⊆ leaves t) :
    cherry q r ∈ restriction t q.labels ↔ r = induced t q := by
  have a : (cherry q r).Nonempty := card_pos.mp (by rw [cherry_card]; decide)
  have ab : cherry q r ⊆ q.labels := by
    cases r <;> simp [cherry, Triple.labels, insert_subset_iff]
  have d : lca t (cherry q r) ≠ lca t q.labels ↔ r = induced t q := by
    have hd := dup_eq_root t q r ht sub
    rw [dup_eq_mismatch t q r ht sub] at hd
    split_ifs at hd <;> simp_all
  rw [← d, separated_iff ht a ab sub, restriction, mem_erase, mem_image]
  constructor
  · rintro ⟨_,C,hc,eq⟩
    refine ⟨C,hc,eq ▸ inter_subset_left,fun h => ?_⟩
    rw [inter_eq_right.mpr h] at eq
    have := cherry_card q r
    rw [← eq, labels_card] at this
    contradiction
  · rintro ⟨C,hc,left,right⟩
    refine ⟨a.ne_empty,C,hc,?_⟩
    apply Eq.symm
    apply eq_of_subset_of_card_le (subset_inter left ab)
    have lt : C ∩ q.labels ⊂ q.labels :=
      ⟨inter_subset_right,fun u => right (u.trans inter_subset_left)⟩
    have v := card_lt_card lt
    rw [labels_card] at v
    rw [cherry_card]
    omega

/-- `lem:triplet` The projected cluster set realizes the induced resolution. -/
theorem pruned_triplet (t : Tree) (q : Triple) (ht : WellFormed t)
    (sub : q.labels ⊆ leaves t) :
    restriction t q.labels = clusters (gene q (induced t q)) := by
  rw [gene_clusters]
  ext A
  by_cases key : A ∈ tipsRoot q
  · have tip (x : ℕ) (h : x ∈ q.labels) : ({x} : Clade) ∈ restriction t q.labels := by
      rw [restriction, mem_erase, mem_image]
      exact ⟨by simp, _,cluster_tip t x (sub h), inter_eq_left.mpr (singleton_subset_iff.mpr h)⟩
    have root : q.labels ∈ restriction t q.labels := by
      rw [restriction, mem_erase, mem_image]
      exact ⟨by simp [Triple.labels], _, cluster_root _, inter_eq_right.mpr sub⟩
    refine iff_of_true ?_ (mem_insert_of_mem key)
    simp only [tipsRoot,mem_insert,mem_singleton] at key
    rcases key with rfl|rfl|rfl|rfl
    · exact tip _ (by simp [Triple.labels])
    · exact tip _ (by simp [Triple.labels])
    · exact tip _ (by simp [Triple.labels])
    · exact root
  · rw [mem_insert, or_iff_left key]
    constructor
    · intro h
      have orig := h
      rw [restriction, mem_erase, mem_image] at h
      obtain ⟨n,C,_,e⟩ := h
      obtain ⟨r,rfl⟩ := proper_pair q (ne_empty_iff_nonempty.mp n)
        (e ▸ inter_subset_right) key
      rw [(projected_pair t q r ht sub).mp orig]
    · rintro rfl
      exact (projected_pair t q _ ht sub).mpr rfl

/-- `lem:triplet` The restricted event scores have an affine disagreement table. -/
theorem local_table (c : Goal) (q : Triple) (s r : Resolution) :
    eventCost c (gene q s) (gene q r) =
      baseCost c + slope c * (if r = s then 0 else 1) := by
  have d := gene_dup (gene q s) q r
  rw [dup_eq_mismatch _ _ _ (gene_on q s).1 (gene_on q s).2.symm.subset,
    gene_induced] at d
  have count : forks (gene q r) = 2 := rfl
  have rf := gene_rf q s r
  have dc := gene_dc q s r
  cases c <;>
    simp [eventCost, linear, baseCost, slope, dupWeight, dcWeight, offset, d, rf,
      dc, count] <;> split_ifs <;> omega

theorem minus_entry (c : Goal) (t : Tree) (q : Query)
    (ht : WellFormed t) (h : q.taxa.labels ⊆ leaves t) :
    minusCost c t q = baseCost c + slope c * dup t q.taxa q.resolution := by
  rw [minusCost,local_table,dup_eq_mismatch _ _ _ ht h]

end TripletMax
