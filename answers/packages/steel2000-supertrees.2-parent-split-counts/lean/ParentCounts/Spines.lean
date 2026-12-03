module
public import ParentCounts.Hierarchy
public import ParentCounts.GridWords

/-! The tree-to-path correspondence for two caterpillars and the split support formulas. -/

public noncomputable section
namespace ParentCounts
open Finset
attribute [local instance] Classical.propDecidable

private def tailSet (v : ℕ) (a : List ℕ) (i : ℕ) : Side := insert v (a.drop i).toFinset

private theorem tailSet_subset (v : ℕ) (a : List ℕ) (i : ℕ) :
    tailSet v a i ⊆ tailSet v a 0 := by
  intro t ht
  rcases Finset.mem_insert.mp ht with rfl | ht
  · exact Finset.mem_insert_self _ _
  · change t ∈ insert v a.toFinset
    exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr (List.mem_of_mem_drop (List.mem_toFinset.mp ht)))

private theorem tailSet_card (v : ℕ) (a : List ℕ) (i : ℕ) (ha : a.Nodup) (hv : v ∉ a) :
    (tailSet v a i).card = a.length - i + 1 := by
  have hv' : v ∉ (a.drop i).toFinset := fun he => hv (List.mem_of_mem_drop (List.mem_toFinset.mp he))
  rw [tailSet, Finset.card_insert_of_notMem hv', List.toFinset_card_of_nodup (ha.sublist (List.drop_sublist _ _)),
    List.length_drop]

private theorem spine_cut {x : Side} {u v : ℕ} {a : List ℕ} {h : Hierarchy}
    (ht : topology x u h) (hx : insert u (tailSet v a 0) ⊆ x)
    (huv : u ≠ v) (hua : u ∉ a) (hva : v ∉ a) (ha : a.Nodup)
    (hd : displays h (spineSource u v a)) (i : ℕ) (hi : i ≤ a.length) :
    ∃ c ∈ h, c ∩ tailSet v a 0 = tailSet v a i := by
  have hu_tail : u ∉ tailSet v a 0 := by simp [tailSet, huv, hua]
  have hs_int : tailSet v a 0 ⊆ x.erase u := by
    intro t ht
    exact Finset.mem_erase.mpr ⟨fun he => hu_tail (he ▸ ht), hx (Finset.mem_insert_of_mem ht)⟩
  by_cases hz : i = 0
  · subst i
    exact ⟨x.erase u, ht.2.1, Finset.inter_eq_right.mpr hs_int⟩
  by_cases hlast : i = a.length
  · subst i
    have hv : v ∈ tailSet v a 0 := Finset.mem_insert_self _ _
    refine ⟨{v}, ht.2.2.2.1 v (hs_int hv), ?_⟩
    rw [Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr hv)]
    simp [tailSet]
  let y := insert u (tailSet v a 0)
  let s := tailSet v a i
  have hsy : s ⊆ y := (tailSet_subset v a i).trans (Finset.subset_insert _ _)
  have hcard : 1 < s.card := by rw [tailSet_card v a i ha hva]; omega
  have hycard : y.card = a.length + 2 := by
    rw [Finset.card_insert_of_notMem hu_tail, tailSet_card v a 0 ha hva]; omega
  have hother : 1 < (y \ s).card := by
    rw [Finset.card_sdiff_of_subset hsy, hycard, tailSet_card v a i ha hva]
    omega
  have hr : (s, y \ s) ∈ rules (spineSource u v a) := by
    unfold rules
    apply Finset.mem_image.mpr
    refine ⟨s, Finset.mem_filter.mpr ⟨?_, hcard, hother⟩, rfl⟩
    apply Finset.mem_union_left
    exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), rfl⟩
  have union : s ∪ y \ s = y := Finset.union_sdiff_of_subset hsy
  obtain ⟨c, hc, hr₁ | hr₂⟩ := hd _ hr
  · have hu : u ∉ c := fun hm => Finset.notMem_erase u x ((ht.2.2.1 c hc).2 hm)
    change c ∩ (s ∪ y \ s) = s at hr₁
    rw [union] at hr₁
    refine ⟨c, hc, ?_⟩
    convert hr₁ using 1
    ext t
    simp only [y, Finset.mem_inter, Finset.mem_insert]
    exact ⟨fun ⟨hc, hs⟩ => ⟨hc, Or.inr hs⟩, fun ⟨hc, hs⟩ =>
      ⟨hc, hs.resolve_left (fun he => hu (he ▸ hc))⟩⟩
  · change c ∩ (s ∪ y \ s) = y \ s at hr₂
    rw [union] at hr₂
    have hu' : u ∈ y \ s := Finset.mem_sdiff.mpr
      ⟨Finset.mem_insert_self _ _, fun hm => hu_tail (tailSet_subset v a i hm)⟩
    have hu'' : u ∈ c ∩ y := hr₂.symm ▸ hu'
    exact False.elim (Finset.notMem_erase u x ((ht.2.2.1 c hc).2 (Finset.mem_inter.mp hu'').1))

private theorem spine_displays_of_cuts {x : Side} {u v : ℕ} {a : List ℕ} {h : Hierarchy}
    (ht : topology x u h)
    (cuts : ∀ i ≤ a.length, ∃ c ∈ h, c ∩ tailSet v a 0 = tailSet v a i) :
    displays h (spineSource u v a) := by
  intro q hq
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hq
  obtain ⟨hs, hsize, _⟩ := Finset.mem_filter.mp hs
  let y := insert u (tailSet v a 0)
  have hsImage : ∃ i ≤ a.length, s = tailSet v a i := by
    change s ∈ (Finset.range (a.length+1)).image (tailSet v a) ∪ singletons (y.erase u) at hs
    rcases Finset.mem_union.mp hs with hs | hs
    · obtain ⟨i, hi, he⟩ := Finset.mem_image.mp hs
      exact ⟨i, Nat.le_of_lt_succ (Finset.mem_range.mp hi), he.symm⟩
    · obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp hs
      simp at hsize
  obtain ⟨i, hi, hsi⟩ := hsImage
  obtain ⟨c, hc, htrace⟩ := cuts i hi
  refine ⟨c, hc, Or.inl ?_⟩
  change c ∩ (s ∪ y \ s) = s
  have hsub : s ⊆ y := by
    rw [hsi]
    exact (tailSet_subset v a i).trans (Finset.subset_insert _ _)
  have hu : u ∉ c := fun hm => Finset.notMem_erase u x ((ht.2.2.1 c hc).2 hm)
  rw [Finset.union_sdiff_of_subset hsub, hsi, ← htrace]
  ext t
  simp only [y, Finset.mem_inter, Finset.mem_insert]
  exact ⟨fun ⟨h, hs⟩ => ⟨h, hs.resolve_left (fun he => hu (he ▸ h))⟩,
    fun ⟨h, hs⟩ => ⟨h, Or.inr hs⟩⟩

private theorem trace_through_endpoint {x : Side} {u v : ℕ} {a : List ℕ} {h : Hierarchy}
    {c : Side} (ht : topology x u h) (hc : c ∈ h) (hv : v ∈ c)
    (ha : a.Nodup) (hva : v ∉ a)
    (cuts : ∀ i ≤ a.length, ∃ s ∈ h, s ∩ tailSet v a 0 = tailSet v a i) :
    ∃ i ≤ a.length, c ∩ tailSet v a 0 = tailSet v a i := by
  let n := (c ∩ tailSet v a 0).card
  have hpos : 0 < n := Finset.card_pos.mpr ⟨v, Finset.mem_inter.mpr ⟨hv, Finset.mem_insert_self _ _⟩⟩
  have hbound : n ≤ a.length + 1 := by
    have hle := Finset.card_le_card (Finset.inter_subset_right (s₁ := c) (s₂ := tailSet v a 0))
    rwa [tailSet_card v a 0 ha hva, Nat.sub_zero] at hle
  let i := a.length + 1 - n
  have hi : i ≤ a.length := by dsimp [i]; omega
  obtain ⟨s, hs, htail⟩ := cuts i hi
  have hsame : n = (tailSet v a i).card := by rw [tailSet_card v a i ha hva]; dsimp [i]; omega
  have hvs : v ∈ s := by
    have hmem : v ∈ s ∩ tailSet v a 0 := by rw [htail]; exact Finset.mem_insert_self _ _
    exact (Finset.mem_inter.mp hmem).1
  refine ⟨i, hi, ?_⟩
  rcases ht.2.2.2.2.1 c hc s hs with hd | hcs | hsc
  · exact False.elim (Finset.disjoint_left.mp hd hv hvs)
  · apply Finset.eq_of_subset_of_card_le
    · rw [← htail]
      exact Finset.inter_subset_inter hcs subset_rfl
    · rwa [← hsame]
  · symm
    apply Finset.eq_of_subset_of_card_le
    · rw [← htail]
      exact Finset.inter_subset_inter hsc subset_rfl
    · rwa [← hsame]

private theorem get_mem_drop_iff {a : List ℕ} (ha : a.Nodup) (i : Fin a.length) (j : ℕ) :
    a.get i ∈ a.drop j ↔ j ≤ i.val := by
  constructor
  · intro h
    obtain ⟨r, hr, he⟩ := List.mem_iff_getElem.mp h
    have hr' : j + r < a.length := by rw [List.length_drop] at hr; omega
    rw [List.getElem_drop] at he
    have hEq : (⟨j + r, hr'⟩ : Fin a.length) = i := ha.injective_get he
    have hv := congrArg Fin.val hEq
    change j + r = i.val at hv
    omega
  · intro h
    refine List.mem_iff_getElem.mpr ⟨i.val-j, by rw [List.length_drop]; omega, ?_⟩
    rw [List.getElem_drop]
    exact congrArg a.get (Fin.ext (by change j + (i.val-j) = i.val; omega))

private theorem off_spine_one_per_input {x : Side} {u v : ℕ} {a : List ℕ} {h : Hierarchy}
    {c : Side} (ht : topology x u h) (hc : c ∈ h) (hv : v ∉ c)
    (ha : a.Nodup) (hva : v ∉ a)
    (cuts : ∀ i ≤ a.length, ∃ s ∈ h, s ∩ tailSet v a 0 = tailSet v a i)
    {p q : ℕ} (hp : p ∈ c ∩ a.toFinset) (hq : q ∈ c ∩ a.toFinset) : p = q := by
  obtain ⟨hpc, hpa⟩ := Finset.mem_inter.mp hp
  obtain ⟨hqc, hqa⟩ := Finset.mem_inter.mp hq
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp hpa)
  obtain ⟨j, rfl⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp hqa)
  have conflict (i j : Fin a.length) (hlt : i.val < j.val)
      (hi : a.get i ∈ c) (hj : a.get j ∈ c) : False := by
    obtain ⟨s, hs, htail⟩ := cuts j.val j.isLt.le
    have hvs : v ∈ s := by
      have hmem : v ∈ s ∩ tailSet v a 0 := by rw [htail]; exact Finset.mem_insert_self _ _
      exact (Finset.mem_inter.mp hmem).1
    have hjs : a.get j ∈ s := by
      have htail' : a.get j ∈ tailSet v a j.val :=
        Finset.mem_insert_of_mem (List.mem_toFinset.mpr ((get_mem_drop_iff ha j j.val).mpr le_rfl))
      have hmem : a.get j ∈ s ∩ tailSet v a 0 := htail.symm ▸ htail'
      exact (Finset.mem_inter.mp hmem).1
    have his : a.get i ∉ s := by
      intro hh
      have ha₀ : a.get i ∈ tailSet v a 0 :=
        Finset.mem_insert_of_mem (List.mem_toFinset.mpr (List.get_mem a i))
      have hmem : a.get i ∈ tailSet v a j.val := htail ▸ Finset.mem_inter.mpr ⟨hh, ha₀⟩
      rcases Finset.mem_insert.mp hmem with he | hdrop
      · exact hva (he ▸ List.get_mem a i)
      · exact (not_le_of_gt hlt) ((get_mem_drop_iff ha i j.val).mp (List.mem_toFinset.mp hdrop))
    rcases ht.2.2.2.2.1 c hc s hs with hd | hcs | hsc
    · exact Finset.disjoint_left.mp hd hj hjs
    · exact his (hcs hi)
    · exact hv (hsc hvs)
  rcases lt_trichotomy i.val j.val with hlt | heq | hgt
  · exact False.elim (conflict i j hlt hpc hqc)
  · exact congrArg a.get (Fin.ext heq)
  · exact False.elim (conflict j i hgt hqc hpc)

private theorem spine_trace_get {v : ℕ} {a : List ℕ} {s : Side} {i : ℕ}
    (ha : a.Nodup) (hv : v ∉ a) (ht : s ∩ tailSet v a 0 = tailSet v a i) (j : Fin a.length) :
    a.get j ∈ s ↔ i ≤ j.val := by
  have hne : a.get j ≠ v := fun he => hv (he ▸ List.get_mem a j)
  have hall : a.get j ∈ tailSet v a 0 :=
    Finset.mem_insert_of_mem (List.mem_toFinset.mpr (List.get_mem a j))
  calc
    a.get j ∈ s ↔ a.get j ∈ s ∩ tailSet v a 0 :=
      ⟨fun h => Finset.mem_inter.mpr ⟨h, hall⟩, fun h => (Finset.mem_inter.mp h).1⟩
    _ ↔ a.get j ∈ tailSet v a i := by rw [ht]
    _ ↔ i ≤ j.val := by
      rw [tailSet, Finset.mem_insert, or_iff_right hne, List.mem_toFinset, get_mem_drop_iff ha]

private theorem child_advances_once {x : Side} {u v : ℕ} {a : List ℕ} {h : Hierarchy}
    {c : Side} (ht : topology x u h) (hc : c ∈ parts (x.erase u) h) (hv : v ∈ c)
    (ha : a.Nodup) (hva : v ∉ a) {i : ℕ} (hi : i ≤ a.length)
    (htrace : c ∩ tailSet v a 0 = tailSet v a i)
    (hwhole : tailSet v a 0 ⊆ x.erase u)
    (cuts : ∀ i ≤ a.length, ∃ s ∈ h, s ∩ tailSet v a 0 = tailSet v a i) :
    i ≤ 1 := by
  by_contra hn
  have h₀ : 0 < a.length := by omega
  have h₁ : 1 < a.length := by omega
  obtain ⟨w, hw, hwtrace⟩ := cuts 1 h₁.le
  have hvw : v ∈ w := by
    have hvint : v ∈ w ∩ tailSet v a 0 := by rw [hwtrace]; exact Finset.mem_insert_self _ _
    exact (Finset.mem_inter.mp hvint).1
  have hfirst : a.get ⟨0, h₀⟩ ∉ w := by
    intro hr
    have he := (spine_trace_get ha hva hwtrace ⟨0,h₀⟩).mp hr
    exact Nat.not_succ_le_zero _ he
  have hsecond : a.get ⟨1, h₁⟩ ∈ w := (spine_trace_get ha hva hwtrace ⟨1,h₁⟩).mpr le_rfl
  have hnot : a.get ⟨1, h₁⟩ ∉ c := by
    intro hr
    have he := (spine_trace_get ha hva htrace ⟨1,h₁⟩).mp hr
    change i ≤ 1 at he
    omega
  obtain ⟨hch, _, maximal⟩ := Finset.mem_filter.mp hc
  have hcw : c ⊂ w := by
    rcases ht.2.2.2.2.1 c hch w hw with hdis | hsub | hsub
    · exact False.elim (Finset.disjoint_left.mp hdis hv hvw)
    · exact Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun he => hnot (he.symm ▸ hsecond)⟩
    · exact False.elim (hnot (hsub hsecond))
  have hwr : w ⊂ x.erase u := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨(ht.2.2.1 w hw).2, fun he => hfirst (he.symm ▸ ?_)⟩
    exact hwhole (Finset.mem_insert_of_mem (List.mem_toFinset.mpr (List.get_mem a ⟨0,h₀⟩)))
  exact maximal ⟨w, hw, hcw, hwr⟩

private theorem spine_valid_fields {u v : ℕ} {a b : List ℕ} (hs : spineValid u v a b) :
    u ≠ v ∧ u ∉ a ∧ u ∉ b ∧ v ∉ a ∧ v ∉ b ∧ a.Nodup ∧ b.Nodup ∧ List.Disjoint a b := by
  obtain ⟨hu, ht⟩ := List.nodup_cons.mp hs
  obtain ⟨hv, htail⟩ := List.nodup_cons.mp ht
  obtain ⟨ha, hb, hd⟩ := List.nodup_append'.mp htail
  exact ⟨fun he => hu (by simp [he]), fun h => hu (by simp [h]), fun h => hu (by simp [h]),
    fun h => hv (by simp [h]), fun h => hv (by simp [h]), ha, hb, hd⟩

private theorem spine_root {u v : ℕ} {a b : List ℕ} (hs : spineValid u v a b) :
    (spineTaxa u v a b).erase u = spineTail v a b 0 0 := by
  obtain ⟨huv, hua, hub, _⟩ := spine_valid_fields hs
  have fresh : u ∉ spineTail v a b 0 0 := by simp [spineTail, huv, hua, hub]
  exact erase_fresh_insert fresh

private theorem spine_root_card {u v : ℕ} {a b : List ℕ} (hs : spineValid u v a b) :
    ((spineTaxa u v a b).erase u).card = a.length + b.length + 1 := by
  obtain ⟨_, _, _, hva, hvb, ha, hb, hd⟩ := spine_valid_fields hs
  rw [spine_root hs]
  simp only [spineTail, List.drop_zero]
  have fresh : v ∉ a.toFinset ∪ b.toFinset := by simp [hva, hvb]
  have separated : Disjoint a.toFinset b.toFinset := by
    rw [Finset.disjoint_left]
    intro t htA htB
    exact (List.disjoint_left.mp hd) (List.mem_toFinset.mp htA) (List.mem_toFinset.mp htB)
  rw [Finset.card_insert_of_notMem fresh, Finset.card_union_of_disjoint separated,
    List.toFinset_card_of_nodup ha, List.toFinset_card_of_nodup hb]

private theorem fold_two_tails {v : ℕ} {a b : List ℕ} {i j : ℕ} :
    tailSet v a i ∪ tailSet v b j = spineTail v a b i j := by
  simp [tailSet, spineTail, Finset.insert_union, Finset.union_insert]

private theorem spine_trace_covers_child {u v : ℕ} {a b : List ℕ} {h : Hierarchy} {c : Side}
    (hs : spineValid u v a b) (ht : topology (spineTaxa u v a b) u h) (hc : c ∈ h)
    (hv : v ∈ c)
    (hda : displays h (spineSource u v a)) (hdb : displays h (spineSource u v b)) :
    ∃ i ≤ a.length, ∃ j ≤ b.length, c = spineTail v a b i j := by
  obtain ⟨huv, hua, hub, hva, hvb, ha, hb, _⟩ := spine_valid_fields hs
  have scopeA : insert u (tailSet v a 0) ⊆ spineTaxa u v a b :=
    Finset.insert_subset_insert u (Finset.insert_subset_insert v Finset.subset_union_left)
  have scopeB : insert u (tailSet v b 0) ⊆ spineTaxa u v a b :=
    Finset.insert_subset_insert u (Finset.insert_subset_insert v Finset.subset_union_right)
  have traceA := spine_cut ht scopeA huv hua hva ha hda
  have traceB := spine_cut ht scopeB huv hub hvb hb hdb
  obtain ⟨i, hi, hia⟩ := trace_through_endpoint ht hc hv ha hva traceA
  obtain ⟨j, hj, hjb⟩ := trace_through_endpoint ht hc hv hb hvb traceB
  refine ⟨i, hi, j, hj, ?_⟩
  have hsub := (ht.2.2.1 c hc).2
  rw [spine_root hs, ← fold_two_tails] at hsub
  have he := Finset.inter_eq_left.mpr hsub
  rw [Finset.inter_union_distrib_left, hia, hjb, fold_two_tails] at he
  exact he.symm

private theorem spine_next {u v : ℕ} {a b : List ℕ} {h : Hierarchy}
    (hs : spineValid u v a b) (ht : topology (spineTaxa u v a b) u h)
    (hda : displays h (spineSource u v a)) (hdb : displays h (spineSource u v b))
    (hpos : 0 < a.length + b.length) :
    ∃ c ∈ parts ((spineTaxa u v a b).erase u) h, v ∈ c ∧
      ∃ i ≤ a.length, ∃ j ≤ b.length, i ≤ 1 ∧ j ≤ 1 ∧ 0 < i+j ∧ c = spineTail v a b i j := by
  obtain ⟨huv, hua, hub, hva, hvb, ha, hb, _⟩ := spine_valid_fields hs
  let x := spineTaxa u v a b
  have hx : 1 < (x.erase u).card := by rw [spine_root_card hs]; omega
  have hvroot : v ∈ x.erase u := by rw [spine_root hs]; exact Finset.mem_insert_self _ _
  have hparts := ht.2.2.2.2.2 (x.erase u) ht.2.1 hx
  obtain ⟨c, hc, hvc⟩ := Finset.mem_biUnion.mp (hparts.2.2.1.symm ▸ hvroot)
  have hch := (Finset.mem_filter.mp hc).1
  have scopeA : insert u (tailSet v a 0) ⊆ x :=
    Finset.insert_subset_insert u (Finset.insert_subset_insert v Finset.subset_union_left)
  have scopeB : insert u (tailSet v b 0) ⊆ x :=
    Finset.insert_subset_insert u (Finset.insert_subset_insert v Finset.subset_union_right)
  have traceA := spine_cut ht scopeA huv hua hva ha hda
  have traceB := spine_cut ht scopeB huv hub hvb hb hdb
  obtain ⟨i, hi, hia⟩ := trace_through_endpoint ht hch hvc ha hva traceA
  obtain ⟨j, hj, hjb⟩ := trace_through_endpoint ht hch hvc hb hvb traceB
  have hsA : tailSet v a 0 ⊆ x.erase u := by
    rw [spine_root hs, ← fold_two_tails]
    exact Finset.subset_union_left
  have hsB : tailSet v b 0 ⊆ x.erase u := by
    rw [spine_root hs, ← fold_two_tails]
    exact Finset.subset_union_right
  have hi' := child_advances_once ht hc hvc ha hva hi hia hsA traceA
  have hj' := child_advances_once ht hc hvc hb hvb hj hjb hsB traceB
  have he : c = spineTail v a b i j := by
    have hsub := (ht.2.2.1 c hch).2
    rw [spine_root hs, ← fold_two_tails] at hsub
    have he := Finset.inter_eq_left.mpr hsub
    rw [Finset.inter_union_distrib_left, hia, hjb, fold_two_tails] at he
    exact he.symm
  have move : 0 < i+j := by
    by_contra hn
    have hi₀ : i=0 := by omega
    have hj₀ : j=0 := by omega
    rw [hi₀, hj₀, ← spine_root hs] at he
    exact (Finset.ssubset_iff_subset_ne.mp (Finset.mem_filter.mp hc).2.1).2 he
  exact ⟨c, hc, hvc, i, hi, j, hj, hi', hj', move, he⟩

private abbrev spineParents (u v : ℕ) (a b : List ℕ) (mode : Bool) :=
  parents (spineTaxa u v a b) u (spineInputs u v a b) mode

private theorem spineParent_mem {u v : ℕ} {a b : List ℕ} {mode : Bool} {h : Hierarchy} :
    h ∈ spineParents u v a b mode ↔
      topology (spineTaxa u v a b) u h ∧ (mode = true → binary h) ∧
        displays h (spineSource u v a) ∧ displays h (spineSource u v b) := by
  constructor
  · intro hmem
    obtain ⟨ht, hb, hd⟩ := (Finset.mem_filter.mp hmem).2
    exact ⟨ht, hb, hd _ (by simp [spineInputs]), hd _ (by simp [spineInputs])⟩
  · rintro ⟨ht,hb,hA,hB⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powerset.mpr ?_, ht, hb, fun g hg => ?_⟩
    · intro s hs
      exact Finset.mem_powerset.mpr ((ht.2.2.1 s hs).2.trans (Finset.erase_subset _ _))
    · simp only [spineInputs, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · exact hA
      · exact hB

private theorem spine_valid_drop {u v : ℕ} {a b : List ℕ} (hs : spineValid u v a b) (i j : ℕ) :
    spineValid u v (a.drop i) (b.drop j) := by
  apply List.Nodup.sublist _ hs
  exact ((List.drop_sublist i a).append (List.drop_sublist j b)).cons_cons v |>.cons_cons u

private theorem tail_project_left {a b : List ℕ} {v : ℕ} (hd : List.Disjoint a b) (i j : ℕ) :
    spineTail v a b i j ∩ tailSet v a 0 = tailSet v a i := by
  ext t
  simp only [spineTail, tailSet, List.drop_zero, Finset.mem_inter, Finset.mem_insert,
    Finset.mem_union, List.mem_toFinset]
  constructor
  · rintro ⟨ht | ht | ht, hu | hu⟩
    · exact Or.inl ht
    · exact Or.inl ht
    · exact Or.inr ht
    · exact Or.inr ht
    · exact Or.inl hu
    · exact False.elim ((List.disjoint_left.mp hd) hu (List.mem_of_mem_drop ht))
  · rintro (ht | ht)
    · exact ⟨Or.inl ht, Or.inl ht⟩
    · exact ⟨Or.inr (Or.inl ht), Or.inr (List.mem_of_mem_drop ht)⟩

private theorem tail_project_right {a b : List ℕ} {v : ℕ} (hd : List.Disjoint a b) (i j : ℕ) :
    spineTail v a b i j ∩ tailSet v b 0 = tailSet v b j := by
  have h := tail_project_left (v := v) hd.symm j i
  simpa [spineTail, Finset.union_comm (b.drop j).toFinset (a.drop i).toFinset] using h

private theorem tailSet_drop (v : ℕ) (a : List ℕ) (i j : ℕ) :
    tailSet v (a.drop i) j = tailSet v a (i+j) := by simp [tailSet, List.drop_drop, Nat.add_comm]

private theorem clip_cuts {x : Side} {u v : ℕ} {a : List ℕ} {h : Hierarchy} {s : Side}
    (ht : topology x u h) (ha : a.Nodup) (hva : v ∉ a) (hs : s ∈ h) (hvs : v ∈ s)
    {i : ℕ} (hi : i ≤ a.length) (htrace : s ∩ tailSet v a 0 = tailSet v a i)
    (cuts : ∀ j ≤ a.length, ∃ c ∈ h, c ∩ tailSet v a 0 = tailSet v a j) :
    ∀ j ≤ (a.drop i).length, ∃ c ∈ atClade h s,
      c ∩ tailSet v (a.drop i) 0 = tailSet v (a.drop i) j := by
  intro j hj
  by_cases hz : j = 0
  · subst j
    refine ⟨s, Finset.mem_filter.mpr ⟨hs,subset_rfl⟩, ?_⟩
    rw [tailSet_drop, Nat.add_zero, ← htrace, ← Finset.inter_assoc, Finset.inter_self]
  have hij : i+j ≤ a.length := by rw [List.length_drop] at hj; omega
  obtain ⟨c, hc, hcTrace⟩ := cuts (i+j) hij
  have hcv : v ∈ c := by
    have hmem : v ∈ c ∩ tailSet v a 0 := by rw [hcTrace]; exact Finset.mem_insert_self _ _
    exact (Finset.mem_inter.mp hmem).1
  have hsub : c ⊆ s := by
    rcases ht.2.2.2.2.1 c hc s hs with hd | hcs | hsc
    · exact False.elim (Finset.disjoint_left.mp hd hcv hvs)
    · exact hcs
    · have hle := Finset.card_le_card (Finset.inter_subset_inter hsc
        (subset_rfl : tailSet v a 0 ⊆ tailSet v a 0))
      rw [htrace, hcTrace, tailSet_card v a i ha hva, tailSet_card v a (i+j) ha hva] at hle
      omega
  refine ⟨c, Finset.mem_filter.mpr ⟨hc,hsub⟩, ?_⟩
  rw [tailSet_drop, Nat.add_zero, tailSet_drop, ← htrace, ← Finset.inter_assoc,
    Finset.inter_eq_left.mpr hsub, hcTrace]

set_option maxHeartbeats 1500000 in
private theorem spine_clip {u v : ℕ} {a b : List ℕ} {mode : Bool} {h : Hierarchy}
    (hs : spineValid u v a b) (hp : h ∈ spineParents u v a b mode)
    {i j : ℕ} (hi : i ≤ a.length) (hj : j ≤ b.length)
    (hc : spineTail v a b i j ∈ h) :
    atClade h (spineTail v a b i j) ∈ spineParents u v (a.drop i) (b.drop j) mode := by
  obtain ⟨huv, hua, hub, hva, hvb, ha, hb, hd⟩ := spine_valid_fields hs
  obtain ⟨ht, hbin, hda, hdb⟩ := spineParent_mem.mp hp
  let s := spineTail v a b i j
  have htop : topology (spineTaxa u v (a.drop i) (b.drop j)) u (atClade h s) :=
    topology_atClade ht hc
  have scopeA : insert u (tailSet v a 0) ⊆ spineTaxa u v a b :=
    Finset.insert_subset_insert u (Finset.insert_subset_insert v Finset.subset_union_left)
  have scopeB : insert u (tailSet v b 0) ⊆ spineTaxa u v a b :=
    Finset.insert_subset_insert u (Finset.insert_subset_insert v Finset.subset_union_right)
  have hvs : v ∈ s := Finset.mem_insert_self _ _
  apply spineParent_mem.mpr
  exact ⟨htop, fun hm => binary_atClade (hbin hm),
    spine_displays_of_cuts htop (clip_cuts ht ha hva hc hvs hi (tail_project_left hd i j)
      (spine_cut ht scopeA huv hua hva ha hda)),
    spine_displays_of_cuts htop (clip_cuts ht hb hvb hc hvs hj (tail_project_right hd i j)
      (spine_cut ht scopeB huv hub hvb hb hdb))⟩

private theorem lifts_cuts {x s : Side} {u v : ℕ} {a : List ℕ} {h sub : Hierarchy}
    (ht : topology x u h) (hs : s ∈ h) (hsub : sub ⊆ atClade h s)
    (scope : tailSet v a 0 ⊆ x.erase u) {i : ℕ} (hi : i ≤ 1) (htrace : s ∩ tailSet v a 0 = tailSet v a i)
    (cuts : ∀ j ≤ (a.drop i).length, ∃ c ∈ sub,
      c ∩ tailSet v (a.drop i) 0 = tailSet v (a.drop i) j) :
    ∀ j ≤ a.length, ∃ c ∈ h, c ∩ tailSet v a 0 = tailSet v a j := by
  intro j hj
  by_cases hz : j = 0
  · subst j
    exact ⟨x.erase u, ht.2.1, Finset.inter_eq_right.mpr scope⟩
  have hij : i ≤ j := by omega
  obtain ⟨c, hc, hproj⟩ := cuts (j-i) (by rw [List.length_drop]; omega)
  obtain ⟨hcm, hcs⟩ := Finset.mem_filter.mp (hsub hc)
  have he : i+(j-i) = j := by omega
  rw [tailSet_drop, Nat.add_zero, tailSet_drop, he, ← htrace, ← Finset.inter_assoc,
    Finset.inter_eq_left.mpr hcs] at hproj
  exact ⟨c,hcm,hproj⟩

set_option maxHeartbeats 1000000 in
private theorem spine_glue {u v : ℕ} {a b : List ℕ} {mode : Bool}
    (hs : spineValid u v a b) {i j : ℕ} (hi : i ≤ 1) (hj : j ≤ 1) {c : Hierarchy}
    (hpart : partitions ((spineTaxa u v a b).erase u) c)
    (hchild : spineTail v a b i j ∈ c)
    (children : c → Hierarchy)
    (ht : ∀ d : c, topology (insert u d.val) u (children d))
    (hbin : mode = true → c.card = 2 ∧ ∀ d : c, binary (children d))
    (hsub : children ⟨spineTail v a b i j, hchild⟩ ∈
      spineParents u v (a.drop i) (b.drop j) mode) :
    glue ((spineTaxa u v a b).erase u) c children ∈ spineParents u v a b mode := by
  let x := spineTaxa u v a b
  let s0 := x.erase u
  let d : c := ⟨spineTail v a b i j, hchild⟩
  let main := glue s0 c children
  have hno : u ∉ s0 := Finset.notMem_erase _ _
  have hu : u ∈ x := Finset.mem_insert_self _ _
  have htop : topology x u main := by
    have he : insert u s0 = x := Finset.insert_erase hu
    exact he ▸ glue_topology hno hpart ht
  have hsubTopology := (spineParent_mem.mp hsub).1
  have hcutA := (spineParent_mem.mp hsub).2.2.1
  have hcutB := (spineParent_mem.mp hsub).2.2.2
  have hclip : atClade main d.val = children d := atClade_glue hno hpart ht d
  have membership : d.val ∈ main := by
    have hoD : u ∉ d.val := fun hm =>
      hno ((Finset.ssubset_iff_subset_ne.mp (partition_member hpart d.property).2).1 hm)
    have hmem := (ht d).2.1
    rw [erase_fresh_insert hoD] at hmem
    exact mem_glue.mpr (Or.inr ⟨d,hmem⟩)
  have sub : children d ⊆ atClade main d.val := by rw [hclip]
  have scopeA : tailSet v a 0 ⊆ s0 := by
    change _ ⊆ (spineTaxa u v a b).erase u
    rw [spine_root hs, ← fold_two_tails]
    exact Finset.subset_union_left
  have scopeB : tailSet v b 0 ⊆ s0 := by
    change _ ⊆ (spineTaxa u v a b).erase u
    rw [spine_root hs, ← fold_two_tails]
    exact Finset.subset_union_right
  obtain ⟨huv, hua, hub, hva, hvb, ha, hb, hd⟩ := spine_valid_fields hs
  have left_local : ∀ y ≤ (a.drop i).length, ∃ t ∈ children d,
      t ∩ tailSet v (a.drop i) 0 = tailSet v (a.drop i) y :=
    spine_cut hsubTopology
      (Finset.insert_subset_insert u (Finset.insert_subset_insert v Finset.subset_union_left)) huv
      (fun h => hua (List.mem_of_mem_drop h)) (fun h => hva (List.mem_of_mem_drop h))
      (ha.sublist (List.drop_sublist _ _)) hcutA
  have right_local : ∀ y ≤ (b.drop j).length, ∃ t ∈ children d,
      t ∩ tailSet v (b.drop j) 0 = tailSet v (b.drop j) y :=
    spine_cut hsubTopology
      (Finset.insert_subset_insert u (Finset.insert_subset_insert v Finset.subset_union_right)) huv
      (fun h => hub (List.mem_of_mem_drop h)) (fun h => hvb (List.mem_of_mem_drop h))
      (hb.sublist (List.drop_sublist _ _)) hcutB
  apply spineParent_mem.mpr
  refine ⟨htop, ?_, spine_displays_of_cuts htop
    (lifts_cuts htop membership sub scopeA hi (tail_project_left hd i j) left_local),
    spine_displays_of_cuts htop
    (lifts_cuts htop membership sub scopeB hj (tail_project_right hd i j) right_local)⟩
  intro hm t htt hsize
  obtain ⟨hb, hbs⟩ := hbin hm
  rcases mem_glue.mp htt with rfl | ⟨e, he⟩
  · rw [parts_glue hno hpart ht, hb]
  · have noe : u ∉ e.val := fun hm =>
      hno ((Finset.ssubset_iff_subset_ne.mp (partition_member hpart e.property).2).1 hm)
    have ste : t ⊆ e.val := by
      simpa only [erase_fresh_insert noe] using ((ht e).2.2.1 t he).2
    rw [← parts_atClade ste, atClade_glue hno hpart ht e]
    exact hbs e t he hsize

private def starClade (s : Side) : Hierarchy := insert s (singletons s)

private theorem star_topology {u : ℕ} {s : Side} (ho : u ∉ s) (hs : s.Nonempty) :
    topology (insert u s) u (starClade s) := by
  have kind (t : Side) (ht : t ∈ starClade s) :
      t = s ∨ ∃ w ∈ s, t = {w} := by
    rcases Finset.mem_insert.mp ht with he | he
    · exact Or.inl he
    · obtain ⟨w, hw, eq⟩ := Finset.mem_image.mp he
      exact Or.inr ⟨w,hw,eq.symm⟩
  apply topology_core (Finset.mem_insert_self _ _)
  · rw [erase_fresh_insert ho]
    exact Finset.mem_insert_self _ _
  · intro t ht
    rw [erase_fresh_insert ho]
    rcases kind t ht with rfl | ⟨w, hw, rfl⟩
    · exact ⟨hs, subset_rfl⟩
    · exact ⟨by simp, Finset.singleton_subset_iff.mpr hw⟩
  · intro t ht
    rw [erase_fresh_insert ho] at ht
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨t,ht,rfl⟩)
  · intro a ha b hb
    rcases kind a ha with rfl | ⟨wa, hwa, rfl⟩
    · rcases kind b hb with rfl | ⟨w, hw, rfl⟩
      · exact Or.inr (Or.inl subset_rfl)
      · exact Or.inr (Or.inr (Finset.singleton_subset_iff.mpr hw))
    · rcases kind b hb with rfl | ⟨wb, hwb, rfl⟩
      · exact Or.inr (Or.inl (Finset.singleton_subset_iff.mpr hwa))
      · by_cases he : wa = wb
        · subst wb
          exact Or.inr (Or.inl subset_rfl)
        · exact Or.inl (by simpa)

private theorem star_binary {u : ℕ} {s : Side} (ho : u ∉ s) (hs : s.Nonempty) (hsmall : s.card ≤ 2) :
    binary (starClade s) := by
  intro t ht hsize
  rcases Finset.mem_insert.mp ht with he | he
  · subst t
    have ht' := star_topology ho hs
    have hp := ht'.2.2.2.2.2 s (Finset.mem_insert_self _ _) hsize
    have hsubset : parts s (starClade s) ⊆ singletons s := by
      intro a ha
      obtain ⟨ha, hass, _⟩ := Finset.mem_filter.mp ha
      exact (Finset.mem_insert.mp ha).resolve_left (Finset.ssubset_iff_subset_ne.mp hass).2
    have hle := (Finset.card_le_card hsubset).trans (Finset.card_image_le : (singletons s).card ≤ s.card)
    have hge := hp.1
    omega
  · obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp he
    simp at hsize

private theorem topology_small_star {u : ℕ} {s : Side} {h : Hierarchy} (ho : u ∉ s)
    (ht : topology (insert u s) u h) (hsmall : s.card ≤ 2) : h = starClade s := by
  have root : s ∈ h := by simpa only [erase_fresh_insert ho] using ht.2.1
  ext t
  constructor
  · intro ht'
    by_cases hEq : t = s
    · exact Finset.mem_insert.mpr (Or.inl hEq)
    · have hbound := ht.2.2.1 t ht'
      have hts : t ⊆ s := by simpa only [erase_fresh_insert ho] using hbound.2
      have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hts,hEq⟩)
      have htpos := hbound.1.card_pos
      obtain ⟨q,he⟩ := Finset.card_eq_one.mp (by omega : t.card = 1)
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
        ⟨q,hts (he.symm ▸ Finset.mem_singleton_self _),he.symm⟩)
  · intro ht'
    rcases Finset.mem_insert.mp ht' with rfl | ht'
    · exact root
    · obtain ⟨q,hqs,rfl⟩ := Finset.mem_image.mp ht'
      exact ht.2.2.2.1 q (by rwa [erase_fresh_insert ho])

private def padding (s : Side) (joined : Bool) : Hierarchy :=
  if joined then {s} else singletons s

private def spineParts (s d : Side) (joined : Bool) : Hierarchy :=
  insert s (padding d joined)

private theorem padding_facts {d : Side} (hd : d.Nonempty) (joined : Bool) :
    directionPartition d (padding d joined) := by
  cases joined
  · refine ⟨?_, ?_, ?_⟩
    · intro t ht
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp ht
      simp
    · ext t
      constructor
      · intro ht
        obtain ⟨a,ha,hta⟩ := Finset.mem_biUnion.mp ht
        obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ha
        exact (Finset.mem_singleton.mp hta).symm ▸ hu
      · intro ht
        exact Finset.mem_biUnion.mpr ⟨{t},Finset.mem_image.mpr ⟨t,ht,rfl⟩, by simp⟩
    · intro a ha b hb hne
      obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hb
      have ht : t ≠ u := fun he => hne (congrArg (fun z => ({z} : Side)) he)
      simpa
  · refine ⟨?_, ?_, ?_⟩
    · intro t ht
      exact (Finset.mem_singleton.mp ht).symm ▸ hd
    · simp [padding]
    · intro a ha b hb he
      have hand := (Finset.mem_singleton.mp ha).trans (Finset.mem_singleton.mp hb).symm
      exact False.elim (he hand)

private theorem spineParts_partition {s d : Side} (hs : s.Nonempty) (hd : d.Nonempty)
    (hdis : Disjoint s d) (joined : Bool) : partitions (s ∪ d) (spineParts s d joined) := by
  have hp := padding_facts hd joined
  have hsNot : s ∉ padding d joined := by
    intro hm
    obtain ⟨t,ht⟩ := hs
    exact Finset.disjoint_left.mp hdis ht (direction_subset hp hm ht)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [spineParts, Finset.card_insert_of_notMem hsNot]
    obtain ⟨t,ht⟩ := hd
    obtain ⟨a,ha,_⟩ := direction_at hp t ht
    have hc := Finset.card_pos.mpr ⟨a,ha⟩
    omega
  · intro he
    rcases Finset.mem_insert.mp he with he | he
    · exact Finset.not_nonempty_empty (he.symm ▸ hs)
    · exact Finset.not_nonempty_empty (hp.1 ∅ he)
  · unfold spineParts
    rw [Finset.biUnion_insert, hp.2.1]
    rfl
  · intro a ha b hb hne
    rcases Finset.mem_insert.mp ha with he | ha
    · rcases Finset.mem_insert.mp hb with hb | hb
      · exact False.elim (hne (he.trans hb.symm))
      · exact he.symm ▸ hdis.mono_right (direction_subset hp hb)
    · rcases Finset.mem_insert.mp hb with he | hb
      · exact he.symm ▸ hdis.symm.mono_left (direction_subset hp ha)
      · exact hp.2.2 a ha b hb hne

private theorem spineParts_card {s d : Side} (hs : s.Nonempty) (hd : d.Nonempty)
    (hdis : Disjoint s d) (joined : Bool) :
    (spineParts s d joined).card = 1 + if joined then 1 else d.card := by
  have hnot : s ∉ padding d joined := by
    intro hm
    obtain ⟨t,ht⟩ := hs
    exact Finset.disjoint_left.mp hdis ht (direction_subset (padding_facts hd joined) hm ht)
  unfold spineParts
  rw [Finset.card_insert_of_notMem hnot, Nat.add_comm]
  cases joined
  · have inj : Function.Injective (fun t : ℕ => ({t} : Side)) := by
      intro a b he
      change ({a} : Side) = {b} at he
      have h : a ∈ ({b} : Side) := he ▸ Finset.mem_singleton_self a
      exact Finset.mem_singleton.mp h
    simp [padding, singletons, Finset.card_image_of_injective _ inj]
  · simp [padding]

private theorem spine_removed {u v : ℕ} {a b : List ℕ} (hs : spineValid u v a b) (i j : ℕ) :
    (spineTaxa u v a b).erase u \ spineTail v a b i j =
      (a.take i).toFinset ∪ (b.take j).toFinset := by
  obtain ⟨_,_,_,hva,hvb,ha,hb,hd⟩ := spine_valid_fields hs
  have hA : List.Disjoint (a.take i) (a.drop i) := by
    apply List.disjoint_of_nodup_append
    rwa [List.take_append_drop]
  have hB : List.Disjoint (b.take j) (b.drop j) := by
    apply List.disjoint_of_nodup_append
    rwa [List.take_append_drop]
  rw [spine_root hs]
  ext t
  simp only [spineTail, Finset.mem_sdiff, List.drop_zero, Finset.mem_insert, Finset.mem_union, List.mem_toFinset]
  constructor
  · rintro ⟨ht | ht | ht, hn⟩
    · exact False.elim (hn (Or.inl ht))
    · have he : t ∈ a.take i ++ a.drop i := by simpa only [List.take_append_drop] using ht
      rcases List.mem_append.mp he with he | he
      · exact Or.inl he
      · exact False.elim (hn (Or.inr (Or.inl he)))
    · have he : t ∈ b.take j ++ b.drop j := by simpa only [List.take_append_drop] using ht
      rcases List.mem_append.mp he with he | he
      · exact Or.inr he
      · exact False.elim (hn (Or.inr (Or.inr he)))
  · rintro (ht | ht)
    · have hmem := List.mem_of_mem_take ht
      refine ⟨Or.inr (Or.inl hmem), ?_⟩
      rintro (he | hdrop | hdrop)
      · exact hva (he ▸ hmem)
      · exact List.disjoint_left.mp hA ht hdrop
      · exact List.disjoint_left.mp hd hmem (List.mem_of_mem_drop hdrop)
    · have hmem := List.mem_of_mem_take ht
      refine ⟨Or.inr (Or.inr hmem), ?_⟩
      rintro (he | hdrop | hdrop)
      · exact hvb (he ▸ hmem)
      · exact List.disjoint_left.mp hd (List.mem_of_mem_drop hdrop) hmem
      · exact List.disjoint_left.mp hB ht hdrop

private theorem spine_removed_card {u v : ℕ} {a b : List ℕ} (hs : spineValid u v a b)
    {i j : ℕ} (hi : i ≤ a.length) (hj : j ≤ b.length) :
    ((spineTaxa u v a b).erase u \ spineTail v a b i j).card = i+j := by
  obtain ⟨_,_,_,_,_,ha,hb,hd⟩ := spine_valid_fields hs
  have dis : Disjoint (a.take i).toFinset (b.take j).toFinset := by
    rw [Finset.disjoint_left]
    intro t htA htB
    exact List.disjoint_left.mp hd (List.mem_of_mem_take (List.mem_toFinset.mp htA))
      (List.mem_of_mem_take (List.mem_toFinset.mp htB))
  rw [spine_removed hs, Finset.card_union_of_disjoint dis,
    List.toFinset_card_of_nodup (ha.sublist (List.take_sublist _ _)),
    List.toFinset_card_of_nodup (hb.sublist (List.take_sublist _ _)),
    List.length_take, List.length_take, min_eq_left hi, min_eq_left hj]

private theorem shape_of_small_padding {root s : Side} {c : Hierarchy}
    (hp : partitions root c) (hs : s ∈ c) (hsize : (root \ s).card ≤ 2) :
    ∃ joined : Bool, c = spineParts s (root \ s) joined ∧ (joined = true → (root \ s).card = 2) := by
  let rest := root \ s
  have hp' : directionPartition root c :=
    ⟨fun a ha => Finset.ne_empty_iff_nonempty.mp (fun he => hp.2.1 (he ▸ ha)), hp.2.2⟩
  have strict := (partition_member hp hs).2
  have hd : rest.Nonempty := by
    obtain ⟨t,ht,hts⟩ := Finset.exists_of_ssubset strict
    exact ⟨t,Finset.mem_sdiff.mpr ⟨ht,hts⟩⟩
  have hpos := hd.card_pos
  have hsize' : rest.card ≤ 2 := hsize
  by_cases ht : rest ∈ c
  · have hc : c = {s,rest} := by
      ext d
      constructor
      · intro hm
        by_cases he : d = s
        · exact Finset.mem_insert.mpr (Or.inl he)
        · have hsub : d ⊆ rest := other_direction_subset hp' hs hm he
          obtain ⟨q,hq⟩ := hp'.1 d hm
          exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (direction_at_unique hp' hm ht hq (hsub hq)))
      · intro hm
        rcases Finset.mem_insert.mp hm with rfl | hm
        · exact hs
        · exact (Finset.mem_singleton.mp hm).symm ▸ ht
    by_cases htwo : rest.card = 2
    · exact ⟨true, hc, fun _ => htwo⟩
    · obtain ⟨a, he⟩ := Finset.card_eq_one.mp (by omega : rest.card = 1)
      refine ⟨false, ?_, by simp⟩
      have hpad : singletons rest = {rest} := by simp [singletons,he]
      change c = insert s (singletons rest)
      rw [hpad]
      exact hc
  · have one (d : Side) (hm : d ∈ c) (hne : d ≠ s) : ∃ t ∈ rest, d = {t} := by
      have hsub : d ⊆ rest := other_direction_subset hp' hs hm hne
      have hlt := Finset.card_lt_card
        (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun he => ht (he ▸ hm)⟩)
      have hn := (hp'.1 d hm).card_pos
      obtain ⟨t,he⟩ := Finset.card_eq_one.mp (by omega : d.card = 1)
      exact ⟨t,hsub (he.symm ▸ Finset.mem_singleton_self _),he⟩
    refine ⟨false, ?_, by simp⟩
    change c = insert s (singletons rest)
    ext d
    constructor
    · intro hm
      by_cases he : d = s
      · exact Finset.mem_insert.mpr (Or.inl he)
      · obtain ⟨t,ht',he⟩ := one d hm he
        exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨t,ht',he.symm⟩)
    · intro hm
      rcases Finset.mem_insert.mp hm with rfl | hm
      · exact hs
      · obtain ⟨t,ht',rfl⟩ := Finset.mem_image.mp hm
        obtain ⟨d,hd,htd⟩ := direction_at hp' t (Finset.mem_sdiff.mp ht').1
        have hne : d ≠ s := fun he => (Finset.mem_sdiff.mp ht').2 (he ▸ htd)
        obtain ⟨q,_,he⟩ := one d hd hne
        have hEq := Finset.mem_singleton.mp (he ▸ htd)
        simpa [he,hEq] using hd

private theorem spineTail_subset_root {u v : ℕ} {a b : List ℕ} (hs : spineValid u v a b) (i j : ℕ) :
    spineTail v a b i j ⊆ (spineTaxa u v a b).erase u := by
  rw [spine_root hs, ← fold_two_tails, ← fold_two_tails]
  exact Finset.union_subset_union (tailSet_subset _ _ _) (tailSet_subset _ _ _)

private def graftSpine (u v : ℕ) (a b : List ℕ) (i j : ℕ) (joined : Bool)
    (tail : Hierarchy) : Hierarchy :=
  let root := (spineTaxa u v a b).erase u
  let child := spineTail v a b i j
  glue root (spineParts child (root \ child) joined) (fun d =>
    if d.val = child then tail else starClade d.val)

set_option maxHeartbeats 1000000 in
private theorem graftSpine_verified {u v : ℕ} {a b : List ℕ} {mode joined : Bool}
    (hs : spineValid u v a b) {i j : ℕ} (hi : i ≤ a.length) (hj : j ≤ b.length)
    (hi1 : i ≤ 1) (hj1 : j ≤ 1) (hmv : 0 < i+j)
    (hbin : mode = true → i+j = 2 → joined = true)
    {tail : Hierarchy} (hm : tail ∈ spineParents u v (a.drop i) (b.drop j) mode) :
    graftSpine u v a b i j joined tail ∈ spineParents u v a b mode ∧
      parts ((spineTaxa u v a b).erase u) (graftSpine u v a b i j joined tail) =
        spineParts (spineTail v a b i j) ((spineTaxa u v a b).erase u \ spineTail v a b i j) joined ∧
      atClade (graftSpine u v a b i j joined tail) (spineTail v a b i j) = tail := by
  let root := (spineTaxa u v a b).erase u
  let child := spineTail v a b i j
  let rest := root \ child
  let c := spineParts child rest joined
  let kids (d : c) := if d.val = child then tail else starClade d.val
  have hno : u ∉ root := Finset.notMem_erase _ _
  have hrc : child ⊆ root := spineTail_subset_root hs i j
  have hcup : child ∪ rest = root := Finset.union_sdiff_of_subset hrc
  have hrcard : rest.card = i+j := spine_removed_card hs hi hj
  have hcNon : child.Nonempty := ⟨v,Finset.mem_insert_self _ _⟩
  have hrNon : rest.Nonempty := Finset.card_pos.mp (hrcard.symm ▸ hmv)
  have hdis : Disjoint child rest := Finset.disjoint_sdiff
  have hc : child ∈ c := Finset.mem_insert_self _ _
  have hp : partitions root c := hcup ▸ spineParts_partition hcNon hrNon hdis joined
  obtain ⟨ht, hb, _, _⟩ := spineParent_mem.mp hm
  have well (d : c) : topology (insert u d.val) u (kids d) := by
    by_cases he : d.val = child
    · change topology (insert u child) u tail at ht
      simpa only [kids, he, ite_true] using ht
    · have hp' := partition_member hp d.property
      have na : u ∉ d.val := fun h => hno ((Finset.ssubset_iff_subset_ne.mp hp'.2).1 h)
      simpa only [kids, ite_eq_right he] using star_topology na hp'.1
  have hmode (hmode : mode = true) : c.card = 2 ∧ ∀ d : c, binary (kids d) := by
    constructor
    · change (spineParts child rest joined).card = 2
      rw [spineParts_card hcNon hrNon hdis, hrcard]
      by_cases ht : joined = true
      · simp [ht]
      · have hz : i+j ≠ 2 := fun he => ht (hbin hmode he)
        have hh : i+j = 1 := by omega
        simp [ht,hh]
    · intro d
      by_cases he : d.val = child
      · simpa only [kids, he, ite_true] using hb hmode
      · have hp' := partition_member hp d.property
        have na : u ∉ d.val := fun h => hno ((Finset.ssubset_iff_subset_ne.mp hp'.2).1 h)
        have hpad : d.val ∈ padding rest joined := (Finset.mem_insert.mp d.property).resolve_left he
        have hsize := Finset.card_le_card (direction_subset (padding_facts hrNon joined) hpad)
        rw [hrcard] at hsize
        simpa only [kids, ite_eq_right he] using star_binary na hp'.1 (by omega)
  have kids_child : kids ⟨child,hc⟩ = tail := by change (if child = child then tail else _) = _; simp
  change glue root c kids ∈ spineParents u v a b mode ∧ parts root (glue root c kids) = c ∧
    atClade (glue root c kids) child = tail
  refine ⟨spine_glue hs hi1 hj1 hp hc kids well hmode (by rwa [kids_child]),
    parts_glue hno hp well, ?_⟩
  exact (atClade_glue hno hp well ⟨child,hc⟩).trans kids_child

private theorem spine_graft_view {u v : ℕ} {a b : List ℕ} {mode : Bool} {h : Hierarchy}
    (hs : spineValid u v a b) (hp : h ∈ spineParents u v a b mode)
    (hsize : 0 < a.length+b.length) :
    ∃ (i j : ℕ) (joined : Bool), i ≤ a.length ∧ j ≤ b.length ∧ i ≤ 1 ∧ j ≤ 1 ∧ 0 < i+j ∧
      (joined = true → i+j = 2) ∧ (mode = true → i+j = 2 → joined = true) ∧
      ∃ tail ∈ spineParents u v (a.drop i) (b.drop j) mode, h = graftSpine u v a b i j joined tail := by
  obtain ⟨ht,hbin,ha,hb⟩ := spineParent_mem.mp hp
  obtain ⟨c,hc,_,i,hi,j,hj,hi1,hj1,hmv,he⟩ := spine_next hs ht ha hb hsize
  subst c
  let root := (spineTaxa u v a b).erase u
  let child := spineTail v a b i j
  let rest := root \ child
  have hpos : 1 < root.card := by rw [spine_root_card hs]; omega
  have hpart := ht.2.2.2.2.2 root ht.2.1 hpos
  have restCard : rest.card = i+j := spine_removed_card hs hi hj
  obtain ⟨joined, hparts, hjoin⟩ := shape_of_small_padding hpart hc (by rw [restCard]; omega)
  have hrc : child ⊆ root := spineTail_subset_root hs i j
  have hcNon : child.Nonempty := ⟨v,Finset.mem_insert_self _ _⟩
  have hrNon : rest.Nonempty := Finset.card_pos.mp (restCard.symm ▸ hmv)
  have hdis : Disjoint child rest := Finset.disjoint_sdiff
  have hjoined (hm : mode = true) (htwo : i+j = 2) : joined = true := by
    have hb := hbin hm root ht.2.1 hpos
    rw [hparts, spineParts_card hcNon hrNon hdis, restCard, htwo] at hb
    cases joined <;> simp_all
  have hu : u ∈ spineTaxa u v a b := Finset.mem_insert_self _ _
  have htop : topology (insert u root) u h := (Finset.insert_erase hu).symm ▸ ht
  have hcH : child ∈ h := (Finset.mem_filter.mp hc).1
  let tail := atClade h child
  refine ⟨i,j,joined,hi,hj,hi1,hj1,hmv,
    fun he => restCard.symm.trans (hjoin he),hjoined,tail,spine_clip hs hp hi hj hcH,?_⟩
  have hrecon := local_glue_root (Finset.notMem_erase u _) htop
  change h = glue root (spineParts child rest joined)
    (fun d => if d.val = child then tail else starClade d.val)
  rw [← hparts]
  -- Only the child on the spine can have more than two leaves.
  have layout (d : parts root h) :
      (if d.val = child then tail else starClade d.val) = atClade h d.val := by
    by_cases he : d.val = child
    · simp [he,tail]
    · have p : directionPartition root (parts root h) :=
        ⟨fun a ha => (ht.2.2.1 a (Finset.mem_filter.mp ha).1).1, hpart.2.2⟩
      have hsub := other_direction_subset p hc d.property he
      have hsize := (Finset.card_le_card hsub).trans (by rw [restCard]; omega : rest.card ≤ 2)
      have hD := (Finset.mem_filter.mp d.property).1
      have hn : u ∉ d.val := fun hm => Finset.notMem_erase u _ ((ht.2.2.1 d.val hD).2 hm)
      simpa only [ite_eq_right he] using (topology_small_star hn (topology_atClade ht hD) hsize).symm
  exact hrecon.symm.trans (congrArg (glue root (parts root h)) (funext layout).symm)

private def joinedStep {mode : Bool} : GridWords.Step (diagonal mode) → Bool
  | .diagonal k => decide (k.val = 0)
  | _ => false

private theorem positive_diagonal (mode : Bool) : 0 < diagonal mode := by cases mode <;> simp [diagonal]

private theorem step_shape {mode : Bool} (step : GridWords.Step (diagonal mode)) :
    let i := (GridWords.advance step).1
    let j := (GridWords.advance step).2
    i ≤ 1 ∧ j ≤ 1 ∧ 0 < i+j ∧ (joinedStep step = true → i+j = 2) ∧
      (mode = true → i+j = 2 → joinedStep step = true) := by
  cases step with
  | left => simp [GridWords.advance, joinedStep]
  | right => simp [GridWords.advance, joinedStep]
  | diagonal k =>
    simp only [GridWords.advance, Prod.fst, Prod.snd, joinedStep, Nat.le_refl, Nat.reduceAdd,
      Nat.ofNat_pos, decide_eq_true_eq, true_and, implies_true]
    intro hm
    subst mode
    have hk := k.isLt
    norm_num [diagonal] at hk
    omega

private theorem step_from_shape {mode joined : Bool} {i j : ℕ}
    (hi : i ≤ 1) (hj : j ≤ 1) (hpos : 0 < i+j)
    (hjoin : joined = true → i+j = 2) (hbin : mode = true → i+j = 2 → joined = true) :
    ∃ step : GridWords.Step (diagonal mode), GridWords.advance step = (i,j) ∧ joinedStep step = joined := by
  have hi' : i = 0 ∨ i = 1 := by omega
  have hj' : j = 0 ∨ j = 1 := by omega
  rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl
  · omega
  · have he : joined = false := by cases joined <;> simp_all
    exact ⟨.right,rfl,he.symm⟩
  · have he : joined = false := by cases joined <;> simp_all
    exact ⟨.left,rfl,he.symm⟩
  · cases joined with
    | true =>
      exact ⟨.diagonal ⟨0,positive_diagonal mode⟩, rfl, by simp [joinedStep]⟩
    | false =>
      have hm : mode = false := by cases mode <;> simp_all
      exact ⟨.diagonal ⟨1,by simp [diagonal,hm]⟩, rfl, by simp [joinedStep]⟩

private theorem step_ext {mode : Bool} {a b : GridWords.Step (diagonal mode)}
    (hpos : GridWords.advance a = GridWords.advance b) (hm : joinedStep a = joinedStep b) : a = b := by
  cases a <;> cases b <;> simp [GridWords.advance, joinedStep] at hpos hm ⊢
  rename_i k l
  have hkl : (k.val = 0) ↔ (l.val = 0) := by simpa using hm
  apply Fin.ext
  have hk := k.isLt
  have hl := l.isLt
  cases mode <;> simp [diagonal] at hk hl <;> omega

set_option maxHeartbeats 1300000 in
private theorem graftSpine_injective {u v : ℕ} {a b : List ℕ} {mode : Bool}
    (hs : spineValid u v a b) (d e : GridWords.Step (diagonal mode))
    (di : (GridWords.advance d).1 ≤ a.length) (dj : (GridWords.advance d).2 ≤ b.length)
    (ei : (GridWords.advance e).1 ≤ a.length) (ej : (GridWords.advance e).2 ≤ b.length)
    {tail₁ tail₂ : Hierarchy}
    (h₁ : tail₁ ∈ spineParents u v (a.drop (GridWords.advance d).1) (b.drop (GridWords.advance d).2) mode)
    (h₂ : tail₂ ∈ spineParents u v (a.drop (GridWords.advance e).1) (b.drop (GridWords.advance e).2) mode)
    (he : graftSpine u v a b (GridWords.advance d).1 (GridWords.advance d).2 (joinedStep d) tail₁ =
      graftSpine u v a b (GridWords.advance e).1 (GridWords.advance e).2 (joinedStep e) tail₂) :
    d = e ∧ tail₁ = tail₂ := by
  obtain ⟨di1,dj1,dp,djoin,dbin⟩ := step_shape d
  obtain ⟨ei1,ej1,ep,ejoin,ebin⟩ := step_shape e
  have hd := graftSpine_verified hs di dj di1 dj1 dp dbin h₁
  have hf := graftSpine_verified hs ei ej ei1 ej1 ep ebin h₂
  let i := (GridWords.advance d).1
  let j := (GridWords.advance d).2
  let k := (GridWords.advance e).1
  let l := (GridWords.advance e).2
  let root := (spineTaxa u v a b).erase u
  let lhs := graftSpine u v a b i j (joinedStep d) tail₁
  have heq : lhs = graftSpine u v a b k l (joinedStep e) tail₂ := he
  let P := parts root lhs
  let sd := spineTail v a b i j
  let se := spineTail v a b k l
  have hdP : sd ∈ P := by change _ ∈ parts _ _; rw [hd.2.1]; exact Finset.mem_insert_self _ _
  have heP : se ∈ P := by change _ ∈ parts _ _; rw [heq,hf.2.1]; exact Finset.mem_insert_self _ _
  have hlarge : 1 < root.card := by rw [spine_root_card hs]; omega
  have hlo := (spineParent_mem.mp hd.1).1
  have hpart := hlo.2.2.2.2.2 root hlo.2.1 hlarge
  have hp : directionPartition root P :=
    ⟨fun a ha => (hlo.2.2.1 a (Finset.mem_filter.mp ha).1).1, hpart.2.2⟩
  have hdEq : sd = se := direction_at_unique hp hdP heP (Finset.mem_insert_self _ _) (Finset.mem_insert_self _ _)
  obtain ⟨_,_,_,hva,hvb,ha,hb,hdis⟩ := spine_valid_fields hs
  have eqA : tailSet v a i = tailSet v a k := by
    rw [← tail_project_left hdis i j, ← tail_project_left hdis k l]
    exact congrArg (· ∩ tailSet v a 0) hdEq
  have eqB : tailSet v b j = tailSet v b l := by
    rw [← tail_project_right hdis i j, ← tail_project_right hdis k l]
    exact congrArg (· ∩ tailSet v b 0) hdEq
  have ieq : i = k := by
    have hc := congrArg Finset.card eqA
    rw [tailSet_card v a i ha hva, tailSet_card v a k ha hva] at hc
    change i ≤ a.length at di
    change k ≤ a.length at ei
    omega
  have jeq : j = l := by
    have hc := congrArg Finset.card eqB
    rw [tailSet_card v b j hb hvb, tailSet_card v b l hb hvb] at hc
    change j ≤ b.length at dj
    change l ≤ b.length at ej
    omega
  have moveEq : GridWords.advance d = GridWords.advance e := Prod.ext ieq jeq
  have padEq : joinedStep d = joinedStep e := by
    by_cases htwo : i+j=2
    · let rest := root \ sd
      have hcard : rest.card = 2 := (spine_removed_card hs di dj).trans htwo
      have hsd : sd.Nonempty := ⟨v,Finset.mem_insert_self _ _⟩
      have hrest : rest.Nonempty := Finset.card_pos.mp (by omega)
      have hcut : Disjoint sd rest := Finset.disjoint_sdiff
      have eq : spineParts sd rest (joinedStep d) = spineParts sd rest (joinedStep e) := by
        have hf' : parts root (graftSpine u v a b k l (joinedStep e) tail₂) =
            spineParts se (root \ se) (joinedStep e) := hf.2.1
        rw [← hdEq] at hf'
        exact hd.2.1.symm.trans ((congrArg (parts root) he).trans hf')
      have hc := congrArg Finset.card eq
      rw [spineParts_card hsd hrest hcut, spineParts_card hsd hrest hcut, hcard] at hc
      cases h₁ : joinedStep d <;> cases h₂ : joinedStep e <;> simp_all
    · have dno : joinedStep d ≠ true := fun h => htwo (djoin h)
      have eno : joinedStep e ≠ true := fun h => htwo (by
        rw [ieq, jeq]
        exact ejoin h)
      cases hd : joinedStep d <;> cases he : joinedStep e <;> simp_all
  refine ⟨step_ext moveEq padEq, ?_⟩
  exact hd.2.2.symm.trans
    ((by rw [heq, hdEq] : atClade lhs sd = atClade (graftSpine u v a b k l (joinedStep e) tail₂) se).trans hf.2.2)

private def spineDecode (u v : ℕ) (mode : Bool) :
    List (GridWords.Step (diagonal mode)) → List ℕ → List ℕ → Hierarchy
  | [], a, b => starClade ((spineTaxa u v a b).erase u)
  | step :: w, a, b =>
    let i := (GridWords.advance step).1
    let j := (GridWords.advance step).2
    graftSpine u v a b i j (joinedStep step) (spineDecode u v mode w (a.drop i) (b.drop j))

private theorem spine_base {u v : ℕ} {mode : Bool} (hs : spineValid u v [] []) :
    spineParents u v [] [] mode = {spineDecode u v mode [] [] []} := by
  let x := spineTaxa u v [] []
  let root := x.erase u
  have ho : u ∉ root := Finset.notMem_erase _ _
  have hua : u ∈ x := Finset.mem_insert_self _ _
  have he : root = {v} := by change (spineTaxa u v [] []).erase u = _; rw [spine_root hs]; simp [spineTail]
  have hn : root.Nonempty := by rw [he]; exact Finset.singleton_nonempty _
  have hc : root.card ≤ 2 := by rw [he]; simp
  ext h
  constructor
  · intro hh
    have htop := (spineParent_mem.mp hh).1
    exact Finset.mem_singleton.mpr (topology_small_star ho ((Finset.insert_erase hua).symm ▸ htop) hc)
  · intro hh
    have hEq : h = starClade root := Finset.mem_singleton.mp hh
    have ht : topology x u h := hEq.symm ▸ ((Finset.insert_erase hua) ▸ star_topology ho hn)
    have both : displays h (spineSource u v []) := by
      apply spine_displays_of_cuts ht
      intro i hi
      have heq : i = 0 := by simpa using hi
      subst i
      refine ⟨root, ht.2.1, ?_⟩
      rw [he]
      simp [tailSet]
    exact spineParent_mem.mpr ⟨ht, fun _ => hEq.symm ▸ star_binary ho hn hc, both, both⟩

private theorem word_tail_shape {mode : Bool} {a b : List ℕ}
    {step : GridWords.Step (diagonal mode)} {w : List (GridWords.Step (diagonal mode))}
    (hp : GridWords.position (step :: w) = (a.length, b.length)) :
    let i := (GridWords.advance step).1
    let j := (GridWords.advance step).2
    i ≤ a.length ∧ j ≤ b.length ∧ GridWords.position w = ((a.drop i).length, (b.drop j).length) := by
  have h₁ := congrArg Prod.fst hp
  have h₂ := congrArg Prod.snd hp
  change (GridWords.advance step).1 + (GridWords.position w).1 = a.length at h₁
  change (GridWords.advance step).2 + (GridWords.position w).2 = b.length at h₂
  refine ⟨by omega, by omega, Prod.ext ?_ ?_⟩ <;>
    simp only [Prod.fst, Prod.snd, List.length_drop] <;> omega

private theorem spineDecode_mem {u v : ℕ} {mode : Bool} {a b : List ℕ}
    {w : List (GridWords.Step (diagonal mode))} (hs : spineValid u v a b)
    (hp : GridWords.position w = (a.length,b.length)) :
    spineDecode u v mode w a b ∈ spineParents u v a b mode := by
  induction w generalizing a b with
  | nil =>
    have ha : a = [] := List.eq_nil_of_length_eq_zero (congrArg Prod.fst hp).symm
    have hb : b = [] := List.eq_nil_of_length_eq_zero (congrArg Prod.snd hp).symm
    subst a b
    rw [spine_base (mode := mode) hs]
    exact Finset.mem_singleton_self _
  | cons step w ih =>
    obtain ⟨hi,hj,hpos⟩ := word_tail_shape hp
    obtain ⟨hi1,hj1,hmv,_,hbin⟩ := step_shape step
    have hsub := ih (spine_valid_drop hs _ _) hpos
    exact (graftSpine_verified hs hi hj hi1 hj1 hmv hbin hsub).1

private theorem spineDecode_surj {u v : ℕ} {mode : Bool} {a b : List ℕ} {h : Hierarchy}
    (hs : spineValid u v a b) (hh : h ∈ spineParents u v a b mode) :
    ∃ w : List (GridWords.Step (diagonal mode)), GridWords.position w = (a.length,b.length) ∧
      spineDecode u v mode w a b = h := by
  by_cases hsize : 0 < a.length + b.length
  · obtain ⟨i,j,join,hi,hj,hi1,hj1,hmv,hjoin,hbin,tail,hTail,he⟩ := spine_graft_view hs hh hsize
    obtain ⟨step,hMove,hMark⟩ := step_from_shape hi1 hj1 hmv hjoin hbin
    obtain ⟨w,hw,hdecode⟩ := spineDecode_surj (spine_valid_drop hs i j) hTail
    refine ⟨step :: w, ?_, ?_⟩
    · simp only [GridWords.position, hMove, hw, Prod.fst, Prod.snd, List.length_drop, Prod.ext_iff]
      omega
    · unfold spineDecode
      rw [hMove, hMark]
      change graftSpine u v a b i j join (spineDecode u v mode w (a.drop i) (b.drop j)) = h
      rw [hdecode]
      exact he.symm
  · have ha : a = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hb : b = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst a b
    rw [spine_base hs] at hh
    exact ⟨[], rfl, (Finset.mem_singleton.mp hh).symm⟩
termination_by a.length + b.length
decreasing_by simp_wf; omega

private theorem position_sum_positive {c : ℕ} (s : GridWords.Step c) (w : List (GridWords.Step c)) :
    0 < (GridWords.position (s :: w)).1 + (GridWords.position (s :: w)).2 := by
  cases s <;> simp [GridWords.position, GridWords.advance] <;> omega

private theorem spineDecode_inj {u v : ℕ} {mode : Bool} {a b : List ℕ}
    {w t : List (GridWords.Step (diagonal mode))}
    (hs : spineValid u v a b) (hw : GridWords.position w = (a.length,b.length))
    (ht : GridWords.position t = (a.length,b.length))
    (he : spineDecode u v mode w a b = spineDecode u v mode t a b) : w = t := by
  induction w generalizing a b t with
  | nil =>
    cases t with
    | nil => rfl
    | cons e t =>
      have hp := position_sum_positive e t
      rw [ht, ← hw] at hp
      exact False.elim (by simpa [GridWords.position] using hp)
  | cons d w ih =>
    cases t with
    | nil =>
      have hp := position_sum_positive d w
      rw [hw, ← ht] at hp
      exact False.elim (by simpa [GridWords.position] using hp)
    | cons e t =>
      obtain ⟨di,dj,hd⟩ := word_tail_shape hw
      obtain ⟨ei,ej,he'⟩ := word_tail_shape ht
      have hleft := spineDecode_mem (spine_valid_drop hs _ _) hd
      have hright := spineDecode_mem (spine_valid_drop hs _ _) he'
      have hd' := graftSpine_injective hs d e di dj ei ej hleft hright he
      obtain ⟨rfl, htail⟩ := hd'
      exact congrArg (d :: ·) (ih (spine_valid_drop hs _ _) hd he' htail)

private noncomputable def spineWordEquiv {u v : ℕ} {a b : List ℕ} {mode : Bool}
    (hs : spineValid u v a b) :
    GridWords.paths (diagonal mode) a.length b.length ≃ spineParents u v a b mode :=
  Equiv.ofBijective (fun w => ⟨spineDecode u v mode w.val a b,
    spineDecode_mem hs (GridWords.mem_paths.mp w.property)⟩)
    ⟨fun w t h => Subtype.ext (spineDecode_inj hs (GridWords.mem_paths.mp w.property)
      (GridWords.mem_paths.mp t.property) (congrArg Subtype.val h)),
      fun h => by
        obtain ⟨w,hpos,he⟩ := spineDecode_surj hs h.property
        exact ⟨⟨w, GridWords.mem_paths.mpr hpos⟩,Subtype.ext he⟩⟩

theorem spine_count (u v : ℕ) (a b : List ℕ) (mode : Bool)
    (hs : spineValid u v a b) :
    (parents (spineTaxa u v a b) u (spineInputs u v a b) mode).card =
    delannoy (diagonal mode) a.length b.length := by
  calc
    _ = Fintype.card (spineParents u v a b mode) := (Fintype.card_coe _).symm
    _ = Fintype.card (GridWords.paths (diagonal mode) a.length b.length) :=
      Fintype.card_congr (spineWordEquiv (mode := mode) hs).symm
    _ = _ := by rw [Fintype.card_coe, GridWords.card_paths]

private def delTerm (c p q k : ℕ) : ℕ := Nat.choose p k * Nat.choose q k * (1+c)^k

private def delSum (c p q n : ℕ) : ℕ := ∑ k ∈ Finset.range n, delTerm c p q k

private theorem delSum_extend (c p q n : ℕ) (h : min p q + 1 ≤ n) :
    delSum c p q n = delSum c p q (min p q + 1) := by
  unfold delSum
  symm
  apply Finset.sum_subset (Finset.range_mono h)
  intro k _ hk
  have hk' : min p q < k := by simp only [Finset.mem_range] at hk; omega
  rcases le_total p q with hp | hq
  · rw [min_eq_left hp] at hk'
    simp [delTerm, Nat.choose_eq_zero_of_lt hk']
  · rw [min_eq_right hq] at hk'
    simp [delTerm, Nat.choose_eq_zero_of_lt hk']

private theorem delSum_step (c p q n : ℕ) :
    delSum c (p+1) (q+1) (n+1) + delSum c p q (n+1) =
      delSum c p (q+1) (n+1) + delSum c (p+1) q (n+1) + (1+c)*delSum c p q n := by
  have shift :
      (∑ k ∈ Finset.range n, delTerm c (p+1) (q+1) (k+1)) +
        (∑ k ∈ Finset.range n, delTerm c p q (k+1)) =
      (∑ k ∈ Finset.range n, delTerm c p (q+1) (k+1)) +
        (∑ k ∈ Finset.range n, delTerm c (p+1) q (k+1)) +
        (1+c) * (∑ k ∈ Finset.range n, delTerm c p q k) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    simp only [delTerm, Nat.choose_succ_succ', pow_succ]
    ring
  simp only [delSum, Finset.sum_range_succ', show ∀ a b, delTerm c a b 0 = 1 by
    intro a b; simp [delTerm]]
  omega

theorem delannoy_closed (c p q : ℕ) :
    delannoy c p q = ∑ k ∈ Finset.range (min p q + 1),
      Nat.choose p k * Nat.choose q k * (1+c)^k := by
  change delannoy c p q = delSum c p q (min p q + 1)
  induction p generalizing q with
  | zero => simp [delannoy, delSum, delTerm]
  | succ p ihp =>
    induction q with
    | zero => simp [delannoy, delSum, delTerm]
    | succ q ihq =>
      rw [delannoy, ihp, ihp, ihq]
      have h := delSum_step c p q (p+q+1)
      rw [delSum_extend c (p+1) (q+1) (p+q+2) (by omega),
        delSum_extend c p q (p+q+2) (by omega),
        delSum_extend c p (q+1) (p+q+2) (by omega),
        delSum_extend c (p+1) q (p+q+2) (by omega),
        delSum_extend c p q (p+q+1) (by omega), add_mul, one_mul] at h
      omega

private theorem padding_subset {d t : Side} {joined : Bool} (ht : t ∈ padding d joined) : t ⊆ d := by
  cases joined
  · obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp ht
    exact Finset.singleton_subset_iff.mpr hz
  · have he : t = d := Finset.mem_singleton.mp ht
    rw [he]

private theorem star_member_subset {d t : Side} (ht : t ∈ starClade d) : t ⊆ d := by
  rcases Finset.mem_insert.mp ht with rfl | ht
  · exact subset_rfl
  · obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp ht
    exact Finset.singleton_subset_iff.mpr hz

private theorem mem_graftSpine (u v : ℕ) (a b : List ℕ) (i j : ℕ) (joined : Bool)
    (tail : Hierarchy) (t : Side) :
    t ∈ graftSpine u v a b i j joined tail ↔
      let root := (spineTaxa u v a b).erase u
      let child := spineTail v a b i j
      t = root ∨ t ∈ tail ∨ ∃ d ∈ padding (root \ child) joined, t ∈ starClade d := by
  let root := (spineTaxa u v a b).erase u
  let child := spineTail v a b i j
  let rest := root \ child
  let c := spineParts child rest joined
  let kids (d : c) := if d.val = child then tail else starClade d.val
  change t ∈ glue root c kids ↔ t = root ∨ t ∈ tail ∨ ∃ d ∈ padding rest joined, t ∈ starClade d
  rw [mem_glue]
  apply or_congr_right
  constructor
  · rintro ⟨d, ht⟩
    by_cases he : d.val = child
    · exact Or.inl (by simpa only [kids, ite_eq_left he] using ht)
    · exact Or.inr ⟨d.val, (Finset.mem_insert.mp d.property).resolve_left he,
        by simpa only [kids, ite_eq_right he] using ht⟩
  · rintro (ht | ⟨d, hd, ht⟩)
    · exact ⟨⟨child,Finset.mem_insert_self _ _⟩, by simpa only [kids, ite_eq_left rfl] using ht⟩
    · have he : d ≠ child := fun he =>
        (Finset.mem_sdiff.mp (padding_subset hd (he.symm ▸ Finset.mem_insert_self v _))).2
          (Finset.mem_insert_self _ _)
      exact ⟨⟨d,Finset.mem_insert_of_mem hd⟩, by simpa only [kids, ite_eq_right he] using ht⟩

private theorem spine_graft_endpoint {u v : ℕ} {a b : List ℕ} {i j : ℕ} {joined : Bool}
    {tail : Hierarchy} {t : Side} (hv : v ∈ t) :
    t ∈ graftSpine u v a b i j joined tail ↔ t = (spineTaxa u v a b).erase u ∨ t ∈ tail := by
  rw [mem_graftSpine]
  constructor
  · rintro (he | ht | ⟨d,hd,ht⟩)
    · exact Or.inl he
    · exact Or.inr ht
    · have h := padding_subset hd (star_member_subset ht hv)
      exact False.elim ((Finset.mem_sdiff.mp h).2 (Finset.mem_insert_self _ _))
  · rintro (he | ht)
    · exact Or.inl he
    · exact Or.inr (Or.inl ht)

private theorem spine_graft_internal {u v : ℕ} {a b : List ℕ} {i j : ℕ} {joined : Bool}
    {tail : Hierarchy} {t : Side} (ht : 1 < t.card) :
    t ∈ graftSpine u v a b i j joined tail ↔
      t = (spineTaxa u v a b).erase u ∨ t ∈ tail ∨
        joined = true ∧ t = (spineTaxa u v a b).erase u \ spineTail v a b i j := by
  rw [mem_graftSpine]
  apply or_congr_right
  apply or_congr_right
  cases joined
  · constructor
    · rintro ⟨d,hd,hT⟩
      obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hd
      have hle := Finset.card_le_card (star_member_subset hT)
      simp at hle
      omega
    · simp
  · constructor
    · rintro ⟨d,hd,hT⟩
      have he : d = (spineTaxa u v a b).erase u \ spineTail v a b i j := Finset.mem_singleton.mp hd
      refine ⟨rfl, ?_⟩
      rcases Finset.mem_insert.mp hT with ht' | ht'
      · exact ht'.trans he
      · obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp ht'
        simp at ht
    · rintro ⟨_,rfl⟩
      exact ⟨_,Finset.mem_singleton_self _,Finset.mem_insert_self _ _⟩

private theorem spine_indices_le {u v : ℕ} {a b : List ℕ} (hs : spineValid u v a b)
    {i j k l : ℕ} (hi : i ≤ a.length) (hj : j ≤ b.length) (hk : k ≤ a.length) (hl : l ≤ b.length)
    (h : spineTail v a b i j ⊆ spineTail v a b k l) : k ≤ i ∧ l ≤ j := by
  obtain ⟨_,_,_,hva,hvb,ha,hb,hd⟩ := spine_valid_fields hs
  have hA := Finset.card_le_card (Finset.inter_subset_inter h (subset_rfl : tailSet v a 0 ⊆ tailSet v a 0))
  have hB := Finset.card_le_card (Finset.inter_subset_inter h (subset_rfl : tailSet v b 0 ⊆ tailSet v b 0))
  rw [tail_project_left hd i j, tail_project_left hd k l, tailSet_card v a i ha hva, tailSet_card v a k ha hva] at hA
  rw [tail_project_right hd i j, tail_project_right hd k l, tailSet_card v b j hb hvb, tailSet_card v b l hb hvb] at hB
  omega

private theorem spineTail_drop_eq (v : ℕ) (a b : List ℕ) (i j k l : ℕ) :
    spineTail v (a.drop i) (b.drop j) k l = spineTail v a b (i+k) (j+l) := by
  simp [spineTail, List.drop_drop, Nat.add_comm]

private theorem spineTail_root_iff {u v : ℕ} {a b : List ℕ} (hs : spineValid u v a b)
    {i j : ℕ} (hi : i ≤ a.length) (hj : j ≤ b.length) :
    spineTail v a b i j = (spineTaxa u v a b).erase u ↔ i = 0 ∧ j = 0 := by
  constructor
  · intro he
    rw [spine_root hs] at he
    have hsub : spineTail v a b 0 0 ⊆ spineTail v a b i j := he.ge
    obtain ⟨hi0,hj0⟩ := spine_indices_le hs (Nat.zero_le _) (Nat.zero_le _) hi hj hsub
    exact ⟨Nat.le_zero.mp hi0,Nat.le_zero.mp hj0⟩
  · rintro ⟨rfl,rfl⟩
    exact (spine_root hs).symm

private theorem spineDecode_visits {u v : ℕ} {mode : Bool} {a b : List ℕ}
    {w : List (GridWords.Step (diagonal mode))} (hs : spineValid u v a b)
    (hw : GridWords.position w = (a.length,b.length)) {i j : ℕ}
    (hi : i ≤ a.length) (hj : j ≤ b.length) :
    spineTail v a b i j ∈ spineDecode u v mode w a b ↔ GridWords.passes i j [] w := by
  induction w generalizing a b i j with
  | nil =>
    have ha : a = [] := List.eq_nil_of_length_eq_zero (congrArg Prod.fst hw).symm
    have hb : b = [] := List.eq_nil_of_length_eq_zero (congrArg Prod.snd hw).symm
    subst a b
    have hi' : i=0 := Nat.le_zero.mp hi
    have hj' : j=0 := Nat.le_zero.mp hj
    subst i j
    constructor
    · intro _
      exact ⟨[],[],rfl,rfl⟩
    · intro _
      rw [← spine_root hs]
      exact Finset.mem_insert_self _ _
  | cons step w ih =>
    let k := (GridWords.advance step).1
    let l := (GridWords.advance step).2
    obtain ⟨hk,hl,hTail⟩ := word_tail_shape hw
    have hv : v ∈ spineTail v a b i j := Finset.mem_insert_self _ _
    have trivial : ∃ post, step :: w = ([] : List (GridWords.Step (diagonal mode))) ++ post :=
      ⟨step :: w,rfl⟩
    rw [spineDecode, spine_graft_endpoint hv, GridWords.passes_cons]
    simp only [spineTail_root_iff hs hi hj, trivial, and_true]
    apply or_congr_right
    constructor
    · intro hm
      have ht := (spineParent_mem.mp (spineDecode_mem (spine_valid_drop hs k l) hTail)).1
      have hsub := (ht.2.2.1 (spineTail v a b i j) hm).2
      rw [spine_root (spine_valid_drop hs k l), spineTail_drop_eq, Nat.add_zero, Nat.add_zero] at hsub
      obtain ⟨hk',hl'⟩ := spine_indices_le hs hi hj hk hl hsub
      have he : spineTail v (a.drop k) (b.drop l) (i-k) (j-l) = spineTail v a b i j := by
        rw [spineTail_drop_eq, show k+(i-k)=i by omega, show l+(j-l)=j by omega]
      have hik : i-k ≤ (a.drop k).length := by rw [List.length_drop]; omega
      have hjl : j-l ≤ (b.drop l).length := by rw [List.length_drop]; omega
      refine ⟨hk',hl',(ih (spine_valid_drop hs k l) hTail hik hjl).mp ?_⟩
      rwa [he]
    · rintro ⟨hk',hl',hp⟩
      have he : spineTail v (a.drop k) (b.drop l) (i-k) (j-l) = spineTail v a b i j := by
        rw [spineTail_drop_eq, show k+(i-k)=i by omega, show l+(j-l)=j by omega]
      have hik : i-k ≤ (a.drop k).length := by rw [List.length_drop]; omega
      have hjl : j-l ≤ (b.drop l).length := by rw [List.length_drop]; omega
      rw [← he]
      exact (ih (spine_valid_drop hs k l) hTail hik hjl).mpr hp

private theorem card_filter_equiv {A B : Type*} {s : Finset A} {t : Finset B}
    (e : s ≃ t) (p : A → Prop) (q : B → Prop)
    [DecidablePred p] [DecidablePred q] (h : ∀ a : s, p a.val ↔ q (e a).val) :
    (s.filter p).card = (t.filter q).card := by
  let map (a : s.filter p) : t.filter q :=
    let a' : s := ⟨a.val,(Finset.mem_filter.mp a.property).1⟩
    ⟨(e a').val, Finset.mem_filter.mpr ⟨(e a').property,
      (h a').mp (Finset.mem_filter.mp a.property).2⟩⟩
  have inj : Function.Injective map := by
    intro a b he
    have he' := congrArg (fun w : t.filter q => w.val) he
    have he'' : (⟨a.val,(Finset.mem_filter.mp a.property).1⟩ : s) =
         ⟨b.val,(Finset.mem_filter.mp b.property).1⟩ := e.injective (Subtype.ext he')
    exact Subtype.ext (congrArg (fun w : s => w.val) he'')
  have onto : Function.Surjective map := by
    intro b
    let b' : t := ⟨b.val,(Finset.mem_filter.mp b.property).1⟩
    let a := e.symm b'
    have hEq : e a = b' := e.apply_symm_apply b'
    have ha : p a.val := (h a).mpr (hEq.symm ▸ (Finset.mem_filter.mp b.property).2)
    refine ⟨⟨a.val,Finset.mem_filter.mpr ⟨a.property,ha⟩⟩, ?_⟩
    exact Subtype.ext (congrArg (fun w : t => w.val) hEq)
  simpa only [Fintype.card_coe] using Fintype.card_congr (Equiv.ofBijective map ⟨inj,onto⟩)

theorem spine_split (u v : ℕ) (a b : List ℕ) (mode : Bool) (hs : spineValid u v a b)
    (i j : ℕ) (hi : i ≤ a.length) (hj : j ≤ b.length)
    (hlo : 0 < i+j) (hhi : i+j < a.length+b.length) :
    support (parents (spineTaxa u v a b) u (spineInputs u v a b) mode) (spineTail v a b i j) =
      delannoy (diagonal mode) i j * delannoy (diagonal mode) (a.length-i) (b.length-j) := by
  classical
  have hc := card_filter_equiv (spineWordEquiv (mode := mode) hs)
    (GridWords.passes i j []) (spineTail v a b i j ∈ ·)
    (fun w => (spineDecode_visits hs (GridWords.mem_paths.mp w.property) hi hj).symm)
  unfold support
  rw [← hc]
  simpa [GridWords.position] using GridWords.card_passes (diagonal mode) a.length b.length i j []
    (by simpa [GridWords.position] using hi) (by simpa [GridWords.position] using hj)

private def cherryStep (mode : Bool) : GridWords.Step (diagonal mode) :=
  .diagonal ⟨0,positive_diagonal mode⟩

private theorem joinedStep_iff {mode : Bool} {step : GridWords.Step (diagonal mode)} :
    joinedStep step = true ↔ step = cherryStep mode := by
  cases step with
  | left => simp [joinedStep,cherryStep]
  | right => simp [joinedStep,cherryStep]
  | diagonal k =>
    constructor
    · intro h
      have hk : k.val = 0 := by simpa [joinedStep] using h
      exact congrArg GridWords.Step.diagonal (Fin.ext hk)
    · intro h
      rw [h]
      simp [cherryStep,joinedStep]

private theorem cherry_in_tail {u v : ℕ} {a b : List ℕ} (hs : spineValid u v a b)
    {i : Fin a.length} {j : Fin b.length} {k l : ℕ}
    (hm : ({a.get i,b.get j} : Side) ⊆ spineTail v a b k l) : k ≤ i.val ∧ l ≤ j.val := by
  obtain ⟨_,_,_,hva,hvb,ha,hb,hd⟩ := spine_valid_fields hs
  have hA := hm (Finset.mem_insert_self _ _)
  have hB := hm (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  constructor
  · rcases Finset.mem_insert.mp hA with he | he
    · exact False.elim (hva (he ▸ List.get_mem a i))
    · rcases Finset.mem_union.mp he with hmem | hmem
      · exact (get_mem_drop_iff ha i k).mp (List.mem_toFinset.mp hmem)
      · exact False.elim (List.disjoint_left.mp hd (List.get_mem a i)
          (List.mem_of_mem_drop (List.mem_toFinset.mp hmem)))
  · rcases Finset.mem_insert.mp hB with he | he
    · exact False.elim (hvb (he ▸ List.get_mem b j))
    · rcases Finset.mem_union.mp he with hmem | hmem
      · exact False.elim (List.disjoint_left.mp hd
          (List.mem_of_mem_drop (List.mem_toFinset.mp hmem)) (List.get_mem b j))
      · exact (get_mem_drop_iff hb j l).mp (List.mem_toFinset.mp hmem)

private theorem take_one_set (a : List ℕ) (h : 0 < a.length) :
    (a.take 1).toFinset = {a.get ⟨0,h⟩} := by
  cases a with
  | nil => simp at h
  | cons x a => simp

private theorem cherry_first_pair {u v : ℕ} {a b : List ℕ} (hs : spineValid u v a b)
    (i : Fin a.length) (j : Fin b.length) :
    ({a.get i,b.get j} : Side) = (spineTaxa u v a b).erase u \ spineTail v a b 1 1 ↔
      i.val = 0 ∧ j.val = 0 := by
  obtain ⟨_,_,_,_,_,ha,hb,hd⟩ := spine_valid_fields hs
  have hA : 0 < a.length := Nat.zero_lt_of_lt i.isLt
  have hB : 0 < b.length := Nat.zero_lt_of_lt j.isLt
  rw [spine_removed hs, take_one_set a hA, take_one_set b hB, Finset.singleton_union]
  constructor
  · intro he
    have hia : a.get i ∈ ({a.get ⟨0,hA⟩, b.get ⟨0,hB⟩} : Side) :=
      he ▸ Finset.mem_insert_self _ _
    have hjb : b.get j ∈ ({a.get ⟨0,hA⟩, b.get ⟨0,hB⟩} : Side) :=
      he ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    refine ⟨?_,?_⟩
    · rcases Finset.mem_insert.mp hia with h | h
      · exact congrArg Fin.val (ha.injective_get h)
      · exact False.elim (List.disjoint_left.mp hd (List.get_mem a i)
          ((Finset.mem_singleton.mp h).symm ▸ List.get_mem b ⟨0,hB⟩))
    · rcases Finset.mem_insert.mp hjb with h | h
      · exact False.elim (List.disjoint_left.mp hd
          (h.symm ▸ List.get_mem a ⟨0,hA⟩) (List.get_mem b j))
      · exact congrArg Fin.val (hb.injective_get (Finset.mem_singleton.mp h))
  · rintro ⟨hi,hj⟩
    rw [show i = ⟨0,hA⟩ from Fin.ext hi, show j = ⟨0,hB⟩ from Fin.ext hj]

private def indexAfter (a : List ℕ) (i : Fin a.length) (k : ℕ) (hi : k ≤ i.val) :
    Fin (a.drop k).length := ⟨i.val-k, by rw [List.length_drop]; omega⟩

private theorem get_indexAfter (a : List ℕ) (i : Fin a.length) (k : ℕ) (hi : k ≤ i.val) :
    (a.drop k).get (indexAfter a i k hi) = a.get i := by
  change (a.drop k)[(indexAfter a i k hi).val] = a[i.val]
  rw [List.getElem_drop]
  apply congrArg a.get
  apply Fin.ext
  change k+(i.val-k)=i.val
  omega

set_option maxHeartbeats 1500000 in
private theorem spineDecode_cherry {u v : ℕ} {mode : Bool} {a b : List ℕ}
    {w : List (GridWords.Step (diagonal mode))} (hs : spineValid u v a b)
    (hw : GridWords.position w = (a.length,b.length)) (i : Fin a.length) (j : Fin b.length) :
    ({a.get i,b.get j} : Side) ∈ spineDecode u v mode w a b ↔
      GridWords.passes i.val j.val [cherryStep mode] w := by
  induction w generalizing a b with
  | nil =>
    have hzero : a.length = 0 := (congrArg Prod.fst hw).symm
    have hpos := i.isLt
    omega
  | cons step w ih =>
    let k := (GridWords.advance step).1
    let l := (GridWords.advance step).2
    let t : Side := {a.get i,b.get j}
    obtain ⟨hk,hl,hTail⟩ := word_tail_shape hw
    obtain ⟨_,_,_,hva,hvb,_,_,hdis⟩ := spine_valid_fields hs
    have hab : a.get i ≠ b.get j := fun he =>
      List.disjoint_left.mp hdis (List.get_mem a i) (he.symm ▸ List.get_mem b j)
    have htc : 1 < t.card := Finset.one_lt_card.mpr
      ⟨a.get i,Finset.mem_insert_self _ _, b.get j,Finset.mem_insert_of_mem (Finset.mem_singleton_self _),hab⟩
    have htV : v ∉ t := by
      intro hv
      rcases Finset.mem_insert.mp hv with h | h
      · exact hva (h.symm ▸ List.get_mem a i)
      · exact hvb ((Finset.mem_singleton.mp h).symm ▸ List.get_mem b j)
    have htRoot : t ≠ (spineTaxa u v a b).erase u := by
      intro he
      apply htV
      rw [he, spine_root hs]
      exact Finset.mem_insert_self _ _
    have first : (∃ post, step :: w = [cherryStep mode] ++ post) ↔ step = cherryStep mode := by
      constructor
      · rintro ⟨post,he⟩
        exact (List.cons.inj he).1
      · intro he
        exact ⟨w, congrArg (· :: w) he⟩
    change t ∈ graftSpine u v a b k l (joinedStep step) (spineDecode u v mode w (a.drop k) (b.drop l)) ↔ _
    rw [spine_graft_internal htc, GridWords.passes_cons, first]
    simp only [htRoot, false_or]
    have encode_tail (hk' : k ≤ i.val) (hl' : l ≤ j.val) :
        t ∈ spineDecode u v mode w (a.drop k) (b.drop l) ↔
          GridWords.passes (i.val-k) (j.val-l) [cherryStep mode] w := by
      have h := ih (spine_valid_drop hs k l) hTail (indexAfter a i k hk') (indexAfter b j l hl')
      rw [get_indexAfter, get_indexAfter] at h
      simpa only [t, indexAfter] using h
    constructor
    · rintro (ht | ⟨hjoin,hrest⟩)
      · have hg := (spineParent_mem.mp (spineDecode_mem (spine_valid_drop hs k l) hTail)).1
        have hsub := (hg.2.2.1 t ht).2
        rw [spine_root (spine_valid_drop hs k l),spineTail_drop_eq,Nat.add_zero,Nat.add_zero] at hsub
        obtain ⟨hi, hj⟩ := cherry_in_tail hs hsub
        exact Or.inr ⟨hi,hj,(encode_tail hi hj).mp ht⟩
      · have hstep := joinedStep_iff.mp hjoin
        have hc : (spineTaxa u v a b).erase u \ spineTail v a b k l =
            (spineTaxa u v a b).erase u \ spineTail v a b 1 1 := by
          dsimp [k,l]
          rw [hstep]
          rfl
        have hr := (cherry_first_pair hs i j).mp (hrest.trans hc)
        exact Or.inl ⟨hr.1,hr.2,hstep⟩
    · rintro (⟨hi,hj,hstep⟩ | ⟨hi,hj,he⟩)
      · refine Or.inr ⟨joinedStep_iff.mpr hstep, ?_⟩
        dsimp [k,l]
        rw [hstep]
        exact (cherry_first_pair hs i j).mpr ⟨hi,hj⟩
      · exact Or.inl ((encode_tail hi hj).mpr he)

theorem cherry_count (u v : ℕ) (a b : List ℕ) (mode : Bool) (hs : spineValid u v a b)
    (i : Fin a.length) (j : Fin b.length) :
    support (parents (spineTaxa u v a b) u (spineInputs u v a b) mode) {a.get i, b.get j} =
      delannoy (diagonal mode) i.val j.val *
      delannoy (diagonal mode) (a.length-i.val-1) (b.length-j.val-1) := by
  classical
  have hc := card_filter_equiv (spineWordEquiv (mode := mode) hs)
    (GridWords.passes i.val j.val [cherryStep mode]) (({a.get i,b.get j} : Side) ∈ ·)
    (fun w => (spineDecode_cherry hs (GridWords.mem_paths.mp w.property) i j).symm)
  unfold support
  rw [← hc]
  simpa [GridWords.position, GridWords.advance, cherryStep] using
    GridWords.card_passes (diagonal mode) a.length b.length i.val j.val [cherryStep mode]
      (by simpa [GridWords.position, GridWords.advance, cherryStep] using i.isLt)
      (by simpa [GridWords.position, GridWords.advance, cherryStep] using j.isLt)

set_option maxHeartbeats 1600000 in
theorem spine_exhaustive (u v : ℕ) (a b : List ℕ) (mode : Bool) (hs : spineValid u v a b)
    (s : Side) (hn : 1 < s.card) (_hm : 1 < ((spineTaxa u v a b) \ s).card)
    (hp : 0 < support (parents (spineTaxa u v a b) u (spineInputs u v a b) mode) s) :
    (∃ i ≤ a.length, ∃ j ≤ b.length, s = spineTail v a b i j) ∨
    (∃ i : Fin a.length, ∃ j : Fin b.length, s = {a.get i,b.get j}) := by
  let x := spineTaxa u v a b
  have both := List.nodup_cons.mp hs
  have first := List.nodup_cons.mp both.2
  obtain ⟨ha, hb, _⟩ := List.nodup_append.mp first.2
  have huv : u ≠ v := fun he => both.1 (by simp [he])
  have hua : u ∉ a := fun h => both.1 (by simp [h])
  have hub : u ∉ b := fun h => both.1 (by simp [h])
  have hva : v ∉ a := fun h => first.1 (by simp [h])
  have hvb : v ∉ b := fun h => first.1 (by simp [h])
  change 0 < ((parents x u (spineInputs u v a b) mode).filter (s ∈ ·)).card at hp
  obtain ⟨h, hh⟩ := Finset.card_pos.mp hp
  have hm : h ∈ parents x u (spineInputs u v a b) mode ∧ s ∈ h := Finset.mem_filter.mp hh
  obtain ⟨hhp, hsh⟩ := hm
  have hvalid : topology x u h ∧ (mode = true → binary h) ∧
      ∀ g ∈ spineInputs u v a b, displays h g := (Finset.mem_filter.mp hhp).2
  obtain ⟨ht, _, hd⟩ := hvalid
  have scopeA : insert u (tailSet v a 0) ⊆ x := by
    exact Finset.insert_subset_insert u (Finset.insert_subset_insert v Finset.subset_union_left)
  have scopeB : insert u (tailSet v b 0) ⊆ x := by
    exact Finset.insert_subset_insert u (Finset.insert_subset_insert v Finset.subset_union_right)
  have hda : displays h (spineSource u v a) := hd _ (by simp [spineInputs])
  have hdb : displays h (spineSource u v b) := hd _ (by simp [spineInputs])
  have cutsA := spine_cut ht scopeA huv hua hva ha hda
  have cutsB := spine_cut ht scopeB huv hub hvb hb hdb
  have cover : s ⊆ tailSet v a 0 ∪ tailSet v b 0 := by
    intro t ht'
    have hh := Finset.mem_erase.mp ((ht.2.2.1 s hsh).2 ht')
    simp [x, spineTaxa, tailSet] at hh ⊢
    tauto
  by_cases hvs : v ∈ s
  · obtain ⟨i, hi, hia⟩ := trace_through_endpoint ht hsh hvs ha hva cutsA
    obtain ⟨j, hj, hjb⟩ := trace_through_endpoint ht hsh hvs hb hvb cutsB
    left
    refine ⟨i, hi, j, hj, ?_⟩
    have he := Finset.inter_eq_left.mpr cover
    rw [Finset.inter_union_distrib_left, hia, hjb] at he
    exact he.symm.trans (by simp [tailSet, spineTail, Finset.insert_union, Finset.union_insert])
  · have isPrivate {t : ℕ} (ht' : t ∈ s) : t ∈ a.toFinset ∨ t ∈ b.toFinset := by
      have ht'' : t ≠ v := fun he => hvs (he ▸ ht')
      simpa [tailSet, ht'', or_assoc] using cover ht'
    have oneA {p q : ℕ} (hp : p ∈ s ∩ a.toFinset) (hq : q ∈ s ∩ a.toFinset) :
        p = q := off_spine_one_per_input ht hsh hvs ha hva cutsA hp hq
    have oneB {p q : ℕ} (hp : p ∈ s ∩ b.toFinset) (hq : q ∈ s ∩ b.toFinset) :
        p = q := off_spine_one_per_input ht hsh hvs hb hvb cutsB hp hq
    obtain ⟨p, hps, q, hqs, hne⟩ := Finset.one_lt_card.mp hn
    have existsA : ∃ p ∈ s, p ∈ a.toFinset := by
      by_contra h
      have hpa : p ∉ a.toFinset := fun hp => h ⟨p,hps,hp⟩
      have hqa : q ∉ a.toFinset := fun hq => h ⟨q,hqs,hq⟩
      exact hne (oneB (Finset.mem_inter.mpr ⟨hps, (isPrivate hps).resolve_left hpa⟩)
        (Finset.mem_inter.mpr ⟨hqs, (isPrivate hqs).resolve_left hqa⟩))
    have existsB : ∃ p ∈ s, p ∈ b.toFinset := by
      by_contra h
      have hpb : p ∉ b.toFinset := fun hp => h ⟨p,hps,hp⟩
      have hqb : q ∉ b.toFinset := fun hq => h ⟨q,hqs,hq⟩
      exact hne (oneA (Finset.mem_inter.mpr ⟨hps, (isPrivate hps).resolve_right hpb⟩)
        (Finset.mem_inter.mpr ⟨hqs, (isPrivate hqs).resolve_right hqb⟩))
    obtain ⟨p, hps, hpa⟩ := existsA
    obtain ⟨q, hqs, hqb⟩ := existsB
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp hpa)
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp hqb)
    right
    refine ⟨i, j, ?_⟩
    ext t
    constructor
    · intro ht'
      rcases isPrivate ht' with ha | hb
      · exact Finset.mem_insert.mpr (Or.inl (oneA (Finset.mem_inter.mpr ⟨ht', ha⟩)
          (Finset.mem_inter.mpr ⟨hps, hpa⟩)))
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr
          (oneB (Finset.mem_inter.mpr ⟨ht', hb⟩) (Finset.mem_inter.mpr ⟨hqs, hqb⟩))))
    · intro ht'
      rcases (by simpa using ht' : t = a.get i ∨ t = b.get j) with rfl | rfl
      · exact hps
      · exact hqs

end ParentCounts
