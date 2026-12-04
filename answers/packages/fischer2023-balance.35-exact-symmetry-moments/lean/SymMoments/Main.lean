module
public import SymMoments.Defs
public noncomputable section
namespace SymMoments
open scoped BigOperators

private theorem size_pos (s : Shape) : 0 < s.size := by
  induction s with
  | leaf => decide
  | fork l r hl hr =>
    change 0 < l.size + r.size
    omega

private theorem sym_le_size_sub_one (s : Shape) : s.sym ≤ s.size - 1 := by
  induction s with
  | leaf => decide
  | fork l r hl hr =>
    have hlPos := size_pos l
    have hrPos := size_pos r
    simp only [Shape.sym, Shape.size]
    split <;> omega

private theorem join_size (l r : Shape) : (l.join r).size = l.size + r.size := by
  unfold Shape.join
  split <;> simp [Shape.size, Nat.add_comm]

private def canonical : Shape → Prop
  | .leaf => True
  | .fork l r => l.code ≤ r.code ∧ canonical l ∧ canonical r

private theorem canonical_join {l r : Shape} (hl : canonical l) (hr : canonical r) :
    canonical (l.join r) := by
  unfold Shape.join
  split
  next h => exact ⟨h, hl, hr⟩
  next h => exact ⟨Nat.le_of_lt (Nat.lt_of_not_ge h), hr, hl⟩

private theorem canonical_eq_of_code {s t : Shape} (hs : canonical s)
    (ht : canonical t) (he : s.code = t.code) : s = t := by
  induction s generalizing t with
  | leaf =>
    cases t with
    | leaf => rfl
    | fork t₁ t₂ => simp [Shape.code] at he
  | fork l r ihl ihr =>
    cases t with
    | leaf => simp [Shape.code] at he
    | fork l' r' =>
      obtain ⟨ho, hl, hr⟩ := hs
      obtain ⟨ho', hl', hr'⟩ := ht
      simp only [Shape.code, min_eq_left ho, max_eq_right ho,
        min_eq_left ho', max_eq_right ho', Nat.add_right_cancel_iff, Nat.pair_eq_pair] at he
      rw [ihl hl hl' he.1, ihr hr hr' he.2]

private theorem canonical_join_comm {l r : Shape} (hl : canonical l)
    (hr : canonical r) : l.join r = r.join l := by
  rcases lt_trichotomy l.code r.code with he | he | he
  · simp [Shape.join, he.le, not_le.mpr he]
  · rw [canonical_eq_of_code hl hr he]
  · simp [Shape.join, he.le, not_le.mpr he]

private theorem shape_mem_canonical {n : ℕ} {s : Shape} (hs : s ∈ shapes n) :
    canonical s := by
  induction n using Nat.strong_induction_on generalizing s with
  | ind n ih =>
    cases n with
    | zero => simp [shapes] at hs
    | succ n =>
      cases n with
      | zero =>
        have he : s = .leaf := by simpa [shapes] using hs
        simp [he, canonical]
      | succ n =>
        rw [shapes] at hs
        obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hs
        obtain ⟨⟨l, r⟩, hlr, rfl⟩ := Finset.mem_image.mp hi
        obtain ⟨hl, hr⟩ := Finset.mem_product.mp hlr
        have hiBound := i.isLt
        exact canonical_join (ih _ (by omega) hl) (ih _ (by omega) hr)

private theorem erase_decorate_canonical {s : Shape} (hs : canonical s) (xs : List ℕ) :
    (s.decorate xs).erase = s := by
  induction s generalizing xs with
  | leaf => rfl
  | fork l r ihl ihr =>
    obtain ⟨ho, hl, hr⟩ := hs
    simp only [Shape.decorate, LabelTree.join]
    split
    · simp [LabelTree.erase, ihl hl, ihr hr, Shape.join, ho]
    · simp only [LabelTree.erase, ihl hl, ihr hr]
      rw [canonical_join_comm hr hl]
      simp [Shape.join, ho]

private theorem shape_mem_size {n : ℕ} {s : Shape} (hs : s ∈ shapes n) :
    s.size = n := by
  induction n using Nat.strong_induction_on generalizing s with
  | ind n ih =>
    cases n with
    | zero => simp [shapes] at hs
    | succ n =>
      cases n with
      | zero =>
        have he : s = .leaf := by simpa [shapes] using hs
        simp [he, Shape.size]
      | succ n =>
        rw [shapes] at hs
        obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hs
        obtain ⟨⟨l, r⟩, hlr, rfl⟩ := Finset.mem_image.mp hi
        obtain ⟨hl, hr⟩ := Finset.mem_product.mp hlr
        have hiBound := i.isLt
        rw [join_size, ih _ (by omega) hl, ih _ (by omega) hr]
        omega

private theorem erase_decorate_size (s : Shape) (xs : List ℕ) :
    (s.decorate xs).erase.size = s.size := by
  induction s generalizing xs with
  | leaf => rfl
  | fork l r hl hr =>
    simp only [Shape.decorate, LabelTree.join]
    split <;> simp [LabelTree.erase, join_size, hl, hr, Shape.size, Nat.add_comm]

private theorem tree_mem_erase_size {n : ℕ} {t : LabelTree} (ht : t ∈ trees n) :
    t.erase.size = n := by
  obtain ⟨s, hs, hts⟩ := Finset.mem_biUnion.mp ht
  obtain ⟨xs, _, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hts)
  exact (erase_decorate_size s xs).trans (shape_mem_size hs)

private theorem shapes_succ_nonempty (m : ℕ) : (shapes (m+1)).Nonempty := by
  induction m with
  | zero => simp [shapes]
  | succ m ih =>
    obtain ⟨s, hs⟩ := ih
    refine ⟨Shape.join .leaf s, ?_⟩
    rw [show m+1+1 = m+2 by omega, shapes]
    let i : Fin (m+1) := ⟨0, by omega⟩
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, ?_⟩
    refine Finset.mem_image.mpr ⟨⟨.leaf, s⟩, Finset.mem_product.mpr ⟨?_, ?_⟩, rfl⟩
    · simp [i, shapes]
    · simpa [i] using hs

private theorem trees_nonempty {n : ℕ} (hn : 0 < n) : (trees n).Nonempty := by
  cases n with
  | zero => omega
  | succ m =>
    obtain ⟨s, hs⟩ := shapes_succ_nonempty m
    let xs := List.range s.size
    have hxs : xs ∈ xs.permutations := List.mem_permutations.mpr (.refl _)
    have hmem : s.decorate xs ∈ decorations s := by
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨xs, hxs, rfl⟩)
    exact ⟨s.decorate xs, Finset.mem_biUnion.mpr ⟨s, hs, hmem⟩⟩

private theorem cast_sni {n : ℕ} {t : LabelTree} (ht : t ∈ trees n) :
    (sni t : ℝ) = (n : ℝ)-1-(t.erase.sym : ℝ) := by
  unfold sni
  rw [Nat.cast_sub (sym_le_size_sub_one _), Nat.cast_sub (size_pos t.erase),
    tree_mem_erase_size ht]
  simp

private theorem average_congr (n : ℕ) {f g : LabelTree → ℝ}
    (h : ∀ t ∈ trees n, f t = g t) : average n f = average n g := by
  unfold average
  rw [Finset.sum_congr rfl h]

private theorem average_constant {n : ℕ} (hn : 0 < n) (a : ℝ) :
    average n (fun _ => a) = a := by
  have hcard : (0 : ℝ) < (trees n).card := by
    exact_mod_cast Finset.card_pos.mpr (trees_nonempty hn)
  simp [average, mul_comm, hcard.ne']

private theorem average_add (n : ℕ) (f g : LabelTree → ℝ) :
    average n (fun t => f t + g t) = average n f + average n g := by
  simp [average, Finset.sum_add_distrib, add_div]

private theorem average_sub (n : ℕ) (f g : LabelTree → ℝ) :
    average n (fun t => f t - g t) = average n f - average n g := by
  simp [average, Finset.sum_sub_distrib, sub_div]

private theorem average_mul_left (n : ℕ) (a : ℝ) (f : LabelTree → ℝ) :
    average n (fun t => a * f t) = a * average n f := by
  simp [average, ← Finset.mul_sum, mul_div_assoc]

private def leaves : LabelTree → List ℕ
  | .leaf a => [a]
  | .fork l r => leaves l ++ leaves r

private theorem leaves_length (t : LabelTree) : (leaves t).length = t.erase.size := by
  induction t with
  | leaf => rfl
  | fork l r hl hr =>
    simp [leaves, LabelTree.erase, join_size, hl, hr]

private theorem keeps_leaves (s : Shape) (xs : List ℕ) (hxs : xs.length = s.size) :
    (leaves (s.decorate xs)).Perm xs := by
  induction s generalizing xs with
  | leaf =>
    cases xs with
    | nil => simp [Shape.size] at hxs
    | cons a as =>
      have hn : as = [] := List.length_eq_zero_iff.mp (by
        simp only [List.length_cons, Shape.size] at hxs
        omega)
      subst as
      rfl
  | fork l r hl hr =>
    have htake : (xs.take l.size).length = l.size := by
      simp only [List.length_take, hxs, Shape.size]
      omega
    have hdrop : (xs.drop l.size).length = r.size := by
      simp only [List.length_drop, hxs, Shape.size]
      omega
    have hjoin := (hl _ htake).append (hr _ hdrop)
    simp only [List.take_append_drop] at hjoin
    simp only [Shape.decorate, LabelTree.join]
    split
    · exact hjoin
    · exact List.perm_append_comm.trans hjoin

private theorem join_code (s t : Shape) :
    (s.join t).code = Nat.pair (min s.code t.code) (max s.code t.code) + 1 := by
  unfold Shape.join
  split <;> simp [Shape.code, min_comm, max_comm]

private theorem erase_decorate_code (s : Shape) (xs : List ℕ) :
    (s.decorate xs).erase.code = s.code := by
  induction s generalizing xs with
  | leaf => rfl
  | fork l r hl hr =>
    simp only [Shape.decorate, LabelTree.join]
    split <;> simp [LabelTree.erase, join_code, hl, hr, Shape.code, min_comm, max_comm]

private def sortedLabels : LabelTree → Prop
  | .leaf _ => True
  | .fork l r => l.code ≤ r.code ∧ sortedLabels l ∧ sortedLabels r

private theorem sortedLabels_join {l r : LabelTree} (hl : sortedLabels l) (hr : sortedLabels r) :
    sortedLabels (l.join r) := by
  unfold LabelTree.join
  split
  next ho => exact ⟨ho, hl, hr⟩
  next ho => exact ⟨le_of_lt (lt_of_not_ge ho), hr, hl⟩

private theorem decorate_sorted (s : Shape) (xs : List ℕ) : sortedLabels (s.decorate xs) := by
  induction s generalizing xs with
  | leaf => trivial
  | fork l r hl hr =>
    rw [Shape.decorate]
    exact sortedLabels_join (hl _) (hr _)

private theorem sortedLabels_eq_of_code {l r : LabelTree} (hl : sortedLabels l)
    (hr : sortedLabels r) (he : l.code = r.code) : l = r := by
  induction l generalizing r with
  | leaf a =>
    cases r with
    | leaf b =>
      simp only [LabelTree.code] at he
      congr 1
      omega
    | fork a b =>
      simp only [LabelTree.code] at he
      omega
  | fork l₁ l₂ ih₁ ih₂ =>
    cases r with
    | leaf a =>
      simp only [LabelTree.code] at he
      omega
    | fork r₁ r₂ =>
      obtain ⟨ho₁, hl₁, hl₂⟩ := hl
      obtain ⟨ho₂, hr₁, hr₂⟩ := hr
      simp only [LabelTree.code, min_eq_left ho₁, max_eq_right ho₁,
        min_eq_left ho₂, max_eq_right ho₂] at he
      have hpair : Nat.pair l₁.code l₂.code = Nat.pair r₁.code r₂.code := by omega
      obtain ⟨he₁,he₂⟩ := Nat.pair_eq_pair.mp hpair
      rw [ih₁ hl₁ hr₁ he₁, ih₂ hl₂ hr₂ he₂]

private theorem join_target_iff (a b l r : LabelTree) (ht : sortedLabels (.fork l r)) :
    a.join b = .fork l r ↔ (a = l ∧ b = r) ∨ (a = r ∧ b = l) := by
  obtain ⟨ho, hl, hr⟩ := ht
  constructor
  · unfold LabelTree.join
    split <;> simp_all
  · rintro (⟨ha,hb⟩ | ⟨ha,hb⟩)
    · rw [ha,hb]
      simp [LabelTree.join, ho]
    · rw [ha,hb]
      by_cases he : l.code = r.code
      · rw [sortedLabels_eq_of_code hl hr he]
        simp [LabelTree.join]
      · have hlt := lt_of_le_of_ne ho he
        simp [LabelTree.join, not_le.mpr hlt]

private theorem unordered_codes {a b c d : ℕ} :
    (min a b = min c d ∧ max a b = max c d) ↔
      (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  constructor
  · intro h
    rcases le_total a b with hab | hba <;> rcases le_total c d with hcd | hdc
    · exact Or.inl (by simpa [min_eq_left hab, max_eq_right hab, min_eq_left hcd, max_eq_right hcd] using h)
    · exact Or.inr (by simpa [min_eq_left hab, max_eq_right hab, min_eq_right hdc, max_eq_left hdc] using h)
    · exact Or.inr (by simpa [min_eq_right hba, max_eq_left hba, min_eq_left hcd, max_eq_right hcd, and_comm] using h)
    · exact Or.inl (by simpa [min_eq_right hba, max_eq_left hba, min_eq_right hdc, max_eq_left hdc, and_comm] using h)
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · exact ⟨rfl,rfl⟩
    · exact ⟨min_comm _ _, max_comm _ _⟩

private theorem fork_code_matches (l r : Shape) (t u : LabelTree) :
    (Shape.fork l r).code = (LabelTree.fork t u).erase.code ↔
      (l.code = t.erase.code ∧ r.code = u.erase.code) ∨
      (l.code = u.erase.code ∧ r.code = t.erase.code) := by
  simp only [Shape.code, LabelTree.erase, join_code, Nat.add_right_cancel_iff, Nat.pair_eq_pair]
  exact unordered_codes

private def labelFiber (s : Shape) (t : LabelTree) : Finset (List ℕ) :=
  (leaves t).permutations.toFinset.filter (fun xs => s.decorate xs = t)

private theorem mem_labelFiber {s : Shape} {t : LabelTree} {xs : List ℕ} :
    xs ∈ labelFiber s t ↔ xs.Perm (leaves t) ∧ s.decorate xs = t := by
  simp [labelFiber, List.mem_permutations]

private theorem labelFiber_len {s : Shape} {t : LabelTree} {xs : List ℕ}
    (hx : xs ∈ labelFiber s t) : xs.length = s.size := by
  obtain ⟨hp,he⟩ := mem_labelFiber.mp hx
  rw [hp.length_eq, leaves_length, ← he, erase_decorate_size]

private theorem labelFiber_bad_code {s : Shape} {t : LabelTree} (he : s.code ≠ t.erase.code) :
    labelFiber s t = ∅ := by
  ext xs
  simp only [Finset.notMem_empty, iff_false]
  intro hx
  have hd := (mem_labelFiber.mp hx).2
  exact he ((erase_decorate_code s xs).symm.trans (congrArg (fun z => z.erase.code) hd))

private def concatFibers (l r : Shape) (t u : LabelTree) : Finset (List ℕ) :=
  ((labelFiber l t).product (labelFiber r u)).image (fun p => p.1 ++ p.2)

private theorem mem_concatFibers {l r : Shape} {t u : LabelTree} {xs : List ℕ} :
    xs ∈ concatFibers l r t u ↔
      xs.take l.size ∈ labelFiber l t ∧ xs.drop l.size ∈ labelFiber r u := by
  constructor
  · intro hx
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
    rw [← labelFiber_len ha, List.take_left, List.drop_left]
    exact ⟨ha,hb⟩
  · intro hx
    exact Finset.mem_image.mpr ⟨⟨_,_⟩, Finset.mem_product.mpr hx, List.take_append_drop _ _⟩

private theorem concatFibers_card (l r : Shape) (t u : LabelTree) :
    (concatFibers l r t u).card = (labelFiber l t).card * (labelFiber r u).card := by
  unfold concatFibers
  rw [← Finset.card_product]
  apply Finset.card_image_iff.mpr
  intro p hp q hq he
  have hpl := labelFiber_len (Finset.mem_product.mp hp).1
  have hql := labelFiber_len (Finset.mem_product.mp hq).1
  apply Prod.ext
  · have htake := congrArg (List.take l.size) he
    exact (List.take_left (l₁ := p.1) (l₂ := p.2)).symm.trans (by
      rw [hpl]
      simpa only [← hql, List.take_left] using htake)
  · have hdrop := congrArg (List.drop l.size) he
    exact (List.drop_left (l₁ := p.1) (l₂ := p.2)).symm.trans (by
      rw [hpl]
      simpa only [← hql, List.drop_left] using hdrop)

private theorem concatFibers_disjoint (l r : Shape) (t u : LabelTree)
    (h : (leaves t ++ leaves u).Nodup) :
    Disjoint (concatFibers l r t u) (concatFibers l r u t) := by
  apply Finset.disjoint_left.mpr
  intro xs hx hy
  have hxL := (mem_labelFiber.mp (mem_concatFibers.mp hx).1).1
  have hyL := (mem_labelFiber.mp (mem_concatFibers.mp hy).1).1
  obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil (leaves t) (List.ne_nil_of_length_pos (by
    rw [leaves_length]
    exact size_pos _))
  have hu : a ∈ leaves u := (hxL.symm.trans hyL).mem_iff.mp ha
  exact (List.nodup_append.mp h).2.2 a ha a hu rfl

private theorem fork_fiber (l r : Shape) (t u : LabelTree)
    (hSorted : sortedLabels (.fork t u)) :
    labelFiber (.fork l r) (.fork t u) = concatFibers l r t u ∪ concatFibers l r u t := by
  ext xs
  rw [Finset.mem_union, mem_concatFibers, mem_concatFibers]
  simp only [mem_labelFiber]
  constructor
  · intro h
    have hlen := labelFiber_len (mem_labelFiber.mpr h)
    have hl : (xs.take l.size).length = l.size := by simp [List.length_take, hlen, Shape.size]
    have hr : (xs.drop l.size).length = r.size := by simp [List.length_drop, hlen, Shape.size]
    have htake := keeps_leaves l _ hl
    have hdrop := keeps_leaves r _ hr
    have hmatch := (join_target_iff _ _ t u hSorted).mp h.2
    rcases hmatch with hp | hp
    · rw [hp.1] at htake
      rw [hp.2] at hdrop
      exact Or.inl ⟨⟨htake.symm,hp.1⟩,⟨hdrop.symm,hp.2⟩⟩
    · rw [hp.1] at htake
      rw [hp.2] at hdrop
      exact Or.inr ⟨⟨htake.symm,hp.1⟩,⟨hdrop.symm,hp.2⟩⟩
  · intro h
    rcases h with h | h
    · have hp := h.1.1.append h.2.1
      rw [List.take_append_drop] at hp
      exact ⟨hp, (join_target_iff _ _ t u hSorted).mpr (Or.inl ⟨h.1.2, h.2.2⟩)⟩
    · have hp := h.1.1.append h.2.1
      rw [List.take_append_drop] at hp
      exact ⟨hp.trans List.perm_append_comm,
        (join_target_iff _ _ t u hSorted).mpr (Or.inr ⟨h.1.2, h.2.2⟩)⟩

/-- The label blocks are disjoint, so the two orientations contribute disjoint fibers.
    A symmetry node admits both orientations; any other node admits exactly one. -/
private theorem labelFiber_count (s : Shape) (t : LabelTree)
    (ht : sortedLabels t) (hd : (leaves t).Nodup) :
    (labelFiber s t).card = if s.code = t.erase.code then 2^s.sym else 0 := by
  induction s generalizing t with
  | leaf =>
    cases t with
    | leaf a =>
      have hf : labelFiber .leaf (.leaf a) = {[a]} := by
        ext xs
        simp only [mem_labelFiber, leaves, List.perm_singleton, Finset.mem_singleton]
        constructor
        · exact fun h => h.1
        · rintro rfl
          exact ⟨rfl,rfl⟩
      simp [hf, Shape.code, Shape.sym, LabelTree.erase]
    | fork t u =>
      have hn : Shape.leaf.code ≠ (LabelTree.fork t u).erase.code := by
        simp [Shape.code, LabelTree.erase, join_code]
      simp [labelFiber_bad_code hn, hn]
  | fork l r ihl ihr =>
    cases t with
    | leaf a =>
      have hn : (Shape.fork l r).code ≠ (LabelTree.leaf a).erase.code := by
        simp [Shape.code, LabelTree.erase]
      simp [labelFiber_bad_code hn, hn]
    | fork t u =>
      by_cases hcode : (Shape.fork l r).code = (LabelTree.fork t u).erase.code
      · obtain ⟨ho, hst, hsu⟩ := ht
        have htd := (List.nodup_append.mp hd).1
        have hud := (List.nodup_append.mp hd).2.1
        rw [ite_eq_left hcode, fork_fiber _ _ _ _ ⟨ho, hst, hsu⟩,
          Finset.card_union_of_disjoint (concatFibers_disjoint l r t u hd),
          concatFibers_card, concatFibers_card, ihl t hst htd, ihr u hsu hud,
          ihl u hsu hud, ihr t hst htd]
        rcases (fork_code_matches _ _ _ _).mp hcode with h | h
        · obtain ⟨h₁,h₂⟩ := h
          by_cases hh : l.code = r.code
          · have h₃ := hh.trans h₂
            have h₄ := hh.symm.trans h₁
            simp only [ite_eq_left h₁, ite_eq_left h₂, ite_eq_left h₃, ite_eq_left h₄,
              Shape.sym, ite_eq_left hh, pow_add, pow_one]
            ring
          · have h₃ : l.code ≠ u.erase.code := fun he => hh (he.trans h₂.symm)
            have h₄ : r.code ≠ t.erase.code := fun he => hh (h₁.trans he.symm)
            simp only [ite_eq_left h₁, ite_eq_left h₂, ite_eq_right h₃, ite_eq_right h₄,
              Shape.sym, ite_eq_right hh, pow_add, zero_mul, add_zero]
        · obtain ⟨h₁,h₂⟩ := h
          by_cases hh : l.code = r.code
          · have h₃ := hh.trans h₂
            have h₄ := hh.symm.trans h₁
            simp only [ite_eq_left h₁, ite_eq_left h₂, ite_eq_left h₃, ite_eq_left h₄,
              Shape.sym, ite_eq_left hh, pow_add, pow_one]
            ring
          · have h₃ : l.code ≠ t.erase.code := fun he => hh (he.trans h₂.symm)
            have h₄ : r.code ≠ u.erase.code := fun he => hh (h₁.trans he.symm)
            simp only [ite_eq_left h₁, ite_eq_left h₂, ite_eq_right h₃, ite_eq_right h₄,
              Shape.sym, ite_eq_right hh, pow_add, pow_zero, mul_one, zero_mul, zero_add]
      · simp [labelFiber_bad_code hcode, hcode]

theorem shape_labellings (s : Shape) :
    (decorations s).card * 2 ^ s.sym = s.size.factorial := by
  classical
  let xs₀ := List.range s.size
  let P := xs₀.permutations.toFinset
  have hdecor : decorations s = P.image s.decorate := by
    ext t
    simp [decorations, P, Finset.mem_image, List.mem_map, xs₀]
  have hperms : P.card = s.size.factorial := by
    dsimp [P]
    rw [List.toFinset_card_of_nodup (List.nodup_permutations _ List.nodup_range),
      List.length_permutations, List.length_range]
  rw [← hperms, Finset.card_eq_sum_card_image s.decorate P, ← hdecor]
  symm
  calc
    _ = ∑ _t ∈ decorations s, 2^s.sym := by
      refine Finset.sum_congr rfl fun t ht => ?_
      obtain ⟨xs, hp, he⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
      have hperm := List.mem_permutations.mp hp
      have hlen : xs.length = s.size := hperm.length_eq.trans List.length_range
      have htp : (leaves t).Perm xs₀ := by
        rw [← he]
        exact (keeps_leaves s xs hlen).trans hperm
      have hnodup : (leaves t).Nodup := htp.nodup_iff.mpr List.nodup_range
      have hsorted : sortedLabels t := by rw [← he]; exact decorate_sorted s xs
      have hcode : s.code = t.erase.code := by rw [← he, erase_decorate_code]
      have hf : P.filter (fun ys => s.decorate ys = t) = labelFiber s t := by
        ext ys
        simp only [P, Finset.mem_filter, List.mem_toFinset, List.mem_permutations, mem_labelFiber]
        constructor
        · exact fun hy => ⟨hy.1.trans htp.symm, hy.2⟩
        · exact fun hy => ⟨hy.1.trans htp, hy.2⟩
      rw [hf, labelFiber_count s t hsorted hnodup, ite_eq_left hcode]
    _ = _ := by simp

theorem singleton (q k : ℕ) : mass q 1 k = (if k = 0 then 1 else 0) := by
  cases k <;> simp [mass, shapes, Shape.sym]

private def rootPairs (n : ℕ) : Finset (Shape × Shape) :=
  (Finset.Icc 1 (n-1)).biUnion fun i => (shapes i).product (shapes (n-i))

private theorem mem_rootPairs {n : ℕ} {p : Shape × Shape} :
    p ∈ rootPairs n ↔
      p.1 ∈ shapes p.1.size ∧ p.2 ∈ shapes p.2.size ∧ p.1.size + p.2.size = n := by
  constructor
  · intro hp
    obtain ⟨i, hi, hterms⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨hl, hr⟩ := Finset.mem_product.mp hterms
    have hls := shape_mem_size hl
    have hrs := shape_mem_size hr
    have hiBounds := Finset.mem_Icc.mp hi
    exact ⟨by simpa only [hls] using hl, by simpa only [hrs] using hr, by omega⟩
  · rintro ⟨hl, hr, hn⟩
    have hrp := size_pos p.2
    refine Finset.mem_biUnion.mpr ⟨p.1.size, Finset.mem_Icc.mpr ⟨size_pos p.1, by omega⟩, ?_⟩
    exact Finset.mem_product.mpr ⟨hl, by simpa only [show n-p.1.size = p.2.size by omega]⟩

private theorem rootPairs_swap {n : ℕ} {p : Shape × Shape} (hp : p ∈ rootPairs n) :
    p.swap ∈ rootPairs n := by
  obtain ⟨hl, hr, hn⟩ := mem_rootPairs.mp hp
  exact mem_rootPairs.mpr ⟨hr, hl, (Nat.add_comm _ _).trans hn⟩

private theorem rootPairs_canonical {n : ℕ} {p : Shape × Shape} (hp : p ∈ rootPairs n) :
    canonical p.1 ∧ canonical p.2 := by
  obtain ⟨hl, hr, _⟩ := mem_rootPairs.mp hp
  exact ⟨shape_mem_canonical hl, shape_mem_canonical hr⟩

private theorem rootPairs_diag {n : ℕ} {t : Shape} :
    (t, t) ∈ rootPairs n ↔ 2 ∣ n ∧ t ∈ shapes (n/2) := by
  rw [mem_rootPairs]
  dsimp
  constructor
  · rintro ⟨ht, _, hs⟩
    exact ⟨⟨t.size, by omega⟩, by simpa only [show n/2 = t.size by omega]⟩
  · rintro ⟨⟨m, rfl⟩, ht⟩
    have hs := shape_mem_size ht
    simp only [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] at ht hs
    exact ⟨by simpa only [hs], by simpa only [hs], by omega⟩

private theorem shapes_root_image (n : ℕ) (hn : 2 ≤ n) :
    shapes n = (rootPairs n).image (fun p => p.1.join p.2) := by
  cases n with
  | zero => omega
  | succ n =>
    cases n with
    | zero => omega
    | succ n =>
      rw [shapes]
      ext s
      constructor
      · intro hs
        obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hs
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hi
        have hb := i.isLt
        have hpairs : p ∈ rootPairs (n + 1 + 1) :=
          Finset.mem_biUnion.mpr ⟨i.val+1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
            by simpa only [show n+1+1-(i.val+1) = n+1-i.val by omega]⟩
        exact Finset.mem_image.mpr ⟨p, hpairs, rfl⟩
      · intro hs
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hs
        obtain ⟨i, hi, hprod⟩ := Finset.mem_biUnion.mp hp
        have hBounds := Finset.mem_Icc.mp hi
        let j : Fin (n+1) := ⟨i-1, by omega⟩
        refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, ?_⟩
        refine Finset.mem_image.mpr ⟨p, ?_, rfl⟩
        change p ∈ (shapes (i-1+1)).product (shapes (n+1-(i-1)))
        simpa only [show i-1+1 = i by omega, show n+1-(i-1) = n+1+1-i by omega]

private theorem sum_rootPairs (n : ℕ) (f : Shape × Shape → ℤ) :
    ∑ p ∈ rootPairs n, f p =
      ∑ i ∈ Finset.Icc 1 (n-1), ∑ l ∈ shapes i, ∑ r ∈ shapes (n-i), f (l, r) := by
  classical
  unfold rootPairs
  rw [Finset.sum_biUnion]
  · exact Finset.sum_congr rfl fun i _ => Finset.sum_product (shapes i) (shapes (n-i)) f
  · intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro p hi hj
    exact hij ((shape_mem_size (Finset.mem_product.mp hi).1).symm.trans
      (shape_mem_size (Finset.mem_product.mp hj).1))

private theorem sum_root_diag (n : ℕ) (f : Shape × Shape → ℤ) :
    (∑ p ∈ (rootPairs n).filter (fun p => p.1 = p.2), f p) =
      if 2 ∣ n then ∑ t ∈ shapes (n/2), f (t, t) else 0 := by
  classical
  by_cases hdiv : 2 ∣ n
  · rw [ite_eq_left hdiv]
    refine Finset.sum_bij' (fun p _ => p.1) (fun t _ => (t,t)) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨l,r⟩ hp
      obtain ⟨hp, he⟩ := Finset.mem_filter.mp hp
      dsimp at he
      subst r
      exact (rootPairs_diag.mp hp).2
    · intro t ht
      exact Finset.mem_filter.mpr ⟨rootPairs_diag.mpr ⟨hdiv, ht⟩, rfl⟩
    · rintro ⟨l,r⟩ hp
      have he := (Finset.mem_filter.mp hp).2
      dsimp at he
      subst r
      rfl
    · exact fun _ _ => rfl
    · rintro ⟨l,r⟩ hp
      have he := (Finset.mem_filter.mp hp).2
      dsimp at he
      subst r
      rfl
  · rw [ite_eq_right hdiv]
    refine Finset.sum_eq_zero ?_
    rintro ⟨l,r⟩ hp
    obtain ⟨hp, he⟩ := Finset.mem_filter.mp hp
    dsimp at he
    subst r
    exact (hdiv (rootPairs_diag.mp hp).1).elim

private theorem sum_root_multiplicity (n : ℕ) (hn : 2 ≤ n) (g : Shape → ℤ) :
    2 * (∑ t ∈ shapes n, g t) =
      (∑ p ∈ rootPairs n, g (p.1.join p.2)) +
      ∑ p ∈ (rootPairs n).filter (fun p => p.1 = p.2), g (p.1.join p.2) := by
  classical
  let ordered (p : Shape × Shape) := p.1.code ≤ p.2.code
  let w (p : Shape × Shape) := g (p.1.join p.2)
  have hordered :
      (∑ p ∈ (rootPairs n).filter ordered, w p) = ∑ t ∈ shapes n, g t := by
    refine Finset.sum_bij (fun p _ => p.1.join p.2) ?_ ?_ ?_ ?_
    · intro p hp
      rw [shapes_root_image n hn]
      exact Finset.mem_image.mpr ⟨p, (Finset.mem_filter.mp hp).1, rfl⟩
    · intro p hp p' hp' he
      have hpSort : p.1.code ≤ p.2.code := (Finset.mem_filter.mp hp).2
      have hp'Sort : p'.1.code ≤ p'.2.code := (Finset.mem_filter.mp hp').2
      simp only [Shape.join, ite_eq_left hpSort, ite_eq_left hp'Sort, Shape.fork.injEq] at he
      exact Prod.ext he.1 he.2
    · intro t ht
      rw [shapes_root_image n hn] at ht
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ht
      by_cases ho : ordered p
      · exact ⟨p, Finset.mem_filter.mpr ⟨hp, ho⟩, rfl⟩
      · have hh := rootPairs_canonical hp
        exact ⟨p.swap, Finset.mem_filter.mpr ⟨rootPairs_swap hp, by
          exact le_of_lt (lt_of_not_ge ho)⟩, canonical_join_comm hh.2 hh.1⟩
    · exact fun _ _ => rfl
  have hpart := Finset.sum_filter_add_sum_filter_not (rootPairs n) ordered w
  have hpartOrdered :=
    Finset.sum_filter_add_sum_filter_not ((rootPairs n).filter ordered)
      (fun p => p.1 = p.2) w
  have heqFilter : ((rootPairs n).filter ordered).filter (fun p => p.1 = p.2) =
      (rootPairs n).filter (fun p => p.1 = p.2) := by
    ext p
    simp only [Finset.mem_filter]
    constructor
    · exact fun hp => ⟨hp.1.1,hp.2⟩
    · intro hp
      exact ⟨⟨hp.1, by dsimp [ordered]; rw [hp.2]⟩, hp.2⟩
  rw [heqFilter] at hpartOrdered
  have hswap :
      (∑ p ∈ (rootPairs n).filter (fun p => ¬ ordered p), w p) =
      ∑ p ∈ ((rootPairs n).filter ordered).filter (fun p => p.1 ≠ p.2), w p := by
    refine Finset.sum_bij' (fun p _ => p.swap) (fun p _ => p.swap) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨hp, ho⟩ := Finset.mem_filter.mp hp
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨rootPairs_swap hp,
        le_of_lt (lt_of_not_ge ho)⟩, ?_⟩
      intro he
      change p.2 = p.1 at he
      apply ho
      dsimp [ordered]
      rw [he]
    · intro p hp
      obtain ⟨hp, he⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp, ho⟩ := Finset.mem_filter.mp hp
      refine Finset.mem_filter.mpr ⟨rootPairs_swap hp, ?_⟩
      intro hback
      have hh := rootPairs_canonical hp
      exact he (canonical_eq_of_code hh.1 hh.2 (le_antisymm ho hback))
    · exact fun _ _ => rfl
    · exact fun _ _ => rfl
    · intro p hp
      have hh := rootPairs_canonical (Finset.mem_filter.mp hp).1
      dsimp [w]
      rw [canonical_join_comm hh.1 hh.2]
  change 2 * (∑ t ∈ shapes n, g t) = (∑ p ∈ rootPairs n, w p) +
    ∑ p ∈ (rootPairs n).filter (fun p => p.1 = p.2), w p
  linear_combination hpart - hpartOrdered - hswap - 2 * hordered

private theorem join_sym (l r : Shape) :
    (l.join r).sym = l.sym + r.sym + if l.code = r.code then 1 else 0 := by
  unfold Shape.join
  split <;> simp [Shape.sym, Nat.add_comm, eq_comm]

private def shapeTerm (q n k : ℕ) (s : Shape) : ℤ :=
  (s.sym : ℤ)^k * 2^(q*(n-1-s.sym))

private def pairTerm (q k : ℕ) (p : Shape × Shape) : ℤ :=
  ((p.1.sym : ℤ) + (p.2.sym : ℤ))^k *
  2^(q*(p.1.size-1-p.1.sym)) * 2^(q*(p.2.size-1-p.2.sym))

private theorem pairTerm_offdiag (q n k : ℕ) {p : Shape × Shape}
    (hp : p ∈ rootPairs n) (h : p.1 ≠ p.2) :
    shapeTerm q n k (p.1.join p.2) = 2^q * pairTerm q k p := by
  obtain ⟨_, _, hs⟩ := mem_rootPairs.mp hp
  obtain ⟨hl, hr⟩ := rootPairs_canonical hp
  have hcode : p.1.code ≠ p.2.code := fun he => h (canonical_eq_of_code hl hr he)
  have hls := sym_le_size_sub_one p.1
  have hrs := sym_le_size_sub_one p.2
  have hp₁ := size_pos p.1
  have hp₂ := size_pos p.2
  have hexp : n-1-(p.1.sym+p.2.sym) =
      (p.1.size-1-p.1.sym) + (p.2.size-1-p.2.sym) + 1 := by omega
  simp only [shapeTerm, pairTerm, join_sym, ite_eq_right hcode, add_zero,
    Nat.cast_add, hexp, Nat.mul_add, pow_add, mul_one]
  ring

private theorem sum_pairTerm (q n k : ℕ) :
    ∑ p ∈ rootPairs n, pairTerm q k p = joins (mass q) n k := by
  rw [sum_rootPairs, joins]
  refine Finset.sum_congr rfl fun i _ => ?_
  let C (l r : Shape) (e : ℕ) : ℤ :=
    (k.choose e : ℤ) * shapeTerm q i e l * shapeTerm q (n-i) (k-e) r
  have hfirst :
      (∑ l ∈ shapes i, ∑ r ∈ shapes (n-i), pairTerm q k (l,r)) =
      ∑ l ∈ shapes i, ∑ r ∈ shapes (n-i), ∑ e ∈ Finset.range (k+1), C l r e := by
    refine Finset.sum_congr rfl fun l hl => Finset.sum_congr rfl fun r hr => ?_
    simp only [pairTerm, shape_mem_size hl, shape_mem_size hr, add_pow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun e _ => ?_
    dsimp [C, shapeTerm]
    ring
  rw [hfirst]
  have hsecond (l : Shape) :
      (∑ r ∈ shapes (n-i), ∑ e ∈ Finset.range (k+1), C l r e) =
        ∑ e ∈ Finset.range (k+1), ∑ r ∈ shapes (n-i), C l r e :=
    Finset.sum_comm
  simp_rw [hsecond]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [mass, Finset.mul_sum, Finset.sum_mul, C, shapeTerm]
  exact Finset.sum_comm

private theorem diag_shapeTerm (q n k : ℕ) (hdiv : 2 ∣ n)
    {t : Shape} (ht : t ∈ shapes (n/2)) :
    shapeTerm q n k (t.join t) =
      (2*(t.sym : ℤ)+1)^k * 2^((2*q)*(n/2-1-t.sym)) := by
  have ts := shape_mem_size ht
  have hs := sym_le_size_sub_one t
  have hp := size_pos t
  have hn : n = 2*(n/2) := by omega
  have hgap : n-1-(t.sym+t.sym+1) = 2*(n/2-1-t.sym) := by omega
  simp only [shapeTerm, join_sym, ite_true, Nat.cast_add, Nat.cast_one, hgap]
  rw [show q * (2*(n/2-1-t.sym)) = (2*q)*(n/2-1-t.sym) by ring]
  ring

private theorem diag_pairTerm (q n k : ℕ) {t : Shape} (ht : t ∈ shapes (n/2)) :
    (2 : ℤ)^q * pairTerm q k (t,t) = 2^(q+k) * shapeTerm (2*q) (n/2) k t := by
  rcases shape_mem_size ht with ts
  have hweight : (2 : ℤ)^(q*(n/2-1-t.sym)) * 2^(q*(n/2-1-t.sym)) =
      2^((2*q)*(n/2-1-t.sym)) := by
    rw [← pow_add]
    congr 1
    ring
  simp only [pairTerm, shapeTerm, ts]
  rw [show (t.sym : ℤ) + (t.sym : ℤ) = 2*(t.sym : ℤ) by ring, mul_pow, pow_add, ← hweight]
  ring

private theorem sum_diag_shapeTerm (q n k : ℕ) (hdiv : 2 ∣ n) :
    ∑ t ∈ shapes (n/2), shapeTerm q n k (t.join t) =
      ∑ e ∈ Finset.range (k+1), (k.choose e : ℤ) * 2^e * mass (2*q) (n/2) e := by
  let C (t : Shape) (e : ℕ) : ℤ := (k.choose e : ℤ) * 2^e * shapeTerm (2*q) (n/2) e t
  calc
    _ = ∑ t ∈ shapes (n/2), ∑ e ∈ Finset.range (k+1), C t e := by
      refine Finset.sum_congr rfl fun t ht => ?_
      rw [diag_shapeTerm q n k hdiv ht, add_pow, Finset.sum_mul]
      refine Finset.sum_congr rfl fun e _ => ?_
      simp only [C, shapeTerm, one_pow, mul_one, mul_pow]
      ring
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [C, shapeTerm, mass, Finset.mul_sum]

theorem moment_recurrence (q n k : ℕ) (hn : 2 ≤ n) :
    2 * mass q n k = doubledStep mass q n k := by
  classical
  let g := shapeTerm q n k
  let f (p : Shape × Shape) := g (p.1.join p.2)
  let b (p : Shape × Shape) := (2 : ℤ)^q * pairTerm q k p
  let D := (rootPairs n).filter (fun p => p.1 = p.2)
  have hsplit :
      ∑ p ∈ rootPairs n, f p = (2 : ℤ)^q * joins (mass q) n k +
        (∑ p ∈ D, f p) - (∑ p ∈ D, b p) := by
    calc
      _ = ∑ p ∈ rootPairs n, (b p + if p.1 = p.2 then f p - b p else 0) := by
        refine Finset.sum_congr rfl fun p hp => ?_
        split
        · ring
        next h => simpa only [add_zero, f, g, b] using pairTerm_offdiag q n k hp h
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_sub_distrib]
        simp only [b, ← Finset.mul_sum, sum_pairTerm]
        ring
  change 2 * (∑ t ∈ shapes n, g t) = doubledStep mass q n k
  rw [sum_root_multiplicity n hn]
  change (∑ p ∈ rootPairs n, f p) + (∑ p ∈ D, f p) = doubledStep mass q n k
  rw [hsplit]
  simp only [D, sum_root_diag]
  by_cases hdiv : 2 ∣ n
  · have hs : ∑ t ∈ shapes (n/2), b (t,t) = (2 : ℤ)^(q+k) * mass (2*q) (n/2) k := by
      rw [mass, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun t ht => diag_pairTerm q n k ht)
    simp only [ite_eq_left hdiv, f, g, sum_diag_shapeTerm q n k hdiv, hs, doubledStep, diagonal]
    ring
  · simp [doubledStep, hdiv]

theorem eval_correct (fuel q n k : ℕ) (hn : 0 < n) (hfuel : n ≤ fuel) :
    eval fuel q n k = mass q n k := by
  induction fuel generalizing q n k with
  | zero => omega
  | succ fuel ih =>
    by_cases hnOne : n = 1
    · subst n
      simp [eval, singleton]
    have hnTwo : 2 ≤ n := by omega
    have hjoin : joins (eval fuel q) n k = joins (mass q) n k := by
      unfold joins
      refine Finset.sum_congr rfl ?_
      intro i hi
      obtain ⟨hiLower, hiUpper⟩ := Finset.mem_Icc.mp hi
      refine Finset.sum_congr rfl ?_
      intro l _
      rw [ih q i l (by omega) (by omega),
        ih q (n-i) (k-l) (by omega) (by omega)]
    have hdiag : eval fuel (2*q) (n/2) = mass (2*q) (n/2) := by
      funext l
      exact ih (2*q) (n/2) l (by omega) (by omega)
    calc
      eval (fuel+1) q n k = doubledStep (eval fuel) q n k / 2 := by
        simp [eval, Nat.ne_of_gt hn, hnOne]
      _ = doubledStep mass q n k / 2 := by simp only [doubledStep, hjoin, hdiag]
      _ = mass q n k := by rw [← moment_recurrence q n k hnTwo]; omega

theorem uniform_raw (n k : ℕ) (hn : 0 < n) :
    average n (fun t => (t.erase.sym : ℝ)^k) = row n k / row n 0 := by
  classical
  let raw (j : ℕ) := ∑ t ∈ trees n, (t.erase.sym : ℝ)^j
  let D : ℝ := 2^(n-1)
  let F : ℝ := n.factorial
  let M (j : ℕ) : ℝ := (mass 1 n j : ℝ)
  have herase {s : Shape} (hs : s ∈ shapes n) {t : LabelTree}
      (ht : t ∈ decorations s) : t.erase = s := by
    obtain ⟨xs, _, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
    exact erase_decorate_canonical (shape_mem_canonical hs) _
  have hdisjoint : (↑(shapes n) : Set Shape).PairwiseDisjoint decorations := by
    intro s hs r hr hsr
    apply Finset.disjoint_left.mpr
    intro t hts htr
    exact hsr ((herase hs hts).symm.trans (herase hr htr))
  have hweighted (j : ℕ) : raw j * D = F * M j := by
    unfold raw M
    rw [trees, Finset.sum_biUnion hdisjoint, Finset.sum_mul, mass]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hsSum : ∑ t ∈ decorations s, (t.erase.sym : ℝ)^j =
        (decorations s).card * (s.sym : ℝ)^j := by
      calc
        _ = ∑ _t ∈ decorations s, (s.sym : ℝ)^j :=
          Finset.sum_congr rfl fun t ht => by rw [herase hs ht]
        _ = _ := by simp
    have hlab : ((decorations s).card : ℝ) * 2^s.sym = F := by
      dsimp [F]
      exact_mod_cast (by simpa only [shape_mem_size hs] using shape_labellings s)
    have hsub : s.sym ≤ n-1 := by
      simpa only [shape_mem_size hs] using sym_le_size_sub_one s
    have hpow : (2 : ℝ)^s.sym * 2^(n-1-s.sym) = D := by
      rw [← pow_add, Nat.add_sub_of_le hsub]
    rw [hsSum, ← hlab, ← hpow]
    simp only [one_mul]
    ring
  have hbase : ((trees n).card : ℝ) * D = F * M 0 := by
    simpa [raw] using hweighted 0
  have hD : 0 < D := by positivity
  have hC : (0 : ℝ) < (trees n).card := by exact_mod_cast Finset.card_pos.mpr (trees_nonempty hn)
  have hM : M 0 ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hbase
    exact (mul_pos hC hD).ne' hbase
  have hrow (j : ℕ) : row n j = M j := by
    unfold row M
    rw [eval_correct n 1 n j hn le_rfl]
  rw [hrow, hrow]
  change raw k / (trees n).card = M k / M 0
  apply (div_eq_div_iff hC.ne' hM).mpr
  have heq : (raw k * M 0 - M k * (trees n).card) * D = 0 := by
    linear_combination M 0 * hweighted k - M k * hbase
  exact eq_of_sub_eq_zero ((mul_eq_zero.mp heq).resolve_right hD.ne')

theorem index_moments (n : ℕ) (hn : 0 < n) :
    indexMean n = (n : ℝ) - 1 - row n 1 / row n 0 ∧
    indexVar n = (row n 2 * row n 0 - (row n 1)^2) / (row n 0)^2 := by
  let f : LabelTree → ℝ := fun t => (t.erase.sym : ℝ)
  have hmean : average n f = row n 1 / row n 0 := by simpa [f] using uniform_raw n 1 hn
  have hsecond : average n (fun t => f t ^ 2) = row n 2 / row n 0 := uniform_raw n 2 hn
  have hindexMean : indexMean n = (n : ℝ) - 1 - average n f := by
    unfold indexMean
    calc
      _ = average n (fun t => (n : ℝ) - 1 - f t) :=
        average_congr _ fun t ht => cast_sni ht
      _ = _ := by rw [average_sub, average_constant hn]
  constructor
  · rw [hindexMean, hmean]
  · have hvariance : indexVar n = average n (fun t => (f t - average n f)^2) := by
      unfold indexVar variance
      change average n (fun t => ((sni t : ℝ) - indexMean n)^2) = _
      rw [hindexMean]
      refine average_congr _ fun t ht => ?_
      rw [cast_sni ht]
      dsimp [f]
      ring
    let μ := average n f
    have hexpand : average n (fun t => (f t - μ)^2) =
        average n (fun t => f t^2 - (2*μ)*f t + μ^2) :=
      average_congr _ fun t _ => by ring
    rw [hvariance]
    change average n (fun t => (f t - μ)^2) = _
    rw [hexpand, average_add, average_sub, average_mul_left, average_constant hn, hsecond]
    rw [show average n f = μ from rfl]
    have hμ : μ = row n 1 / row n 0 := hmean
    rw [hμ]
    by_cases hrow : row n 0 = 0
    · simp [hrow]
    · field_simp
      ring

theorem all_index_moments (n k : ℕ) (hn : 0 < n) :
    average n (fun t => (sni t : ℝ)^k) =
      ∑ l ∈ Finset.range (k+1), (k.choose l : ℝ) * ((n : ℝ)-1)^(k-l) *
        (-1 : ℝ)^l * row n l / row n 0 := by
  let c : ℕ → ℝ := fun l => (k.choose l : ℝ) * ((n : ℝ)-1)^(k-l) * (-1 : ℝ)^l
  change average n (fun t => (sni t : ℝ)^k) =
    ∑ l ∈ Finset.range (k+1), c l * row n l / row n 0
  calc
    _ = average n (fun t => ∑ l ∈ Finset.range (k+1), c l * (t.erase.sym : ℝ)^l) := by
      refine average_congr _ fun t ht => ?_
      rw [cast_sni ht, sub_eq_add_neg, add_comm, add_pow]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [neg_pow]
      dsimp [c]
      ring
    _ = ∑ l ∈ Finset.range (k+1), c l * average n (fun t => (t.erase.sym : ℝ)^l) := by
      unfold average
      rw [Finset.sum_comm, Finset.sum_div]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← Finset.mul_sum, mul_div_assoc]
    _ = _ := by
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [uniform_raw n l hn, mul_div_assoc]

theorem table_sizes (N : ℕ) : sizeCells N ≤ 2*N ∧ splitVisits N ≤ 2*N^2 := by
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    by_cases hN : N = 0
    · subst N
      simp [sizeCells, splitVisits]
    have hhalf : N / 2 < N := Nat.div_lt_self (Nat.pos_of_ne_zero hN) (by decide)
    have hrec := ih (N / 2) hhalf
    rw [sizeCells, ite_eq_right hN, splitVisits, ite_eq_right hN]
    constructor
    · omega
    · have hsum : (∑ n ∈ Finset.Icc 1 N, (n-1)) ≤ N * N := by
        calc
          _ ≤ ∑ _i ∈ Finset.Icc 1 N, N := by
            refine Finset.sum_le_sum ?_
            intro n hn
            exact (Nat.sub_le n 1).trans (Finset.mem_Icc.mp hn).2
          _ = _ := by simp
      have hsmall : 2 * (N / 2) ^ 2 ≤ N ^ 2 := calc
        _ = (2 * (N / 2)) * (N / 2) := by ring
        _ ≤ N * N := Nat.mul_le_mul (by omega) (by omega)
        _ = _ := by ring
      have htotal := Nat.add_le_add hsum hrec.2
      nlinarith only [htotal, hsmall]

private theorem mass_catalan (m : ℕ) : mass 1 (m + 1) 0 = (catalan m : ℤ) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero => simp [singleton]
    | succ m =>
      have hrec := moment_recurrence 1 (m + 2) 0 (by omega)
      have hsplit : mass 1 (m + 2) 0 =
          ∑ i ∈ Finset.Icc 1 (m+1), mass 1 i 0 * mass 1 (m+2-i) 0 := by
        simp [doubledStep, joins, diagonal] at hrec
        exact hrec
      rw [hsplit, catalan_succ]
      push_cast
      rw [Fin.sum_univ_eq_sum_range
        (fun j => (catalan j : ℤ) * (catalan (m-j) : ℤ)) (m+1)]
      refine Finset.sum_bij (fun i _ => i-1) ?_ ?_ ?_ ?_
      · intro i hi
        have hh := Finset.mem_Icc.mp hi
        exact Finset.mem_range.mpr (by omega)
      · intro i hi j hj hij
        have hhi := Finset.mem_Icc.mp hi
        have hhj := Finset.mem_Icc.mp hj
        omega
      · intro j hj
        have hh := Finset.mem_range.mp hj
        exact ⟨j+1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro i hi
        have hh := Finset.mem_Icc.mp hi
        have hl := ih (i-1) (by omega)
        have hr := ih (m+1-i) (by omega)
        have hl' : mass 1 i 0 = (catalan (i-1) : ℤ) := by
          simpa only [show i-1+1 = i by omega] using hl
        have hr' : mass 1 (m+2-i) 0 = (catalan (m-(i-1)) : ℤ) := by
          rw [show m+2-i = (m+1-i)+1 by omega, hr, show m+1-i = m-(i-1) by omega]
        rw [hl', hr']

theorem entry_bound (q n k d : ℕ) (hn : 1 ≤ n) (hk : k ≤ d) :
    0 ≤ mass q n k ∧ mass q n k ≤ (n : ℤ)^d * 2^(q*(n-1)) * 4^(n-1) := by
  constructor
  · unfold mass
    exact Finset.sum_nonneg fun t _ => by positivity
  · have hcard_mass : ((shapes n).card : ℤ) ≤ mass 1 n 0 := by
      unfold mass
      simp only [pow_zero, one_mul]
      calc
        _ = ∑ _t ∈ shapes n, (1 : ℤ) := by simp
        _ ≤ _ := Finset.sum_le_sum fun t _ => one_le_pow₀ (by norm_num)
    have hcatalan : mass 1 n 0 ≤ (4 : ℤ)^(n-1) := by
      cases n with
      | zero => omega
      | succ m =>
        rw [mass_catalan]
        exact_mod_cast (calc
          catalan m ≤ m.centralBinom := by
            rw [catalan_eq_centralBinom_div]
            exact Nat.div_le_self _ _
          _ ≤ 4^m := Nat.centralBinom_le_four_pow m)
    have hcard := hcard_mass.trans hcatalan
    calc
      mass q n k ≤ ∑ _t ∈ shapes n, (n : ℤ)^d * 2^(q*(n-1)) := by
        unfold mass
        refine Finset.sum_le_sum ?_
        intro t ht
        have hsymNat : t.sym ≤ n := by
          have h := sym_le_size_sub_one t
          rw [shape_mem_size ht] at h
          omega
        have hsym : (t.sym : ℤ) ≤ n := by exact_mod_cast hsymNat
        have hpow : (t.sym : ℤ)^k ≤ (n : ℤ)^d :=
          (pow_le_pow_left₀ (by positivity) hsym _).trans
            (pow_le_pow_right₀ (by exact_mod_cast hn) hk)
        have hexp : 2^(q*(n-1-t.sym)) ≤ (2 : ℤ)^(q*(n-1)) :=
          pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
        exact mul_le_mul hpow hexp (by positivity) (by positivity)
      _ = (n : ℤ)^d * 2^(q*(n-1)) * (shapes n).card := by
        simp [mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left hcard (by positivity)

theorem catalan_mass (n : ℕ) (hn : 1 ≤ n) :
    (n : ℤ) * eval n 1 n 0 = (Nat.choose (2*n-2) (n-1) : ℤ) := by
  cases n with
  | zero => omega
  | succ m =>
    rw [eval_correct _ _ _ _ (by omega) (by omega), mass_catalan]
    rw [show 2 * (m+1)-2 = 2*m by omega, show m+1-1 = m by omega]
    exact_mod_cast succ_mul_catalan_eq_centralBinom m

end SymMoments
