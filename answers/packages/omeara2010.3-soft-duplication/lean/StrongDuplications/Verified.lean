module

public import StrongDuplications.Defs
import all StrongDuplications.Defs

public noncomputable section

namespace StrongDuplications

private theorem lca_prefix (a b : Address) : lca a b <+: a ∧ lca a b <+: b := by
  induction a generalizing b with
  | nil => simp [lca]
  | cons x xs ih =>
    cases b with
    | nil => simp [lca]
    | cons y ys =>
      by_cases h : x = y
      · subst y
        simpa [lca] using ih ys
      · simp [lca, h]

private theorem prefix_mem {S : SpeciesTree} (hS : ValidSpecies S) {a b : Address}
    (hp : a <+: b) (hb : b ∈ S) : a ∈ S := by
  obtain ⟨suffix, rfl⟩ := hp
  induction suffix using List.reverseRecOn with
  | nil => simpa using hb
  | append_singleton xs x ih =>
    apply ih
    have hd := hS.2.1 (a ++ (xs ++ [x])) hb (by simp)
    simpa [List.append_assoc] using hd

private theorem terminal_prefix_eq {S : SpeciesTree} (hS : ValidSpecies S)
    {a b : Address} (ht : terminal S a) (hp : a <+: b) (hb : b ∈ S) : a = b := by
  obtain ⟨suffix, rfl⟩ := hp
  cases suffix with
  | nil => simp
  | cons x xs =>
    exfalso
    have hpre : a ++ [x] <+: a ++ x :: xs := ⟨xs, by simp [List.append_assoc]⟩
    have xmem := prefix_mem hS hpre hb
    cases x
    · exact ht.1 xmem
    · exact ht.2 xmem

private theorem image_mem {S : SpeciesTree} (hS : ValidSpecies S) (t : BinTree Address)
    (h : ∀ a ∈ leaves t, a ∈ S) : image t ∈ S := by
  induction t with
  | tip a => exact h a (by simp [leaves])
  | join l r il ir =>
    exact prefix_mem hS (lca_prefix (image l) (image r)).1
      (il (fun a ha => h a (List.mem_append_left _ ha)))

/-- Brownie's inherited mark identifies clades whose species image is internal. -/
theorem brownie_equivalence (S : SpeciesTree) (hS : ValidSpecies S)
    (t : BinTree Address) (hLeaves : ∀ a ∈ leaves t, a ∈ S ∧ terminal S a) :
    ((brownie t).1 = true ↔ ¬ terminal S (image t)) ∧
    (brownie t).2 = strong S t := by
  classical
  induction t with
  | tip a =>
    have ha := (hLeaves a (by simp [leaves])).2
    simp [brownie, image, strong, ha]
  | join l r il ir =>
    have hl (a : Address) (ha : a ∈ leaves l) := hLeaves a (List.mem_append_left _ ha)
    have hr (a : Address) (ha : a ∈ leaves r) := hLeaves a (List.mem_append_right _ ha)
    have hlMem := image_mem hS l fun a ha => (hl a ha).1
    have hrMem := image_mem hS r fun a ha => (hr a ha).1
    have hlEq := il hl
    have hrEq := ir hr
    let v := lca (image l) (image r)
    let dup := isDuplication (image l) (image r)
    have hpairs := lca_prefix (image l) (image r)
    have htl (ht : terminal S v) : v = image l := terminal_prefix_eq hS ht hpairs.1 hlMem
    have htr (ht : terminal S v) : v = image r := terminal_prefix_eq hS ht hpairs.2 hrMem
    have hmark : ((brownie l).1 = true ∨ (brownie r).1 = true ∨ ¬ dup) ↔
        ¬ terminal S v := by
      constructor
      · rintro (h | h | h) ht
        · exact hlEq.1.mp h (htl ht ▸ ht)
        · exact hrEq.1.mp h (htr ht ▸ ht)
        · exact h (Or.inl (htl ht))
      · intro ht
        by_cases hd : dup
        · rcases hd with h | h
          · have hEq : v = image l := h
            exact Or.inl (hlEq.1.mpr (fun hleft => ht (hEq.symm ▸ hleft)))
          · have hEq : v = image r := h
            exact Or.inr (Or.inl (hrEq.1.mpr (fun hright => ht (hEq.symm ▸ hright))))
        · exact Or.inr (Or.inr hd)
    have hcharge : (decide dup && ((brownie l).1 || (brownie r).1)) = true ↔
        dup ∧ ¬ terminal S v := by
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨hd, hl | hr⟩
        · exact ⟨hd, hmark.mp (Or.inl hl)⟩
        · exact ⟨hd, hmark.mp (Or.inr (Or.inl hr))⟩
      · rintro ⟨hd, ht⟩
        rcases hmark.mpr ht with hl | hr | hf
        · exact ⟨hd, Or.inl hl⟩
        · exact ⟨hd, Or.inr hr⟩
        · exact (hf hd).elim
    constructor
    · simpa only [brownie.eq_2, image.eq_2, Bool.or_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not, or_assoc] using hmark
    · simp only [brownie.eq_2, strong.eq_2, hlEq.2, hrEq.2]
      change strong S l + strong S r +
        (if (decide dup && ((brownie l).1 || (brownie r).1)) = true then 1 else 0) =
        strong S l + strong S r + (if dup ∧ ¬ terminal S v then 1 else 0)
      exact congrArg (fun cost : ℕ => strong S l + strong S r + cost)
        (ite_cond_congr (propext hcharge))

private theorem image_prefix_leaf (t : BinTree Address) {a : Address} (ha : a ∈ leaves t) :
    image t <+: a := by
  induction t with
  | tip b =>
    have he : a = b := by simpa [leaves] using ha
    subst a
    exact List.prefix_rfl
  | join l r il ir =>
    rcases List.mem_append.mp ha with h | h
    · exact (lca_prefix (image l) (image r)).1.trans (il h)
    · exact (lca_prefix (image l) (image r)).2.trans (ir h)

private theorem lca_self (a : Address) : lca a a = a := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp [lca, ih]

private theorem image_eq_of_const_leaves (t : BinTree Address) (a : Address)
    (h : ∀ b ∈ leaves t, b = a) : image t = a := by
  induction t with
  | tip b => exact h b (by simp [leaves])
  | join l r il ir =>
    rw [image.eq_2, il (fun b hb => h b (List.mem_append_left _ hb)),
      ir (fun b hb => h b (List.mem_append_right _ hb)), lca_self]

private theorem exists_leaf (t : BinTree Address) : ∃ a, a ∈ leaves t := by
  induction t with
  | tip a => exact ⟨a, by simp [leaves]⟩
  | join l r il _ =>
    obtain ⟨a, ha⟩ := il
    exact ⟨a, List.mem_append_left (leaves r) ha⟩

/-- The mark says that at least two terminal species occur among the descendants. -/
theorem brownie_mark_iff_two_species (S : SpeciesTree) (hS : ValidSpecies S)
    (t : BinTree Address) (hLeaves : ∀ a ∈ leaves t, a ∈ S ∧ terminal S a) :
    (brownie t).1 = true ↔ ∃ a ∈ leaves t, ∃ b ∈ leaves t, a ≠ b := by
  rw [(brownie_equivalence S hS t hLeaves).1]
  constructor
  · intro h
    obtain ⟨a, ha⟩ := exists_leaf t
    by_contra hx
    have hconst (b : Address) (hb : b ∈ leaves t) : b = a := by
      by_contra hba
      exact hx ⟨a, ha, b, hb, Ne.symm hba⟩
    exact h ((image_eq_of_const_leaves t a hconst).symm ▸ (hLeaves a ha).2)
  · rintro ⟨a, ha, b, hb, hab⟩ ht
    have heqa := terminal_prefix_eq hS ht (image_prefix_leaf t ha) (hLeaves a ha).1
    have heqb := terminal_prefix_eq hS ht (image_prefix_leaf t hb) (hLeaves b hb).1
    exact hab (heqa.symm.trans heqb)

private theorem lca_eq_of_prefix {a b : Address} (hp : a <+: b) :
    lca a b = a ∧ lca b a = a := by
  obtain ⟨suffix, rfl⟩ := hp
  induction a with
  | nil => cases suffix <;> simp [lca]
  | cons x xs ih =>
    constructor
    · simpa [lca] using congrArg (x :: ·) ih.1
    · simpa [lca] using congrArg (x :: ·) ih.2

private theorem image_prefix_path (t : BinTree Address) (p : Address)
    (hp : ∀ a ∈ leaves t, a <+: p) : image t <+: p := by
  obtain ⟨a, ha⟩ := exists_leaf t
  exact (image_prefix_leaf t ha).trans (hp a ha)

/-- If the markers lie on one species path and terminal markers are consolidated, every join is charged. -/
theorem strong_on_path (S : SpeciesTree) (hS : ValidSpecies S) (t : BinTree Address)
    (p : Address) (hMem : ∀ a ∈ leaves t, a ∈ S)
    (hPath : ∀ a ∈ leaves t, a <+: p)
    (hCount : ∀ a, terminal S a → (leaves t).count a ≤ 1) :
    strong S t + 1 = (leaves t).length := by
  classical
  induction t with
  | tip a => rfl
  | join l r il ir =>
    have hml (a : Address) (ha : a ∈ leaves l) := hMem a (List.mem_append_left _ ha)
    have hmr (a : Address) (ha : a ∈ leaves r) := hMem a (List.mem_append_right _ ha)
    have hl := image_prefix_path l p (fun a ha => hPath a (List.mem_append_left _ ha))
    have hr := image_prefix_path r p (fun a ha => hPath a (List.mem_append_right _ ha))
    have hdup : isDuplication (image l) (image r) := by
      rcases List.prefix_or_prefix_of_prefix hl hr with h | h
      · exact Or.inl (lca_eq_of_prefix h).1
      · exact Or.inr (lca_eq_of_prefix h).2
    have hn : ¬ terminal S (lca (image l) (image r)) := by
      intro ht
      obtain ⟨a, ha⟩ := exists_leaf l
      obtain ⟨b, hb⟩ := exists_leaf r
      have heqa := terminal_prefix_eq hS ht
        ((lca_prefix (image l) (image r)).1.trans (image_prefix_leaf l ha)) (hml a ha)
      have heqb := terminal_prefix_eq hS ht
        ((lca_prefix (image l) (image r)).2.trans (image_prefix_leaf r hb)) (hmr b hb)
      have hcount := hCount _ ht
      rw [leaves.eq_2, List.count_append] at hcount
      have hla := List.count_pos_iff.mpr (heqa.symm ▸ ha)
      have hrb := List.count_pos_iff.mpr (heqb.symm ▸ hb)
      omega
    have ihl := il hml (fun a ha => hPath a (List.mem_append_left _ ha)) (fun a ht => by
      have hc := hCount a ht
      rw [leaves.eq_2, List.count_append] at hc
      omega)
    have ihr := ir hmr (fun a ha => hPath a (List.mem_append_right _ ha)) (fun a ht => by
      have hc := hCount a ht
      rw [leaves.eq_2, List.count_append] at hc
      omega)
    rw [strong.eq_2, ite_eq_left ⟨hdup, hn⟩, leaves.eq_2, List.length_append]
    omega

end StrongDuplications
