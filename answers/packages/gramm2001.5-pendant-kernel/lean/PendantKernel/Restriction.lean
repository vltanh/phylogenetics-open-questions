module
public import PendantKernel.TreeBasics
@[expose] public section
namespace PendantKernel

/-- One oriented side of an unrooted split; apart accepts it or its complement. -/
def side (q s : Finset Nat) : Tree → Bool
  | .tip x => decide (q ∩ {x} = s)
  | .fork A B => decide (q ∩ (leaves (.fork A B)).toFinset = s) || side q s A || side q s B

theorem side_any (q s : Finset Nat) (T : Tree) :
    side q s T = (clades T).any (fun C => decide (q ∩ C = s)) := by
  induction T with
  | tip x => simp [side, clades]
  | fork A B hA hB => simp [side, clades, hA, hB, List.any_append, Bool.or_assoc]

theorem apart_eq_side (T : Tree) (q s : Finset Nat) :
    apart T q s = (side q s T || side q (q\s) T) := by
  rw [side_any, side_any]
  apply Bool.eq_iff_iff.mpr
  simp only [apart, List.any_eq_true, decide_eq_true_iff, Bool.or_eq_true]
  aesop

def mergeTree : Option Tree → Option Tree → Option Tree
  | none, b => b
  | a, none => a
  | some a, some b => some (.fork a b)

/-- Delete unselected labels and suppress every unary vertex. -/
def restrict (keep : Nat → Bool) : Tree → Option Tree
  | .tip x => if keep x then some (.tip x) else none
  | .fork a b => mergeTree (restrict keep a) (restrict keep b)

@[simp] theorem mergeTree_none_right (a : Option Tree) : mergeTree a none = a := by
  cases a <;> rfl

def optionLabs : Option Tree → Finset Nat
  | none => ∅
  | some t => (leaves t).toFinset

@[simp] theorem optionLabs_merge (a b : Option Tree) :
    optionLabs (mergeTree a b) = optionLabs a ∪ optionLabs b := by
  cases a <;> cases b <;> simp [mergeTree, optionLabs, leaves]

theorem restrict_leaves (keep : Nat → Bool) (B : Tree) :
    optionLabs (restrict keep B) = (leaves B).toFinset.filter (fun x => keep x) := by
  induction B with
  | tip x =>
    cases h : keep x <;> ext y <;> by_cases hy : y = x <;>
      simp [restrict, h, optionLabs, leaves, hy]
  | fork a b ha hb => simp [restrict, ha, hb, leaves, Finset.filter_union]

theorem restrict_composes (first second : Nat → Bool) (B : Tree) :
    (restrict first B).bind (restrict second) =
      restrict (fun x => first x && second x) B := by
  induction B with
  | tip x => cases h : first x <;> cases k : second x <;> simp [restrict, h, k]
  | fork a b ha hb =>
    change (mergeTree (restrict first a) (restrict first b)).bind (restrict second) =
      mergeTree (restrict (fun x => first x && second x) a)
        (restrict (fun x => first x && second x) b)
    rw [← ha, ← hb]
    cases restrict first a <;> cases restrict first b <;>
      first | rfl | exact (mergeTree_none_right _).symm

theorem inter_restrict_leaves (q : Finset Nat) (keep : Nat → Bool)
    (hk : ∀ x ∈ q, keep x = true) (B : Tree) :
    q ∩ optionLabs (restrict keep B) = q ∩ (leaves B).toFinset := by
  rw [restrict_leaves]
  ext x
  simp only [Finset.mem_inter, Finset.mem_filter]
  exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, hk x h.1⟩⟩

def optionSupports (q s : Finset Nat) : Option Tree → Bool
  | none => false
  | some B => side q s B

theorem root_or_side (q s : Finset Nat) (B : Tree) :
    (decide (q ∩ (leaves B).toFinset = s) || side q s B) = side q s B := by
  cases B <;> simp [side, leaves, Bool.or_assoc]

/-- Removing labels outside the queried support preserves every nonempty split side. -/
theorem side_restrict (q s : Finset Nat) (hs : s.Nonempty)
    (keep : Nat → Bool) (hk : ∀ x ∈ q, keep x = true) (B : Tree) :
    optionSupports q s (restrict keep B) = side q s B := by
  have hs0 : s ≠ ∅ := hs.ne_empty
  induction B with
  | tip x =>
    cases hx : keep x with
    | true => simp [restrict, hx, optionSupports]
    | false =>
      have hxq : x ∉ q := by intro h; have := hk x h; simp [hx] at this
      simp [restrict, hx, optionSupports, side, hxq, Ne.symm hs0]
  | fork a b ha hb =>
    have hroot := inter_restrict_leaves q keep hk (.fork a b)
    cases hA : restrict keep a with
    | none =>
      cases hB : restrict keep b with
      | none =>
        simp only [restrict, hA, hB, mergeTree, optionSupports] at ha hb ⊢
        simp only [restrict, hA, hB, mergeTree, optionLabs, Finset.inter_empty] at hroot
        rw [side, ← hroot, ← ha, ← hb]
        simp [Ne.symm hs0]
      | some v =>
        simp only [hA, hB, optionSupports] at ha hb
        simp only [restrict, hA, hB, mergeTree, optionLabs] at hroot
        simp only [restrict, hA, hB, mergeTree, optionSupports]
        rw [side, ← hroot, ← ha, ← hb]
        simpa only [Bool.or_false, Bool.false_or] using (root_or_side q s v).symm
    | some u =>
      cases hB : restrict keep b with
      | none =>
        simp only [hA, hB, optionSupports] at ha hb
        simp only [restrict, hA, hB, mergeTree, optionLabs] at hroot
        simp only [restrict, hA, hB, mergeTree, optionSupports]
        rw [side, ← hroot, ← ha, ← hb]
        simpa only [Bool.or_false, Bool.false_or] using (root_or_side q s u).symm
      | some v =>
        simp only [hA, hB, optionSupports] at ha hb
        simp only [restrict, hA, hB, mergeTree, optionLabs] at hroot
        simp only [restrict, hA, hB, mergeTree, optionSupports]
        rw [side, side, ← hroot, ← ha, ← hb]


theorem apart_restrict (q s : Finset Nat) (hs : s.Nonempty) (hc : (q\s).Nonempty)
    (keep : Nat → Bool) (hk : ∀ x ∈ q, keep x = true) (A B : Tree)
    (hB : restrict keep A = some B) : apart A q s = apart B q s := by
  have h1 := side_restrict q s hs keep hk A
  have h2 := side_restrict q (q\s) hc keep hk A
  rw [hB] at h1 h2
  simp only [optionSupports] at h1 h2
  rw [apart_eq_side, apart_eq_side, h1, h2]

end PendantKernel
