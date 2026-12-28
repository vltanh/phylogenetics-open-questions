module
public import BackboneSearch.Defs

/-! Concrete insertion and restriction facts for the original binary syntax. -/
@[expose] public section
namespace BackboneSearch

theorem sites_nonempty (B : BTree) : sites B ≠ [] := by
  cases B <;> simp [sites]

@[simp] theorem nil_mem_sites (B : BTree) : [] ∈ sites B := by
  cases B <;> simp [sites]

theorem sites_nodup (B : BTree) : (sites B).Nodup := by
  induction B with
  | tip x => simp [sites]
  | fork a b ha hb =>
    rw [sites, List.nodup_cons]
    refine ⟨by simp, List.nodup_append.mpr ⟨?_, ?_, ?_⟩⟩
    · exact ha.map (fun _ _ h => (List.cons.inj h).2)
    · exact hb.map (fun _ _ h => (List.cons.inj h).2)
    · intro p hp q hq
      rcases List.mem_map.mp hp with ⟨p, hp, rfl⟩
      rcases List.mem_map.mp hq with ⟨q, hq, rfl⟩
      simp

theorem labs_nonempty (B : BTree) : labs B ≠ [] := by
  induction B with
  | tip x => simp [labs]
  | fork a b ha hb => simp [labs, ha]

theorem labs_insert_set (B : BTree) (p : List Bool) (x : Nat) (hp : p ∈ sites B) :
    (labs (insertAt B p x)).toFinset = insert x (labs B).toFinset := by
  induction B generalizing p with
  | tip y =>
    have : p = [] := by simpa [sites] using hp
    subst p
    simp [insertAt, labs, Finset.pair_comm]
  | fork a b ha hb =>
    cases p with
    | nil => simp [insertAt, labs]
    | cons bit p =>
      cases bit with
      | false =>
        have hp' : p ∈ sites a := by simpa [sites] using hp
        simp [insertAt, labs, ha p hp', Finset.insert_union]
      | true =>
        have hp' : p ∈ sites b := by simpa [sites] using hp
        simp [insertAt, labs, hb p hp', Finset.union_insert]

theorem anchorSet_insert (B : BTree) (p : List Bool) (x : Nat) (hp : p ∈ sites B) :
    anchorSet (insertAt B p x) = insert x (anchorSet B) := by
  simp only [anchorSet, labs_insert_set B p x hp, Finset.insert_comm]

def mergeTree : Option BTree → Option BTree → Option BTree
  | none, b => b
  | a, none => a
  | some a, some b => some (.fork a b)

/-- Delete unselected labels and suppress every unary vertex. -/
def restrict (keep : Nat → Bool) : BTree → Option BTree
  | .tip x => if keep x then some (.tip x) else none
  | .fork a b => mergeTree (restrict keep a) (restrict keep b)

@[simp] theorem mergeTree_none_right (a : Option BTree) : mergeTree a none = a := by
  cases a <;> rfl

def optionLabs : Option BTree → Finset Nat
  | none => ∅
  | some t => (labs t).toFinset

@[simp] theorem optionLabs_merge (a b : Option BTree) :
    optionLabs (mergeTree a b) = optionLabs a ∪ optionLabs b := by
  cases a <;> cases b <;> simp [mergeTree, optionLabs, labs]

theorem restrict_labs (keep : Nat → Bool) (B : BTree) :
    optionLabs (restrict keep B) = (labs B).toFinset.filter (fun x => keep x) := by
  induction B with
  | tip x =>
    cases h : keep x <;> ext y <;> by_cases hy : y = x <;>
      simp [restrict, h, optionLabs, labs, hy]
  | fork a b ha hb => simp [restrict, ha, hb, labs, Finset.filter_union]

theorem restrict_composes (first second : Nat → Bool) (B : BTree) :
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

theorem inter_restrict_labs (q : Finset Nat) (keep : Nat → Bool)
    (hk : ∀ x ∈ q, keep x = true) (B : BTree) :
    q ∩ optionLabs (restrict keep B) = q ∩ (labs B).toFinset := by
  rw [restrict_labs]
  ext x
  simp only [Finset.mem_inter, Finset.mem_filter]
  exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, hk x h.1⟩⟩

def optionSupports (q s : Finset Nat) : Option BTree → Bool
  | none => false
  | some B => supports q s B

theorem root_or_supports (q s : Finset Nat) (B : BTree) :
    (decide (q ∩ (labs B).toFinset = s) || supports q s B) = supports q s B := by
  cases B <;> simp [supports, labs, Bool.or_assoc]

/-- Removing labels outside the queried support preserves every nonempty split side. -/
theorem supports_restrict (q s : Finset Nat) (hs : s.Nonempty)
    (keep : Nat → Bool) (hk : ∀ x ∈ q, keep x = true) (B : BTree) :
    optionSupports q s (restrict keep B) = supports q s B := by
  have hs0 : s ≠ ∅ := hs.ne_empty
  induction B with
  | tip x =>
    cases hx : keep x with
    | true => simp [restrict, hx, optionSupports]
    | false =>
      have hxq : x ∉ q := by intro h; have := hk x h; simp [hx] at this
      simp [restrict, hx, optionSupports, supports, hxq, Ne.symm hs0]
  | fork a b ha hb =>
    have hroot := inter_restrict_labs q keep hk (.fork a b)
    cases hA : restrict keep a with
    | none =>
      cases hB : restrict keep b with
      | none =>
        simp only [restrict, hA, hB, mergeTree, optionSupports] at ha hb ⊢
        simp only [restrict, hA, hB, mergeTree, optionLabs, Finset.inter_empty] at hroot
        rw [supports, ← hroot, ← ha, ← hb]
        simp [Ne.symm hs0]
      | some v =>
        simp only [hA, hB, optionSupports] at ha hb
        simp only [restrict, hA, hB, mergeTree, optionLabs] at hroot
        simp only [restrict, hA, hB, mergeTree, optionSupports]
        rw [supports, ← hroot, ← ha, ← hb]
        simpa only [Bool.or_false, Bool.false_or] using (root_or_supports q s v).symm
    | some u =>
      cases hB : restrict keep b with
      | none =>
        simp only [hA, hB, optionSupports] at ha hb
        simp only [restrict, hA, hB, mergeTree, optionLabs] at hroot
        simp only [restrict, hA, hB, mergeTree, optionSupports]
        rw [supports, ← hroot, ← ha, ← hb]
        simpa only [Bool.or_false, Bool.false_or] using (root_or_supports q s u).symm
      | some v =>
        simp only [hA, hB, optionSupports] at ha hb
        simp only [restrict, hA, hB, mergeTree, optionLabs] at hroot
        simp only [restrict, hA, hB, mergeTree, optionSupports]
        rw [supports, supports, ← hroot, ← ha, ← hb]

theorem code_eq_of_supports_eq (q : Finset Nat) (A B : BTree)
    (h : ∀ s, s.Nonempty → supports q s A = supports q s B) : code A q = code B q := by
  have hp (a b : Nat) : supports q {a,b} A = supports q {a,b} B := h _ (by simp)
  unfold code
  split <;> simp only [hp]

theorem code_restrict (q : Finset Nat) (keep : Nat → Bool)
    (hk : ∀ x ∈ q, keep x = true) (A B : BTree) (hB : restrict keep A = some B) :
    code A q = code B q := by
  apply code_eq_of_supports_eq
  intro s hs
  have h := supports_restrict q s hs keep hk A
  rw [hB] at h
  exact h.symm

theorem inter_insert_away (q C : Finset Nat) (x : Nat) (hx : x ∉ q) :
    q ∩ insert x C = q ∩ C := by
  ext y
  simp only [Finset.mem_inter, Finset.mem_insert]
  aesop

theorem insertAt_inter_away (q : Finset Nat) (B : BTree) (p : List Bool)
    (x : Nat) (hx : x ∉ q) (hp : p ∈ sites B) :
    q ∩ (labs (insertAt B p x)).toFinset = q ∩ (labs B).toFinset := by
  rw [labs_insert_set B p x hp, inter_insert_away q _ x hx]

theorem supports_fork_tip_away (q s : Finset Nat) (hs : s.Nonempty)
    (B : BTree) (x : Nat) (hx : x ∉ q) :
    supports q s (.fork B (.tip x)) = supports q s B := by
  have hs0 : s ≠ ∅ := hs.ne_empty
  have htip : supports q s (.tip x) = false := by
    simp [supports, hx, Ne.symm hs0]
  have hroot : q ∩ (labs (.fork B (.tip x))).toFinset = q ∩ (labs B).toFinset := by
    simpa [labs, Finset.union_singleton] using
      inter_insert_away q (labs B).toFinset x hx
  rw [supports, hroot, htip, Bool.or_false]
  exact root_or_supports q s B

/-- A newly inserted label outside the quartet cannot change its induced split. -/
theorem supports_insert_away (q s : Finset Nat) (hs : s.Nonempty)
    (B : BTree) (p : List Bool) (x : Nat) (hx : x ∉ q) (hp : p ∈ sites B) :
    supports q s (insertAt B p x) = supports q s B := by
  induction B generalizing p with
  | tip y =>
    have h : p = [] := by simpa [sites] using hp
    subst p
    exact supports_fork_tip_away q s hs (.tip y) x hx
  | fork a b ha hb =>
    cases p with
    | nil => exact supports_fork_tip_away q s hs (.fork a b) x hx
    | cons bit p =>
      have hroot := insertAt_inter_away q (.fork a b) (bit::p) x hx hp
      cases bit with
      | false =>
        have hp' : p ∈ sites a := by simpa [sites] using hp
        dsimp only [insertAt] at hroot
        change (decide (q ∩ (labs (.fork (insertAt a p x) b)).toFinset = s) ||
          supports q s (insertAt a p x) || supports q s b) = _
        rw [hroot, ha p hp']
        rfl
      | true =>
        have hp' : p ∈ sites b := by simpa [sites] using hp
        dsimp only [insertAt] at hroot
        change (decide (q ∩ (labs (.fork a (insertAt b p x))).toFinset = s) ||
          supports q s a || supports q s (insertAt b p x)) = _
        rw [hroot, hb p hp']
        rfl

theorem code_insert_away (q : Finset Nat) (B : BTree) (p : List Bool)
    (x : Nat) (hx : x ∉ q) (hp : p ∈ sites B) :
    code (insertAt B p x) q = code B q := by
  apply code_eq_of_supports_eq
  exact fun s hs => supports_insert_away q s hs B p x hx hp

/-- Agreement of all clades as viewed by one queried support. -/
def SameOn (q : Finset Nat) (A B : BTree) : Prop :=
  q ∩ (labs A).toFinset = q ∩ (labs B).toFinset ∧
    ∀ s : Finset Nat, s.Nonempty → supports q s A = supports q s B

theorem SameOn.refl (q : Finset Nat) (B : BTree) : SameOn q B B :=
  ⟨rfl, fun _ _ => rfl⟩

theorem SameOn.symm {q : Finset Nat} {A B : BTree} (h : SameOn q A B) : SameOn q B A :=
  ⟨h.1.symm, fun s hs => (h.2 s hs).symm⟩

theorem SameOn.trans {q : Finset Nat} {A B C : BTree}
    (h : SameOn q A B) (k : SameOn q B C) : SameOn q A C :=
  ⟨h.1.trans k.1, fun s hs => (h.2 s hs).trans (k.2 s hs)⟩

theorem SameOn.fork {q : Finset Nat} {A B C D : BTree}
    (h : SameOn q A B) (k : SameOn q C D) : SameOn q (.fork A C) (.fork B D) := by
  have hc : q ∩ (labs (.fork A C)).toFinset = q ∩ (labs (.fork B D)).toFinset := by
    simp only [labs, List.toFinset_append, Finset.inter_union_distrib_left, h.1, k.1]
  refine ⟨hc, fun s hs => ?_⟩
  simp only [supports, hc, h.2 s hs, k.2 s hs]

theorem SameOn.code_eq {q : Finset Nat} {A B : BTree} (h : SameOn q A B) :
    code A q = code B q := code_eq_of_supports_eq q A B h.2

theorem sameOn_insert_away (q : Finset Nat) (B : BTree) (p : List Bool)
    (x : Nat) (hx : x ∉ q) (hp : p ∈ sites B) : SameOn q (insertAt B p x) B :=
  ⟨insertAt_inter_away q B p x hx hp,
    fun s hs => supports_insert_away q s hs B p x hx hp⟩

theorem sameOn_fork_tip_away (q : Finset Nat) (B : BTree) (x : Nat) (hx : x ∉ q) :
    SameOn q (.fork B (.tip x)) B := by
  simpa only [insertAt] using sameOn_insert_away q B [] x hx (nil_mem_sites B)

theorem sameOn_tip_fork_away (q : Finset Nat) (B : BTree) (x : Nat) (hx : x ∉ q) :
    SameOn q (.fork (.tip x) B) B := by
  have hroot : q ∩ (labs (.fork (.tip x) B)).toFinset = q ∩ (labs B).toFinset := by
    simp [labs, Finset.inter_union_distrib_left, hx]
  refine ⟨hroot, fun s hs => ?_⟩
  have htip : supports q s (.tip x) = false := by
    simp [supports, hx, Ne.symm hs.ne_empty]
  rw [supports, hroot, htip, Bool.or_false]
  exact root_or_supports q s B

end BackboneSearch
