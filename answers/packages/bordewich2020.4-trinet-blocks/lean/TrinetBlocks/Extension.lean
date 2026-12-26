module
public import TrinetBlocks.Bags

@[expose] public noncomputable section
namespace TrinetBlocks

mutual

theorem leaves_pos_of_legal {ordinary : Bool} (d : Tree) (h : legal ordinary d)
    (hne : d ≠ .empty) : 0 < (leaves d).length := by
  cases d with
  | empty => exact (hne rfl).elim
  | tip x => simp [leaves]
  | fork a b =>
    obtain ⟨ha, _, hla, _⟩ := h
    simpa only [leaves, List.length_append] using
      (leaves_pos_of_legal a hla ha).trans_le (Nat.le_add_right _ _)
  | gall b l r =>
    obtain ⟨_, hsize, hb, hl, hr⟩ := h
    have hbot : (present b).length ≤ (leaves b).length := by
      by_cases he : b = .empty
      · simp [present, he]
      · simpa [present, he] using Nat.succ_le_of_lt (leaves_pos_of_legal b hb he)
    have hleft := forest_slots_le_leaves l hl
    have hright := forest_slots_le_leaves r hr
    simp only [List.length_append] at hsize
    simp only [leaves, List.length_append]
    omega

theorem forest_slots_le_leaves {ordinary : Bool} (f : Forest) (h : forestLegal ordinary f) :
    f.items.length ≤ (forestLeaves f).length := by
  cases f with
  | nil => exact Nat.le_refl 0
  | cons a f =>
    obtain ⟨hne,ha,hf⟩ := h
    have h₁ := leaves_pos_of_legal a ha hne
    have h₂ := forest_slots_le_leaves f hf
    simp only [Forest.items, forestLeaves, List.length_cons, List.length_append]
    omega

end

theorem legal_empty_of_no_leaves {ordinary : Bool} {d : Tree} (h : legal ordinary d)
    (hleaves : leaves d = []) : d = .empty := by
  by_contra hne
  have hp := leaves_pos_of_legal d h hne
  simp [hleaves] at hp

theorem legal_tip_of_leaf {ordinary : Bool} {d : Tree} {x : Nat} (h : legal ordinary d)
    (hleaves : leaves d = [x]) : d = .tip x := by
  have hn : (leaves d).length = 1 := by simp [hleaves]
  cases d with
  | empty => simp [leaves] at hleaves
  | tip y => simpa [leaves] using hleaves
  | fork a b =>
    obtain ⟨ha,hb,hla,hlb⟩ := h
    have h₁ := leaves_pos_of_legal a hla ha
    have h₂ := leaves_pos_of_legal b hlb hb
    simp only [leaves, List.length_append] at hn
    omega
  | gall b l r =>
    obtain ⟨_,hs,hb,hl,hr⟩ := h
    have hbot : (present b).length ≤ (leaves b).length := by
      by_cases he : b = .empty
      · simp [present, he]
      · simpa [present, he] using Nat.succ_le_of_lt (leaves_pos_of_legal b hb he)
    have hleft := forest_slots_le_leaves l hl
    have hright := forest_slots_le_leaves r hr
    simp only [leaves, List.length_append] at hn
    simp only [List.length_append] at hs
    omega

theorem state_singleton_tip {d : Tree} {x : ℕ} (h : State {x} d) : d = .tip x := by
  obtain ⟨hl,hn,hs⟩ := h
  have hcard : (leaves d).length = 1 := by
    have hc : (taxa d).card = 1 := by simp [hs]
    rw [taxa, List.toFinset_card_of_nodup hn] at hc
    exact hc
  have hx : x ∈ leaves d := by
    apply List.mem_toFinset.mp
    change x ∈ taxa d
    simp [hs]
  obtain ⟨y,hy⟩ := List.length_eq_one_iff.mp hcard
  rw [hy] at hx
  have hxy : x = y := List.mem_singleton.mp hx
  exact legal_tip_of_leaf hl (hy.trans (by rw [hxy]))

theorem separator_necessary {X Y : Finset Nat} {p q d : Tree}
    (hp : trace X d = p) (hq : trace Y d = q) :
    trace (X ∩ Y) p = trace (X ∩ Y) q := by
  rw [← hp, ← hq, trace_comp, trace_comp]
  congr 1
  ext x
  simp [and_left_comm, and_assoc]

theorem separator_extension_disjoint {X Y : Finset Nat} {p q : Tree}
    (hp : State X p) (hq : State Y q) (hxy : Disjoint X Y) :
    ∃ d, State (X ∪ Y) d ∧ trace X d = p ∧ trace Y d = q := by
  refine ⟨smartFork p q, state_smartFork hp hq hxy, ?_, ?_⟩
  · rw [trace_smartFork, trace_state_self hp le_rfl]
    have hq0 : trace X q = .empty := by
      apply trace_none
      intro x hx hX
      have hY : x ∈ Y := by rw [← hq.2.2, taxa]; exact List.mem_toFinset.mpr hx
      exact Finset.disjoint_left.mp hxy hX hY
    rw [hq0]
    by_cases h : p = .empty <;> simp [smartFork,h]
  · rw [trace_smartFork, trace_state_self hq le_rfl]
    have hp0 : trace Y p = .empty := by
      apply trace_none
      intro x hx hY
      have hX : x ∈ X := by rw [← hp.2.2, taxa]; exact List.mem_toFinset.mpr hx
      exact Finset.disjoint_left.mp hxy hX hY
    simp [hp0, smartFork]


mutual

/-- Attach the second tree where the first tree carries the shared taxon. -/
def graft (x : Nat) (q : Tree) : Tree → Tree
  | .empty => .empty
  | .tip y => if y = x then q else .tip y
  | .fork a b => .fork (graft x q a) (graft x q b)
  | .gall b l r => .gall (graft x q b) (graftF x q l) (graftF x q r)

def graftF (x : Nat) (q : Tree) : Forest → Forest
  | .nil => .nil
  | .cons a f => .cons (graft x q a) (graftF x q f)

end

theorem graft_eq_empty (x : Nat) {q : Tree} (hne : q ≠ .empty) (d : Tree) :
    graft x q d = .empty ↔ d = .empty := by
  cases d with
  | empty => simp [graft]
  | tip y => by_cases h : y=x <;> simp [graft,h,hne]
  | fork => simp [graft]
  | gall => simp [graft]

private theorem items_graftF (x : Nat) (q : Tree) (f : Forest) :
    (graftF x q f).items = f.items.map (graft x q) := by
  cases f with
  | nil => rfl
  | cons a f => simp [graftF,Forest.items,items_graftF x q f]

private theorem present_graft (x : Nat) {q : Tree} (hne : q ≠ .empty) (d : Tree) :
    present (graft x q d) = (present d).map (graft x q) := by
  simp [present,graft_eq_empty x hne d]
  split <;> rfl

theorem graft_smartFork (x : Nat) {q : Tree} (hne : q ≠ .empty) (a b : Tree) :
    graft x q (smartFork a b) = smartFork (graft x q a) (graft x q b) := by
  by_cases ha : a = .empty <;> by_cases hb : b = .empty <;>
    simp [smartFork,graft_eq_empty x hne,ha,hb,graft]

theorem graft_prepend (x : Nat) {q : Tree} (hne : q ≠ .empty) (a : Tree) (f : Forest) :
    graftF x q (prepend a f) = prepend (graft x q a) (graftF x q f) := by
  by_cases h : a = .empty <;> simp [prepend,graft_eq_empty x hne,h,graftF]

theorem graft_smartGall (x : Nat) {q : Tree} (hne : q ≠ .empty) (b : Tree) (l r : Forest) :
    graft x q (smartGall b l r) = smartGall (graft x q b) (graftF x q l) (graftF x q r) := by
  simp only [smartGall, present_graft x hne, items_graftF, ← List.map_append]
  cases present b ++ l.items ++ r.items with
  | nil => rfl
  | cons a rest => cases rest <;> rfl

mutual

theorem graft_legal (x : Nat) {q : Tree} (hq : legal false q) (hne : q ≠ .empty)
    (d : Tree) (hd : legal false d) : legal false (graft x q d) := by
  cases d with
  | empty => trivial
  | tip y => by_cases h : y=x <;> simp [graft,h,legal,hq]
  | fork a b =>
    obtain ⟨ha,hb,la,lb⟩ := hd
    exact ⟨fun h => ha ((graft_eq_empty x hne a).mp h),
      fun h => hb ((graft_eq_empty x hne b).mp h), graft_legal x hq hne a la, graft_legal x hq hne b lb⟩
  | gall b l r =>
    obtain ⟨_,hn,hb,hl,hr⟩ := hd
    refine ⟨by simp, ?_, graft_legal x hq hne b hb, graftF_legal x hq hne l hl,
      graftF_legal x hq hne r hr⟩
    simpa only [present_graft x hne, items_graftF, ← List.map_append, List.length_map] using hn

theorem graftF_legal (x : Nat) {q : Tree} (hq : legal false q) (hne : q ≠ .empty)
    (f : Forest) (hf : forestLegal false f) : forestLegal false (graftF x q f) := by
  cases f with
  | nil => trivial
  | cons a f =>
    obtain ⟨ha,hla,hlf⟩ := hf
    exact ⟨fun h => ha ((graft_eq_empty x hne a).mp h), graft_legal x hq hne a hla,
      graftF_legal x hq hne f hlf⟩

end

mutual

theorem leaves_graft (x : Nat) (q d : Tree) :
    leaves (graft x q d) = (leaves d).flatMap (fun y => if y=x then leaves q else [y]) := by
  cases d with
  | empty => rfl
  | tip y => by_cases h : y=x <;> simp [graft,leaves,h]
  | fork a b => simp [graft,leaves,leaves_graft x q a,leaves_graft x q b]
  | gall b l r =>
    simp [graft,leaves,leaves_graft x q b,leaves_graftF x q l,leaves_graftF x q r]

theorem leaves_graftF (x : Nat) (q : Tree) (f : Forest) :
    forestLeaves (graftF x q f) =
      (forestLeaves f).flatMap (fun y => if y=x then leaves q else [y]) := by
  cases f with
  | nil => rfl
  | cons a f => simp [graftF,forestLeaves,leaves_graft x q a,leaves_graftF x q f]

end


mutual

theorem graft_tip_id (x : ℕ) (d : Tree) : graft x (.tip x) d = d := by
  cases d with
  | empty => rfl
  | tip y => by_cases h : y=x <;> simp_all [graft]
  | fork a b => simp [graft, graft_tip_id x a, graft_tip_id x b]
  | gall b l r => simp [graft, graft_tip_id x b, graftF_tip_id x l, graftF_tip_id x r]

theorem graftF_tip_id (x : ℕ) (f : Forest) : graftF x (.tip x) f = f := by
  cases f with
  | nil => rfl
  | cons a f => simp [graftF, graft_tip_id x a, graftF_tip_id x f]

end

mutual

theorem trace_graft (S : Finset Nat) (x : ℕ) (q r : Tree)
    (hx : x ∈ S) (he : trace S q = r) (hne : r ≠ .empty) (d : Tree) :
    trace S (graft x q d) = graft x r (trace S d) := by
  cases d with
  | empty => rfl
  | tip y =>
    by_cases hy : y=x
    · subst y; simp [graft, trace, hx, he]
    · by_cases h : y ∈ S <;> simp [graft, trace, hy,h]
  | fork a b =>
    rw [graft, trace, trace_graft S x q r hx he hne a,
      trace_graft S x q r hx he hne b, trace, graft_smartFork x hne]
  | gall b l s =>
    rw [graft, trace, trace_graft S x q r hx he hne b, trace_graftF S x q r hx he hne l,
      trace_graftF S x q r hx he hne s, trace, graft_smartGall x hne]

theorem trace_graftF (S : Finset Nat) (x : ℕ) (q r : Tree)
    (hx : x ∈ S) (he : trace S q = r) (hne : r ≠ .empty) (f : Forest) :
    traceF S (graftF x q f) = graftF x r (traceF S f) := by
  cases f with
  | nil => rfl
  | cons a f =>
    rw [graftF, traceF, trace_graft S x q r hx he hne a,
      trace_graftF S x q r hx he hne f, traceF, graft_prepend x hne]

end

theorem separator_extension_singleton {X Y : Finset Nat} {x : ℕ} {p q : Tree}
    (hp : State X p) (hq : State Y q) (hxy : X ∩ Y = {x}) :
    ∃ d, State (X ∪ Y) d ∧ trace X d = p ∧ trace Y d = q := by
  have hx : x ∈ X ∧ x ∈ Y := by
    rw [← Finset.mem_inter, hxy]
    simp
  have pX (y : ℕ) : y ∈ leaves p ↔ y ∈ X := by
    rw [← hp.2.2, taxa, List.mem_toFinset]
  have qY (y : ℕ) : y ∈ leaves q ↔ y ∈ Y := by
    rw [← hq.2.2, taxa, List.mem_toFinset]
  have unique_overlap {y : ℕ} (hy₁ : y ∈ X) (hy₂ : y ∈ Y) : y = x := by
    have hy := Finset.mem_inter.mpr ⟨hy₁,hy₂⟩
    simpa [hxy] using hy
  have hne : q ≠ .empty := by
    intro he
    have hh := (qY x).mpr hx.2
    simp [he, leaves] at hh
  let insertLeaves := fun y : ℕ => if y=x then leaves q else [y]
  have hleaves : leaves (graft x q p) = (leaves p).flatMap insertLeaves := leaves_graft x q p
  have htrp : trace Y p = .tip x := by
    apply state_singleton_tip
    rw [← hxy]
    exact trace_state hp Y
  have htrq : trace X q = .tip x := by
    apply state_singleton_tip
    rw [← hxy, Finset.inter_comm]
    exact trace_state hq X
  refine ⟨graft x q p, ⟨graft_legal x hq.1 hne p hp.1, ?_, ?_⟩, ?_, ?_⟩
  · rw [hleaves, List.nodup_flatMap]
    refine ⟨?_, hp.2.1.imp_of_mem ?_⟩
    · intro y _
      by_cases h : y=x <;> simp [insertLeaves,h,hq.2.1]
    · intro a b ha hb hab
      change List.Disjoint (insertLeaves a) (insertLeaves b)
      intro y hya hyb
      by_cases he₁ : a=x <;> by_cases he₂ : b=x <;> simp [insertLeaves,he₁,he₂] at hya hyb
      · exact hab (he₁.trans he₂.symm)
      · exact he₂ (unique_overlap ((pX b).mp hb) ((qY b).mp (hyb ▸ hya)))
      · exact he₁ (unique_overlap ((pX a).mp ha) ((qY a).mp (hya ▸ hyb)))
      · exact hab (hya.symm.trans hyb)
  · ext y
    simp only [taxa, hleaves, List.mem_toFinset, List.mem_flatMap, Finset.mem_union]
    constructor
    · rintro ⟨u,hu,hy⟩
      by_cases h : u=x
      · exact Or.inr ((qY y).mp (by simpa [insertLeaves,h] using hy))
      · have he : y=u := by simpa [insertLeaves,h] using hy
        exact Or.inl (he ▸ (pX u).mp hu)
    · rintro (hy | hy)
      · by_cases h : y=x
        · subst y
          exact ⟨x,(pX _).mpr hx.1,by simpa [insertLeaves] using (qY _).mpr hx.2⟩
        · exact ⟨y,(pX _).mpr hy,by simp [insertLeaves,h]⟩
      · exact ⟨x,(pX _).mpr hx.1,by simpa [insertLeaves] using (qY _).mpr hy⟩
  · rw [trace_graft X x q (.tip x) hx.1 htrq (by simp), graft_tip_id,
      trace_state_self hp le_rfl]
  · rw [trace_graft Y x q q hx.2 (trace_state_self hq le_rfl) hne,
      htrp]
    simp [graft]

end TrinetBlocks
