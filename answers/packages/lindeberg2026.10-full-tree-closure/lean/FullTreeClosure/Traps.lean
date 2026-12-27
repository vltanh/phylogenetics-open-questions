module

public import FullTreeClosure.Mandatory

set_option autoImplicit false

@[expose] public section

namespace FullTreeClosureDraft.Proof
open Finset Relation

open Circuit
variable {N : Type*} [DecidableEq N] {D : Circuit N}
    {u v : N} {b : Bool} {p q : Label (Leaf N)}
    {A : Finset (Comparison (Leaf N))} {S : Finset N}

lemma selected_of_raw (g : Raw A p (pair none)) (k : tag p = some v) : v ∈ selected A :=
  mem_eraseNone.mpr (mem_image.mpr ⟨(p,pair none),mem_filter.mpr ⟨g,rfl⟩,k⟩)

lemma tagged (h : active p) {e : Leaf N} (he : e ∈ p.val) : tag p = e.1 := by
  rcases active_cases h with ⟨y,rfl⟩|⟨i,rfl⟩
  · obtain rfl := mem_singleton.mp (show e ∈ ({y} : Finset (Leaf N)) from he)
    exact diag_tag _
  exact (pair_tag i).trans (pair_point he).symm

variable [Fintype N]

lemma selected_card (h : Same D.order A) : 2 * Fintype.card N + (selected A).card ≤ A.card := by
  let R := A.filter fun a => a.2 = pair none
  have sub : D.mandatory ∪ R ⊆ A :=
    union_subset (forced_comparisons D A h).1 (filter_subset _ _)
  have sep : Disjoint D.mandatory R := by
    rw [disjoint_left]
    rintro ⟨p,q⟩ g k
    obtain ⟨v,b,_,rfl⟩ := mandatory_member.mp g
    exact Option.some_ne_none _ (pair_inj (mem_filter.mp k).2)
  have cap := card_le_card sub
  rw [card_union_of_disjoint sep,mandatory_card] at cap
  exact (Nat.add_le_add_left ((card_eraseNone_le _).trans card_image_le) _).trans cap

noncomputable def openPorts (D : Circuit N) (T : Set N) : Finset (Leaf N) := by
  classical
  exact univ.filter fun e => ∀ v, e.1 = some v → v ∈ T → D.pred v e.2 ∉ T

variable {T : Set N}

lemma open_mem {e : Leaf N} :
    e ∈ openPorts D T ↔ ∀ v, e.1 = some v → v ∈ T → D.pred v e.2 ∉ T := by
  classical
  simp [openPorts]

lemma outside_layer (hv : v ∉ T) : D.layer (some v) ⊆ openPorts D T := by
  intro e he
  rw [open_mem]
  rintro u eq hu hp
  obtain ⟨x,hx,hk⟩ := (mem_filter.mp he).2
  obtain rfl := Option.some.inj (eq.symm.trans hx)
  exact hk.elim (fun k => hv (k ▸ hu)) (fun k => hv (k ▸ hp))

lemma open_closed (D : Circuit N) (t : ∀ v ∈ T, ∃ b, D.pred v b ∈ T)
    (hp : active p) (hne : p ≠ pair none) (k : p.val ⊆ openPorts D T) :
    D.mask p ⊆ openPorts D T := by
  rcases active_cases hp with ⟨x,rfl⟩|⟨i,rfl⟩
  · rw [mask_leaf]
    exact k
  cases i with
  | none => exact (hne rfl).elim
  | some v =>
    rw [mask_pair]
    apply outside_layer
    intro hv
    obtain ⟨j,hj⟩ := t v hv
    exact open_mem.mp (k (pair_mem _ j)) _ rfl hv hj

lemma root_hit (h : Same D.order A) : D.Hits (selected A) := by
  intro T ne t
  by_contra! hn
  have sub : (pair (none : Option N)).val ⊆ openPorts D T := by
    intro e he
    exact open_mem.mpr fun _ k => (Option.some_ne_none _ (k.symm.trans (pair_point he))).elim
  have incoming (p : Label (Leaf N)) (g : Raw A p (pair none)) : p.val ⊆ openPorts D T := by
    intro e he
    apply open_mem.mpr
    intro v k hv
    exact (hn _ (selected_of_raw g ((tagged (same_restricted h _ _ g).1 he).trans k)) hv).elim
  have bound : D.mask (pair none) ⊆ openPorts D T :=
    column_bound (circuitProfile D) A _ _ h (active_pair _) sub incoming
      (fun _ => open_closed D t)
  rw [mask_pair,layer] at bound
  obtain ⟨v,hv⟩ := ne
  obtain ⟨j,hj⟩ := t v hv
  exact open_mem.mp (bound (mem_univ (some v,j))) _ rfl hv hj

/-- `thm:circuit` Comparisons entering the top label meet every predecessor-closed obstruction. -/
theorem decode_circuit (D : Circuit N) (A : Finset (Comparison (Leaf N)))
    (h : Same D.order A) :
    D.Hits (selected A) ∧ 2 * Fintype.card N + (selected A).card ≤ A.card := by
  exact ⟨root_hit h,selected_card h⟩

end FullTreeClosureDraft.Proof
