module

public import BlobAmplification.Selection

@[expose] public section

namespace BlobAmplification

variable {α : Type*} [DecidableEq α]

open Finset

variable {T : Table α} {U X : Finset α} {a c d : α}

/-- `lem:basis` The construction uses at most one seed per additional taxon. -/
theorem basis_size (T : Table α) (a c d : α) (old todo : List α) :
    (basis T a c d old todo).card ≤ todo.length := by
  induction todo generalizing old with
  | nil => simp [basis]
  | cons y l ih =>
    rw [basis,List.length_cons]
    exact (card_insert_le _ _).trans (Nat.add_le_add_right (ih _) _)

theorem baseSet_cons (a c d y : α) (l : List α) :
    baseSet a c d (y::l) = insert y (baseSet a c d l) := by
  ext
  simp [baseSet,or_left_comm]

/-- `lem:basis` The constructed rows contain the anchors and force the extended full family. -/
theorem basis_spec (hT : Matching U T) (hac : a ≠ c) (had : a ≠ d) (hcd : c ≠ d)
    (old todo : List α) (ha : a ∉ old) (hn : todo.Nodup)
    (hj : ∀ y ∈ todo, y ∉ baseSet a c d old)
    (hu : baseSet a c d old ∪ todo.toFinset ⊆ U) :
    (∀ q ∈ basis T a c d old todo, q ∈ quartets U ∧ a ∈ q ∧ c ∈ q) ∧
    ∀ B, Closed U T B → quartets (baseSet a c d old) ⊆ B →
      basis T a c d old todo ⊆ B → quartets (baseSet a c d old ∪ todo.toFinset) ⊆ B := by
  induction todo generalizing old with
  | nil => simp [basis]
  | cons y l ih =>
    let X := baseSet a c d old
    have hy : y ∉ X := hj y (by simp)
    have haX : a ∈ X := by simp [X,baseSet]
    have hay : a ≠ y := fun h => hy (h ▸ haX)
    have hc : c ∈ X.erase a := by simp [X,baseSet,hac.symm]
    have hd : d ∈ X.erase a := by simp [X,baseSet,had.symm]
    obtain ⟨hyl,hn⟩ := List.nodup_cons.mp hn
    have heq : baseSet a c d old ∪ (y::l).toFinset =
        baseSet a c d (y::old) ∪ l.toFinset := by
      rw [baseSet_cons]
      ext x
      simp only [mem_union,List.mem_toFinset,List.mem_cons,mem_insert]
      tauto
    rw [heq] at hu
    have htail : ∀ v ∈ l, v ∉ baseSet a c d (y :: old) := by
      intro v hv
      rw [baseSet_cons,mem_insert]
      exact not_or.mpr ⟨fun e => hyl (e ▸ hv),hj v (List.mem_cons_of_mem _ hv)⟩
    obtain ⟨hvalid,hcover⟩ := ih (y::old) (by simp [hay,ha]) hn htail hu
    have hsub : insert y X ⊆ U := by
      rw [baseSet_cons] at hu
      exact subset_union_left.trans hu
    have ht (v) : v ∈ X.erase a ↔ v = c ∨ v = d ∨ v ∈ old := by
      simp only [X, baseSet, mem_erase, mem_union, mem_insert, mem_singleton, List.mem_toFinset]
      constructor
      · tauto
      intro h
      refine ⟨?_, by tauto⟩
      rintro rfl
      tauto
    rw [basis,heq]
    constructor
    · intro q hq
      rcases mem_insert.mp hq with rfl | hq
      · obtain ⟨z,_,_,he,hq,_⟩ := seedRow_spec (T := T) (old := old) haX hy hc hd hcd
          (fun v h => (ht v).mpr (Or.inr (Or.inr h)))
        exact ⟨quartets_mono hsub hq,by simp [he]⟩
      · exact hvalid _ hq
    intro B hC hold hseed
    have hq := hseed (mem_insert_self _ _)
    have hfull := one_step (hT.restrict hsub) haX hy hc hd hcd ht
      (hC.restrict hsub) hold hq
    apply hcover B hC
    · rw [baseSet_cons]
      exact hfull
    · exact fun _ h => hseed (mem_insert_of_mem h)
omit [DecidableEq α] in
theorem quartets_empty {X : Finset α} (h : X.card < 4) : quartets X = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro q hq
  obtain ⟨hs,hq⟩ := mem_powersetCard.mp hq
  have := card_le_card hs
  omega

/-- `thm:extra` A complete initial block only contributes its size minus three to the weight bound. -/
theorem extra_bound (U X : Finset α) (T : Table α) (s : Finset (Finset α))
    (hx : 3 ≤ X.card) (hs : s ⊆ quartets U) :
    (closure U T (quartets X ∪ s)).card ≤ (X.card + s.card).choose 4 := by
  by_cases h : X.card < 4
  · rw [quartets_empty h,empty_union, show X.card = 3 by omega,Nat.add_comm]
    exact closure_card_bound U T s hs
  let b : Block α := (X,X.card - 3)
  let F := initialForest s
  have hG : Good F :=
    initialForest_good _ (fun q hq => (mem_powersetCard.mp (hs hq)).2)
  have hgood : Good (insert b F) := by
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · simp only [b]
      constructor <;> omega
    · exact hG _ hz
  have hmass : mass (insert b F) ≤ X.card - 3 + s.card := by
    have hf : mass F = s.card := initialForest_mass s
    by_cases hb : b ∈ F
    · rw [insert_eq_of_mem hb,hf]
      omega
    · unfold mass at hf ⊢
      rw [sum_insert hb,hf]
  obtain ⟨G,hg,hstable,href,hm⟩ := stable_envelope_exists _ hgood
  have hcover : quartets X ∪ s ⊆ shell G := by
    intro q hq
    rcases mem_union.mp hq with hq | hq
    · obtain ⟨z,hz,hsub⟩ := href b (mem_insert_self _ _)
      obtain ⟨hq,hcard⟩ := mem_powersetCard.mp hq
      exact mem_shell_iff.mpr ⟨z,hz,hq.trans hsub,hcard⟩
    · have hb : (q,1) ∈ F := mem_image.mpr ⟨q,hq,rfl⟩
      obtain ⟨z,hz,hsub⟩ := href (q,1) (mem_insert_of_mem hb)
      exact mem_shell_iff.mpr ⟨z,hz,hsub,(mem_powersetCard.mp (hs hq)).2⟩
  have hsub := closure_least hcover (stable_shell_closed hstable U T)
  exact (card_le_card hsub).trans
    ((shell_card_bound G hg).trans (Nat.choose_le_choose _ (by omega)))

/-- `thm:extra` A given full block reduces the additional seed lower bound. -/
theorem need_extra (U X : Finset α) (T : Table α) (s : Finset (Finset α))
    (hx : 3 ≤ X.card) (hs : s ⊆ quartets U)
    (hfull : closure U T (quartets X ∪ s) = quartets U) :
    U.card - X.card ≤ s.card := by
  have hbound := extra_bound U X T s hx hs
  rw [hfull,quartets,card_powersetCard] at hbound
  by_contra hn
  have hmono := Nat.choose_le_choose 4 (show X.card + s.card + 1 ≤ U.card by omega)
  have hstrict := amplification_lt_succ (X.card + s.card - 3)
  unfold amplification at hstrict
  rw [show X.card + s.card - 3 + 3 = X.card + s.card by omega,
    show X.card + s.card - 3 + 1 + 3 = X.card + s.card + 1 by omega] at hstrict
  omega

end BlobAmplification
