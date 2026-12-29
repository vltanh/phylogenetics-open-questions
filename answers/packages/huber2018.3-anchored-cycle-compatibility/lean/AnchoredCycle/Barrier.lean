module

public import AnchoredCycle.BarrierDefs
public import AnchoredCycle.Girth
public import AnchoredCycle.Anchored
public import AnchoredCycle.Unanchored
public import AnchoredCycle.Obstruction

@[expose] public section

namespace AnchoredCycle.Sparse

open Finset
variable {α : Type*} [DecidableEq α] {d : ℕ} {s : Color → α → α}

theorem support_eq (s : Color → α → α) (i : α) :
    (anchored s i).support = insert none ((block s i).image some) := by
  simp [anchored, cycleQ, block_eq]

theorem supports_small (hs : Safe (2*d) s) (hd : 2 ≤ d) {i j : α} (hne : i ≠ j) :
    ((anchored s i).support ∩ (anchored s j).support).card ≤ 2 := by
  have he : (anchored s i).support ∩ (anchored s j).support =
      insert none ((block s i ∩ block s j).image some) := by
    rw [support_eq,support_eq]
    ext x
    cases x <;> simp
  rw [he,card_insert_of_notMem (by simp),card_image_of_injective _ (Option.some_injective _)]
  have := hit_once hs hd hne
  omega

theorem supports_distinct (hs : Safe (2*d) s) (hd : 2 ≤ d) :
    Function.Injective (fun i => (anchored s i).support) := by
  intro i j he
  by_contra hn
  have h := supports_small hs hd hn
  change (anchored s i).support = (anchored s j).support at he
  rw [he,inter_self,support_eq,card_insert_of_notMem (by simp),
    card_image_of_injective _ (Option.some_injective _), block_size hs (by omega)] at h
  omega

variable [Fintype α] [Nonempty α]

omit [Nonempty α] in
theorem system_sparse (hs : Safe (2*d) s) (hd : 2 ≤ d) : SparseSupport (system s) := by
  intro q hq r hr hn
  obtain ⟨i,_,rfl⟩ := mem_image.mp hq
  obtain ⟨j,_,rfl⟩ := mem_image.mp hr
  exact supports_small hs hd (fun h => hn (by rw [h]))

/-- `thm:barrier` The full system is incompatible. -/
theorem impossible (hs : Safe (2*d) s) (n : Cactus α) (hn : On Finset.univ n) :
    ¬ ∀ i, Displays n (T s i) := by
  intro h
  have hne : frontier n ≠ [] := by
    intro h0
    have he := hn.2.2
    rw [h0] at he
    obtain ⟨x,hx⟩ := (univ_nonempty : (univ : Finset α).Nonempty)
    rw [← he] at hx
    simp at hx
  let b := (frontier n).head hne
  let k := s 1 b
  have hm : s 1 k = b := hs.1 1 b
  have hh := displayed_implies_between (h k)
  rw [T,hm] at hh
  exact first_not_between hn.2.1 hne _ _ hh

theorem large_universe (hs : Safe (2*d) s) : d < Fintype.card α := by
  by_contra! h
  have hp := private_lower hs univ_nonempty (by simpa using h)
  have hh := card_le_univ (privateTaxa s univ)
  rw [card_univ] at hp
  omega

/-- `thm:barrier` Small subfamilies have completions and give no new atomic consequence. -/
theorem bounded_premises (hs : Safe (2*d) s) (hd : 2 ≤ d) : Barrier d s := by
  have hp := system_sparse hs hd
  refine ⟨supports_distinct hs hd,hp,(lift_closed_iff _).mpr (sparse_support_closed hp),
    impossible hs,?_⟩
  intro F hc
  refine ⟨?_,fun _ _ _ => anchored_consequence hs hc,
    fun _ _ _ _ => unanchored_counterexample hs hc⟩
  obtain ⟨f,hf,he⟩ := local_fit hs hc
  obtain ⟨l,hl,_⟩ := order_of_fit hf he
  have hc' : 3 ≤ (univ : Finset α).card := by
    have := large_universe hs
    rw [card_univ]
    omega
  have hm : l.toFinset = univ := by ext i; simp [hl.2.1 i]
  exact ⟨l,hl,singleCycle_on hl.1 hm hc',
    fun _ hi => (singleCycle_displays_iff _ _).mpr (hl.2.2 _ hi)⟩

/-- `thm:barrier` Every premise bound has a finite counterexample. -/
theorem no_bounded_rules (d : ℕ) (hd : 3 ≤ d) :
    ∃ n : ℕ, d < n ∧ ∃ s : Color → Fin n → Fin n, Barrier d s := by
  obtain ⟨n,hn,s,hs⟩ := numbered_safe (2*d)
  let _ : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  refine ⟨n, ?_,s,bounded_premises hs (by omega)⟩
  simpa using large_universe hs

end AnchoredCycle.Sparse
