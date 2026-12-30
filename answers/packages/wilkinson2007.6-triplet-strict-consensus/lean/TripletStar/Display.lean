module

public import TripletStar.Contractions
public import TripletStar.WeightedDefs

public section
namespace TripletStar

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem exclusivity (A B : Mask) (hd : disjoint A B = true) (i : Taxon) :
    ¬ (has A i = true ∧ has B i = true) := by
  have all : ∀ A B : Mask, disjoint A B = true → ∀ i : Taxon,
      ¬ (has A i = true ∧ has B i = true) := by decide +kernel
  exact all A B hd i

private theorem event (t : Tree) (ht : Valid t) (q : Triple) :
    hits t q ≤ 1 ∧ (0 < hits t q →
      has (leaves t) q.1 = true ∧ has (leaves t) q.2.1 = true ∧
      has (leaves t) q.2.2 = true ∧ RetainedDisplays t (fun _ => true) q) := by
  induction t with
  | empty | leaf => simp [hits]
  | fork l r il ir =>
    rcases ht with ⟨hl, hr, hd⟩
    obtain ⟨bl, el⟩ := il hl
    obtain ⟨br, er⟩ := ir hr
    have ex := exclusivity _ _ hd
    simp only [hits, leaves, has_union]
    by_cases lp : 0 < hits l q
    · obtain ⟨a, b, c, F, hf, _, hs⟩ := el lp
      have r0 : hits r q = 0 := Nat.eq_zero_of_not_pos fun h => ex _ ⟨a, (er h).1⟩
      have hc : ¬ Cross q (leaves l) (leaves r) := by
        rintro (⟨_, _, h⟩ | ⟨h, _, _⟩)
        · exact ex _ ⟨c, h⟩
        · exact ex _ ⟨a, h⟩
      simp only [hc, ite_false, r0, Nat.add_zero]
      exact ⟨bl, fun _ => ⟨by simp [a], by simp [b], by simp [c],
        F, Or.inr (Or.inl hf), rfl, hs⟩⟩
    by_cases rp : 0 < hits r q
    · obtain ⟨a, b, c, F, hf, _, hs⟩ := er rp
      have hc : ¬ Cross q (leaves l) (leaves r) := by
        rintro (⟨h, _, _⟩ | ⟨_, _, h⟩)
        · exact ex _ ⟨h, a⟩
        · exact ex _ ⟨h, c⟩
      simp only [hc, ite_false, Nat.eq_zero_of_not_pos lp, Nat.zero_add, Nat.add_zero]
      exact ⟨br, fun _ => ⟨by simp [a], by simp [b], by simp [c],
        F, Or.inr (Or.inr hf), rfl, hs⟩⟩
    simp only [Nat.eq_zero_of_not_pos lp, Nat.eq_zero_of_not_pos rp, Nat.zero_add]
    split
    next h =>
      refine ⟨by decide, fun _ => ?_⟩
      rcases h with ⟨a, b, c⟩ | ⟨a, b, c⟩
      · refine ⟨by simp [a], by simp [b], by simp [c], leaves l, Or.inr (Or.inl (own_clade l)),
          rfl, a, b, ?_⟩
        exact Bool.eq_false_iff.mpr (fun h => ex _ ⟨h, c⟩)
      · refine ⟨by simp [a], by simp [b], by simp [c], leaves r, Or.inr (Or.inr (own_clade r)),
          rfl, a, b, ?_⟩
        exact Bool.eq_false_iff.mpr (fun h => ex _ ⟨c, h⟩)
    next => simp

theorem event_unique (t : Tree) (ht : Valid t) (q : Triple) :
    hits t q = if Displays t q then 1 else 0 := by
  have h := (event t ht q).1
  by_cases hd : Displays t q
  · rw [ite_eq_left hd]
    unfold Displays at hd
    omega
  · rw [ite_eq_right hd]
    exact Nat.eq_zero_of_not_pos hd

theorem display_iff (t : Tree) (ht : Valid t) (hf : leaves t = 63) (q : Triple) :
    Displays t q ↔ RetainedDisplays t (fun _ => true) q := by
  exact ⟨fun h => ((event t ht q).2 h).2.2.2, retained_implies_display t _ hf q⟩

theorem exact_fit (t : Tree) (ht : Valid t) : fitScore t = rawScore t := by
  rw [fitScore_eq_score, ← sum_raw]
  unfold score
  exact sum_eq _ _ _ fun q _ => by rw [event_unique t ht]

theorem binary_value (P : List Tree) (t : Tree) (ht : Valid t) (hf : leaves t = 63) :
    (binary t).value P = profileScore P t := by
  unfold Candidate.value binary retainedProfileScore profileScore
  exact sum_eq _ _ _ fun q _ => by simp only [display_iff t ht hf]

theorem full_upper (P : List Tree) (u : Candidate) (hf : u.full) :
    u.value P ≤ profileScore P u.tree := by
  unfold Candidate.value retainedProfileScore profileScore
  apply list_sum_le
  intro q _
  by_cases h : RetainedDisplays u.tree u.keep q
  · simp [h, retained_implies_display _ _ hf.2 q h]
  · simp [h]

theorem cluster_value (P : List Tree) (u v : Candidate) (h : sameClusters u v) :
    u.value P = v.value P := by
  unfold Candidate.value retainedProfileScore
  apply sum_eq
  intro q hq
  have e : RetainedDisplays u.tree u.keep q ↔ RetainedDisplays v.tree v.keep q := by
    constructor
    · rintro ⟨F, hf, hk, hs⟩
      obtain ⟨hf', hk'⟩ := (h F (separates_nontrivial F q hq hs)).mp ⟨hf, hk⟩
      exact ⟨F, hf', hk', hs⟩
    · rintro ⟨F, hf, hk, hs⟩
      obtain ⟨hf', hk'⟩ := (h F (separates_nontrivial F q hq hs)).mpr ⟨hf, hk⟩
      exact ⟨F, hf', hk', hs⟩
  simp only [e]

theorem binary_optimal (P : List Tree) (t : Tree) (ht : Valid t) (hf : leaves t = 63) :
    (binary t).optimal P ↔
    ∀ v, Valid v → leaves v = 63 → profileScore P v ≤ profileScore P t := by
  constructor
  · intro h v hv hfull
    rw [← binary_value P v hv hfull, ← binary_value P t ht hf]
    exact h.2 _ ⟨hv, hfull⟩
  · intro h
    refine ⟨⟨ht, hf⟩, ?_⟩
    intro v hv
    rw [binary_value P t ht hf]
    exact Nat.le_trans (full_upper P v hv) (h _ hv.1 hv.2)

theorem allStar_binary (P : List Tree) (q : Triple) (h : allStar P q) : StarDisplays P q := by
  obtain ⟨F, hf, hs⟩ := h
  refine ⟨F, ?_, hs⟩
  intro t ht hfull ho
  exact (hf _ ((binary_optimal P t ht hfull).mpr ho)).1

end TripletStar
