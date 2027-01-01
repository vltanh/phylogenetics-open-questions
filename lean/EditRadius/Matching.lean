module

public import EditRadius.Metric
public import EditRadius.Distance

@[expose] public noncomputable section

namespace EditRadius

open Finset

section

variable {code : Letter → ℕ} {x y : Text} {s t : Word} {a : Pairs}
  {l m i j n b : ℕ}

/-- The word spells the suffix starting at index `i` and ending just before `l`. -/
private def Reads (code : Letter → ℕ) (x : Text) (i l : ℕ) (s : Word) : Prop :=
  i + s.length = l ∧ ∀ k (hk : k < s.length), s[k] = code (x (i+k))

private theorem reads_spell (code : Letter → ℕ) (l : ℕ) (x : Text) :
    Reads code x 0 l (spell code l x) := by
  simp [Reads, spell]

private theorem Reads.cons (h : Reads code x i l (b :: s)) :
    i < l ∧ b = code (x i) ∧ Reads code x (i+1) l s := by
  obtain ⟨hlen, h⟩ := h
  simp only [List.length_cons] at hlen
  refine ⟨by omega, ?_, by omega, ?_⟩
  · simpa using! h 0 (by simp)
  · intro k hk
    simpa [Nat.add_assoc, Nat.add_comm 1] using! h (k+1) (by simp [hk])

private theorem Reads.split (h : Reads code x i l s) (hi : i < l) :
    ∃ u, s = code (x i) :: u ∧ Reads code x (i+1) l u := by
  cases s with
  | nil =>
    have := h.1
    simp at this
    omega
  | cons b u => exact ⟨u, by rw [h.cons.2.1], h.cons.2.2⟩

/-- Every pair uses positions in the suffixes beginning at `i` and `j`. -/
private def Above (i j : ℕ) (a : Pairs) : Prop :=
  ∀ p ∈ a, i ≤ p.1 ∧ j ≤ p.2

/-- Pairing saves a deletion or insertion, and matching letters save both. -/
private def savings (x y : Text) (a : Pairs) := a.card + (exactPairs x y a).card

private theorem savings_insert (x y : Text) (hne : (i,j) ∉ a) :
    savings x y (insert (i,j) a) = savings x y a + 1 + if x i = y j then 1 else 0 := by
  have hn : (i,j) ∉ exactPairs x y a := fun h => hne (mem_filter.mp h).1
  unfold savings
  unfold exactPairs at hn ⊢
  rw [card_insert_of_notMem hne, filter_insert]
  split
  · rw [card_insert_of_notMem hn]
    omega
  · omega

private theorem insert_head (hi : i < l) (hj : j < m) (ha : aligned l m a)
    (hlo : Above (i+1) (j+1) a) :
    aligned l m (insert (i,j) a) ∧ Above i j (insert (i,j) a) ∧ (i,j) ∉ a := by
  refine ⟨⟨insert_subset_iff.mpr ⟨by simp [hi, hj], ha.1⟩, ?_⟩, ?_, ?_⟩
  · intro p hp q hq
    rcases mem_insert.mp hp with rfl | hp <;> rcases mem_insert.mp hq with rfl | hq
    · simp
    · have := hlo q hq
      simp only
      omega
    · have := hlo p hp
      simp only
      omega
    · exact ha.2 p hp q hq
  · intro p hp
    rcases mem_insert.mp hp with rfl | hp
    · simp
    · have := hlo p hp
      omega
  · intro h
    have := hlo _ h
    simp at this

private theorem matching_of_path (inj : Function.Injective code) (h : Path n s t)
    (hs : Reads code x i l s) (ht : Reads code y j m t) :
    ∃ a, aligned l m a ∧ Above i j a ∧ s.length + t.length ≤ n + savings x y a := by
  induction h generalizing i j with
  | nil => exact ⟨∅, by simp [aligned, Above]⟩
  | drop b _ ih =>
    obtain ⟨a, ha, hlo, he⟩ := ih hs.cons.2.2 ht
    refine ⟨a, ha, ?_, by simp only [List.length_cons]; omega⟩
    intro p hp
    have := hlo p hp
    omega
  | add b _ ih =>
    obtain ⟨a, ha, hlo, he⟩ := ih hs ht.cons.2.2
    refine ⟨a, ha, ?_, by simp only [List.length_cons]; omega⟩
    intro p hp
    have := hlo p hp
    omega
  | @pair n k u v b c hp _ ih =>
    obtain ⟨hi, hb, hu⟩ := hs.cons
    obtain ⟨hj, hc, hv⟩ := ht.cons
    obtain ⟨a, ha, hlo, he⟩ := ih hu hv
    obtain ⟨ha', hlo', hn⟩ := insert_head hi hj ha hlo
    refine ⟨_, ha', hlo', ?_⟩
    have : x i = y j ∨ 1 ≤ k := hp.imp_left fun e => inj (hb.symm.trans (e.trans hc))
    rw [savings_insert x y hn, List.length_cons, List.length_cons]
    split
    · omega
    · have := this.resolve_left (by assumption)
      omega

/-- If both heads occur in the matching, monotonicity forces them to pair together. -/
private theorem first_column (ha : aligned l m a) (hlo : Above i j a)
    (hi : i ≤ l) (hj : j ≤ m) :
    (i < l ∧ Above (i+1) j a) ∨ (j < m ∧ Above i (j+1) a) ∨
    ((i,j) ∈ a ∧ Above (i+1) (j+1) (a.erase (i,j))) ∨
    (i = l ∧ j = m ∧ a = ∅) := by
  rcases a.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
  · simp [Above]
    omega
  have := ha.bounds hp
  have := hlo p hp
  by_cases left : ∀ q ∈ a, i < q.1
  · exact .inl ⟨by omega, fun q hq => ⟨left q hq, (hlo q hq).2⟩⟩
  right
  by_cases right : ∀ q ∈ a, j < q.2
  · exact .inl ⟨by omega, fun q hq => ⟨(hlo q hq).1, right q hq⟩⟩
  push Not at left right
  obtain ⟨q, hq, hq₁⟩ := left
  obtain ⟨r, hr, hr₂⟩ := right
  have hhead : (i,j) ∈ a := by
    have := hlo q hq
    have := hlo r hr
    have := ha.2 r hr q hq
    rw [show (i,j) = q from Prod.ext (by omega) (by omega)]
    exact hq
  refine .inr (.inl ⟨hhead, ?_⟩)
  intro v hv
  obtain ⟨hne, hv⟩ := mem_erase.mp hv
  have := hlo v hv
  have hlt := ha.2 (i,j) hhead v hv
  have ne : v.1 ≠ i := fun e => hne (ha.left hv hhead e)
  simp only at hlt
  omega

private theorem path_of_matching (hs : Reads code x i l s) (ht : Reads code y j m t)
    (ha : aligned l m a) (hlo : Above i j a) :
    ∃ n, Path n s t ∧ n + savings x y a = s.length + t.length := by
  generalize hz : s.length + t.length = z
  induction z using Nat.strong_induction_on generalizing s t a i j with
  | ind z ih =>
    have := hs.1
    have := ht.1
    rcases first_column ha hlo (by omega) (by omega) with
      ⟨hi, hlo'⟩ | ⟨hj, hlo'⟩ | ⟨hp, hlo'⟩ | ⟨rfl, rfl, rfl⟩
    · obtain ⟨u, rfl, hu⟩ := hs.split hi
      simp only [List.length_cons] at hz
      obtain ⟨n, h, he⟩ := ih _ (by omega) hu ht ha hlo' rfl
      exact ⟨_, h.drop _, by omega⟩
    · obtain ⟨v, rfl, hv⟩ := ht.split hj
      simp only [List.length_cons] at hz
      obtain ⟨n, h, he⟩ := ih _ (by omega) hs hv ha hlo' rfl
      exact ⟨_, h.add _, by omega⟩
    · obtain ⟨hi, hj⟩ := ha.bounds hp
      obtain ⟨u, rfl, hu⟩ := hs.split hi
      obtain ⟨v, rfl, hv⟩ := ht.split hj
      simp only [List.length_cons] at hz
      have ha' : aligned l m (a.erase (i,j)) :=
        ⟨(erase_subset _ _).trans ha.1, fun p h q g =>
          ha.2 p (mem_of_mem_erase h) q (mem_of_mem_erase g)⟩
      obtain ⟨n, h, he⟩ := ih _ (by omega) hu hv ha' hlo' rfl
      have hstep := savings_insert x y (notMem_erase (i,j) a)
      rw [insert_erase hp] at hstep
      split at hstep
      · rename_i e
        exact ⟨_, h.pair (i:=0) (.inl (congrArg code e)), by omega⟩
      · exact ⟨_, h.pair (i:=1) (.inr le_rfl), by omega⟩
    · have es : s = [] := List.eq_nil_of_length_eq_zero (by omega)
      have et : t = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst s t
      exact ⟨0, .nil, by simpa [savings, exactPairs] using hz⟩

end

/-- **Lemma 20** (`lem:matching`). Minimum increasing matching expense equals alignment distance under every injective coding. -/
theorem matching_distance (code : Letter → ℕ) (inj : Function.Injective code)
    (l m : ℕ) (x y : Text) :
    edit l m x y = lev (spell code l x) (spell code m y) := by
  have hs := reads_spell code l x
  have ht := reads_spell code m y
  have := hs.1
  have := ht.1
  apply le_antisymm
  · obtain ⟨a, ha, _, he⟩ := matching_of_path inj ((lev_iff _ _ _).mp le_rfl) hs ht
    have := accounting ha x y
    unfold savings at he
    exact (edit_le ha x y).trans (by omega)
  · obtain ⟨a, ha, he⟩ := optimal l m x y
    obtain ⟨n, h, hn⟩ := path_of_matching hs ht ha (by simp [Above])
    have := accounting ha x y
    unfold savings at hn
    exact ((lev_iff _ _ _).mpr h).trans (by omega)

end EditRadius
