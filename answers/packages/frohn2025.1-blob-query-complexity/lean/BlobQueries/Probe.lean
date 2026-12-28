module

public import BlobQueries.Fan
public import BlobQueries.Scheduler
public import BlobQueries.ProbeDefs
public import BlobQueries.Counted

@[expose] public section

noncomputable section

namespace BlobQueries.Consensus

open Finset

variable {α H : Type} [DecidableEq α]

variable {F : H → Tree α} {Y A B i j k : Finset α} {P : Finset (Finset α)} {r x : α}
variable {O : QuartetRequest α → Answer} {C : Finset (Finset α)} {t : Triple α}

theorem select_fits [Policy α] (hp : 3 ≤ P.card) (hc : C ⊆ P) :
    (select P C).fits P C := by
  obtain ⟨hl, hn, hs, ht⟩ := front hc hp
  obtain ⟨a,b,c,he⟩ := List.length_eq_three.mp hl
  rw [he] at hn hs ht
  simp [List.nodup_cons] at hn
  simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq] at hs ht
  rw [select, he]
  exact ⟨⟨hs (by simp), hs (by simp), hs (by simp), hn.1.1, hn.1.2, hn.2⟩, ht⟩

theorem Triple.Valid.sub (ht : t.Valid P) : t.blocks ⊆ P := by
  intro i hi
  simp only [Triple.blocks, mem_insert, mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · exact ht.ha
  · exact ht.hb
  · exact ht.hc

theorem Triple.Valid.size (ht : t.Valid P) : t.blocks.card = 3 :=
  card_eq_three.mpr ⟨t.a, t.b, t.c, ht.hab, ht.hac, ht.hbc, rfl⟩

theorem Triple.keep_sub (t : Triple α) (s : Answer) : t.keep s ⊆ t.blocks := by
  cases s <;> simp [Triple.blocks, Triple.keep, picked]

theorem Triple.remaining_size (ht : t.Valid P) (hc : t.blocks ⊆ C) (s : Answer) :
    (t.remaining C s).card + 2 ≤ C.card := by
  have h0 := card_le_card hc
  have hk : (t.keep s).card ≤ 1 := by cases s <;> simp [Triple.keep, picked]
  unfold Triple.remaining
  have hb := card_union_le (C \ t.blocks) (t.keep s)
  rw [card_sdiff_of_subset hc] at hb
  have := ht.size
  omega

variable [Policy α]

theorem Triple.Valid.req_valid (ht : t.Valid P) (pf : Fan F Y P)
    (hx : x ∉ Y) (r : α) : (t.req x r).Valid :=
  pf.valid hx r ht.ha ht.hb ht.hc ht.hab ht.hac ht.hbc

theorem Triple.Valid.keeps (ht : t.Valid P) (pf : Fan F Y P) (hx : x ∉ Y)
    (ho : Exact F O) (r : α) (hi : i ∈ t.blocks) (hw : enlarged F Y x i) :
    i ∈ t.keep (O (t.req x r)) := by
  have hv := ht.req_valid pf hx r
  simp only [Triple.blocks, mem_insert, mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · have h : O (t.req x r) = .first := (ho.first hv).mpr
      (pf.points hx r ht.ha ht.hb ht.hc ht.hab ht.hac hw)
    simp [h, Triple.keep, picked]
  · have h : O (t.req x r) = .second := (ho.second hv).mpr
      (pf.points hx r ht.hb ht.ha ht.hc ht.hab.symm ht.hbc hw)
    simp [h, Triple.keep, picked]
  · have h : O (t.req x r) = .third := (ho.third hv).mpr
      (pf.points hx r ht.hc ht.ha ht.hb ht.hac.symm ht.hbc.symm hw)
    simp [h, Triple.keep, picked]

omit [Policy α] in
theorem test_trace {κ : Type} (o : κ → Answer) (qs : List κ) :
    ∀ q ∈ (evalOracle o (programTest qs)).queries, q ∈ qs := by
  induction qs with
  | nil => simp [programTest, evalOracle]
  | cons q qs ih =>
    cases h : o q <;> simp [programTest, evalOracle, h]
    intro y hy
    exact .inr (ih y hy)

theorem Triple.Valid.checks_iff (ht : t.Valid P) (pf : Fan F Y P) (hx : x ∉ Y)
    (ho : Exact F O) (r : α) (hvote : Quartet F x (rep r t.a) (rep r t.b) (rep r t.c)) :
    allFirst O (t.checks x r P) = true ↔ enlarged F Y x t.a := by
  rw [fan_test_iff pf hx r ht.ha ht.hb ht.hab]
  simp only [allFirst, List.all_eq_true, decide_eq_true_eq, Triple.checks, List.mem_map,
    Policy.mem]
  constructor
  · intro hall k hk hka hkb
    by_cases hkc : k = t.c
    · exact hkc.symm ▸ hvote
    have hv := pf.valid hx r ht.ha ht.hb hk ht.hab hka.symm hkb.symm
    exact (ho.first hv).mp (hall _ ⟨k,
      mem_sdiff.mpr ⟨hk, by simp [Triple.blocks, hka, hkb, hkc]⟩, rfl⟩)
  · rintro h _ ⟨k, hk, rfl⟩
    obtain ⟨hk, hn⟩ := mem_sdiff.mp hk
    have hka : k ≠ t.a := fun e => hn (by simp [Triple.blocks, e])
    have hkb : k ≠ t.b := fun e => hn (by simp [Triple.blocks, e])
    exact (ho.first (pf.valid hx r ht.ha ht.hb hk ht.hab hka.symm hkb.symm)).mpr
      (h k hk hka hkb)

theorem Triple.Valid.verify_spec (ht : t.Valid P) (pf : Fan F Y P) (hx : x ∉ Y)
    (ho : Exact F O) (r : α) (hvote : Quartet F x (rep r t.a) (rep r t.b) (rep r t.c))
    (hall : ∀ i ∈ P, enlarged F Y x i → i = t.a) :
    let R := evalOracle O (t.verify x r P)
    (∀ i, i ∈ R.value ↔ i ∈ P ∧ enlarged F Y x i) ∧
      (∀ q ∈ R.queries, q.Valid) ∧ R.queries.length ≤ P.card - 3 := by
  simp only [Triple.verify, evalOracle_bind, evalOracle, programTest_value, List.append_nil]
  refine ⟨?_, ?_, ?_⟩
  · intro i
    by_cases hok : allFirst O (t.checks x r P) = true
    · rw [ite_eq_left hok, mem_singleton]
      have hw := (ht.checks_iff pf hx ho r hvote).mp hok
      exact ⟨fun e => e.symm ▸ And.intro ht.ha hw, fun h => hall i h.1 h.2⟩
    · rw [ite_eq_right hok]
      refine ⟨fun h => (notMem_empty i h).elim, fun h => ?_⟩
      exact (hok ((ht.checks_iff pf hx ho r hvote).mpr ((hall i h.1 h.2) ▸ h.2))).elim
  · intro q hq
    have hm := test_trace O _ q hq
    simp only [Triple.checks, List.mem_map, Policy.mem, mem_sdiff] at hm
    obtain ⟨k, ⟨hk, hn⟩, rfl⟩ := hm
    exact pf.valid hx r ht.ha ht.hb hk ht.hab
      (fun e => hn (by simp [Triple.blocks, e])) (fun e => hn (by simp [Triple.blocks, e]))
  · refine (programTest_queries O _).trans ?_
    simp only [Triple.checks, List.length_map, order_length, card_sdiff_of_subset ht.sub, ht.size]
    exact le_rfl

theorem Triple.Valid.finish_spec (ht : t.Valid P) (pf : Fan F Y P) (hx : x ∉ Y)
    (ho : Exact F O) (r : α) (hall : ∀ i ∈ P, enlarged F Y x i → i ∈ t.blocks) :
    let R := evalOracle O (t.finish x r P (O (t.req x r)))
    (∀ i, i ∈ R.value ↔ i ∈ P ∧ enlarged F Y x i) ∧
      (∀ q ∈ R.queries, q.Valid) ∧ R.queries.length ≤ P.card - 3 := by
  have hv := ht.req_valid pf hx r
  have hk (i) (hi : i ∈ P) (hw : enlarged F Y x i) :=
    ht.keeps pf hx ho r (hall i hi hw) hw
  cases h : O (t.req x r) with
  | first =>
    refine ht.verify_spec pf hx ho r ((ho.first hv).mp h) ?_
    exact fun i hi hw => by simpa [h, Triple.keep, picked] using hk i hi hw
  | second =>
    have ht' : (Triple.mk t.b t.a t.c).Valid P :=
      ⟨ht.hb, ht.ha, ht.hc, ht.hab.symm, ht.hbc, ht.hac⟩
    refine ht'.verify_spec pf hx ho r ((ho.second hv).mp h) ?_
    exact fun i hi hw => by simpa [h, Triple.keep, picked] using hk i hi hw
  | third =>
    have ht' : (Triple.mk t.c t.a t.b).Valid P :=
      ⟨ht.hc, ht.ha, ht.hb, ht.hac.symm, ht.hbc.symm, ht.hab⟩
    refine ht'.verify_spec pf hx ho r ((ho.third hv).mp h) ?_
    exact fun i hi hw => by simpa [h, Triple.keep, picked] using hk i hi hw
  | unresolved =>
    refine ⟨fun i => ⟨fun h' => (notMem_empty _ h').elim, fun hw => ?_⟩,
      fun _ h' => (List.not_mem_nil h').elim, Nat.zero_le _⟩
    exact (show False by simpa [h, Triple.keep, picked] using hk _ hw.1 hw.2).elim

theorem probe_spec (pf : Fan F Y P) (hx : x ∉ Y) (ho : Exact F O) (r : α) (fuel : ℕ)
    (hc : C ⊆ P) (hall : ∀ i ∈ P, enlarged F Y x i → i ∈ C)
    (hf : C.card + 1 ≤ 2 * fuel) :
    let R := evalOracle O (probe x r P fuel C)
    (∀ i, i ∈ R.value ↔ i ∈ P ∧ enlarged F Y x i) ∧
      (∀ q ∈ R.queries, q.Valid) ∧
        2 * R.queries.length ≤ max C.card 2 + 2 * (P.card - 3) := by
  induction fuel generalizing C with
  | zero => omega
  | succ fuel ih =>
    let u := select P C
    have ht : u.Valid P := (select_fits pf.size hc).1
    have hv := ht.req_valid pf hx r
    have hc' := (select_fits pf.size hc).2
    let s := O (u.req x r)
    change (let R := evalOracle O (if C.card ≤ 3 then u.finish x r P s else
      probe x r P fuel (u.remaining C s))
            (∀ i, i ∈ R.value ↔ i ∈ P ∧ enlarged F Y x i) ∧
              (∀ q ∈ u.req x r :: R.queries, q.Valid) ∧
                2 * (R.queries.length + 1) ≤ max C.card 2 + 2 * (P.card - 3))
    by_cases hsmall : C.card ≤ 3
    · rw [ite_eq_left hsmall] at hc' ⊢
      obtain ⟨hres, hvalid, hbound⟩ := ht.finish_spec pf hx ho r
        (fun i hi hw => hc' (hall i hi hw))
      refine ⟨hres, ?_, ?_⟩
      · exact fun q hq => (List.mem_cons.mp hq).elim (fun e => e.symm ▸ hv) (hvalid q)
      · dsimp only [s]; omega
    · rw [ite_eq_right hsmall] at hc' ⊢
      have hdec := Triple.remaining_size ht hc' s
      have hsub : u.remaining C s ⊆ P :=
        union_subset (sdiff_subset.trans hc) ((u.keep_sub s).trans ht.sub)
      have hwin (i) (hi : i ∈ P) (hw : enlarged F Y x i) : i ∈ u.remaining C s := by
        by_cases hm : i ∈ u.blocks
        · exact mem_union_right _ (ht.keeps pf hx ho r hm hw)
        exact mem_union_left _ (mem_sdiff.mpr ⟨hall i hi hw, hm⟩)
      obtain ⟨hres, hvalid, hbound⟩ := ih hsub hwin (by omega)
      refine ⟨hres, ?_, ?_⟩
      · exact fun q hq => (List.mem_cons.mp hq).elim (fun e => e.symm ▸ hv) (hvalid q)
      · omega

/-- `lem:vote` The final vote and its witnesses certify the branch and the query bound. -/
theorem winner_spec (pf : Fan F Y P) (hx : x ∉ Y) (ho : Exact F O) (r : α) :
    let R := evalOracle O (winner x r P)
    (∀ i, i ∈ R.value ↔ i ∈ P ∧ enlarged F Y x i) ∧
      (∀ q ∈ R.queries, q.Valid) ∧ 2 * R.queries.length ≤ 3 * (P.card - 2) := by
  have h := pf.size
  obtain ⟨hres, hvalid, hbound⟩ := probe_spec pf hx ho r P.card (Subset.refl P)
    (fun _ hi _ => hi) (by omega)
  refine ⟨hres, hvalid, hbound.trans ?_⟩
  omega

end BlobQueries.Consensus
