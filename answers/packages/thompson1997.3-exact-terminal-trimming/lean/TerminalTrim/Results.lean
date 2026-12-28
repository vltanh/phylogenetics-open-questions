module

public import TerminalTrim.Defs

@[expose] public section

open scoped ENNReal

namespace TerminalTrim

theorem countPrefix_mono {n rows : ℕ} (p : Problem n rows) (i : Fin rows) :
    Monotone (countPrefix p i) := by
  intro a b hab
  unfold countPrefix
  apply Finset.card_le_card
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  exact ⟨hj.1.trans_le hab, hj.2⟩

private def admissible {n rows : ℕ} (p : Problem n rows) (i : Fin rows) (r l : ℕ) : Prop :=
  l ≤ r ∧ countPrefix p i l + p.minimum i ≤ countPrefix p i r

private theorem admissible_left {n rows : ℕ} {p : Problem n rows} {i : Fin rows}
    {r l m : ℕ} (h : admissible p i r m) (hle : l ≤ m) : admissible p i r l :=
  ⟨hle.trans h.1, (Nat.add_le_add_right (countPrefix_mono p i hle) _).trans h.2⟩

private theorem admissible_right {n rows : ℕ} {p : Problem n rows} {i : Fin rows}
    {r s l : ℕ} (h : admissible p i r l) (hle : r ≤ s) : admissible p i s l :=
  ⟨h.1.trans hle, h.2.trans (countPrefix_mono p i hle)⟩

private theorem nextLeft_spec (old : Option ℕ) (l : ℕ) :
    l < nextLeft old ↔ ∃ cap, old = some cap ∧ l ≤ cap := by
  cases old <;> simp [nextLeft]

private theorem advanceRow_spec {n rows : ℕ} (p : Problem n rows) (i : Fin rows)
    (r fuel : ℕ) (old : Option ℕ) (hfuel : r < nextLeft old + fuel)
    (hprev : ∀ l < nextLeft old, admissible p i r l) :
    ∀ l, l < nextLeft (advanceRow p i r fuel old) ↔ admissible p i r l := by
  induction fuel generalizing old with
  | zero =>
    intro l
    rw [advanceRow]
    exact ⟨hprev l, fun hl => by have := hl.1; omega⟩
  | succ fuel ih =>
    by_cases hs : admissible p i r (nextLeft old)
    · have hr : r < nextLeft (some (nextLeft old)) + fuel := by change r < nextLeft old + 1 + fuel; omega
      have hp : ∀ l < nextLeft (some (nextLeft old)), admissible p i r l := by
        intro l hl
        change l < nextLeft old + 1 at hl
        exact admissible_left hs (by omega)
      rw [advanceRow, ite_eq_left (show nextLeft old ≤ r ∧ _ ≤ _ from hs)]
      exact ih _ hr hp
    · intro l
      rw [advanceRow, ite_eq_right (show ¬ (nextLeft old ≤ r ∧ _ ≤ _) from hs)]
      exact ⟨hprev l, fun hl => by
        by_contra! hn
        exact hs (admissible_left hl hn)⟩

private theorem rowScan_spec {n rows : ℕ} (p : Problem n rows) (i : Fin rows)
    (fuel r offset : ℕ) (old : Option ℕ) (hi : offset < fuel)
    (hprev : ∀ l < nextLeft old, admissible p i r l) :
    ∀ l, (∃ cap, (rowScan p i r fuel old)[offset]? = some (some cap) ∧ l ≤ cap) ↔
      admissible p i (r + offset) l := by
  induction fuel generalizing r offset old with
  | zero => omega
  | succ fuel ih =>
    let curr := advanceRow p i r (r+2) old
    have hcurr := advanceRow_spec p i r (r+2) old (by omega) hprev
    cases offset with
    | zero =>
      intro l
      simpa only [rowScan, List.getElem?_cons_zero, Option.some.injEq, Nat.add_zero, ← nextLeft_spec]
        using hcurr l
    | succ offset =>
      have hnew : ∀ l < nextLeft curr, admissible p i (r+1) l := fun l hl =>
        admissible_right ((hcurr l).mp hl) (Nat.le_succ _)
      intro l
      rw [show r + (offset+1) = r+1+offset by omega]
      simpa only [rowScan, List.getElem?_cons_succ] using
        ih (r+1) offset curr (by omega) hnew l

theorem row_limit_characterization {n rows : ℕ} (p : Problem n rows)
    (i : Fin rows) (r : Fin (n + 1)) (l : ℕ) :
    (∃ cap, (rowLimits p i)[r.val]? = some (some cap) ∧ l ≤ cap) ↔
      l ≤ r.val ∧ countPrefix p i l + p.minimum i ≤ countPrefix p i r.val := by
  simpa only [rowLimits, Nat.zero_add, admissible] using
    rowScan_spec p i (n+1) 0 r.val none r.isLt (by simp [nextLeft]) l

private def allows (limits : List (Option ℕ)) (r l : ℕ) : Prop :=
  ∃ cap, limits[r]? = some (some cap) ∧ l ≤ cap

private def fitsLeft {n rows : ℕ} (p : Problem n rows) (r l : ℕ) : Prop :=
  l ≤ r ∧ l ≤ p.leftCap.val ∧
    ∀ i, countPrefix p i l + p.minimum i ≤ countPrefix p i r

private theorem fitsLeft_right {n rows : ℕ} {p : Problem n rows} {r s l : ℕ}
    (h : fitsLeft p r l) (hrs : r ≤ s) : fitsLeft p s l :=
  ⟨h.1.trans hrs, h.2.1, fun i => (h.2.2 i).trans (countPrefix_mono p i hrs)⟩

private theorem allows_zip (ls rs : List (Option ℕ)) (r l : ℕ) :
    allows (ls.zipWith minLimit rs) r l ↔ allows ls r l ∧ allows rs r l := by
  unfold allows
  rw [List.getElem?_zipWith]
  cases ls[r]? with
  | none => simp
  | some a =>
    cases rs[r]? with
    | none => simp
    | some b =>
      cases a <;> cases b <;> simp [minLimit, Nat.le_min]

private theorem rowScan_length {n rows : ℕ} (p : Problem n rows) (i : Fin rows) (r fuel : ℕ)
    (state : Option ℕ) : (rowScan p i r fuel state).length = fuel := by
  induction fuel generalizing r state with
  | zero => rfl
  | succ fuel ih => simp [rowScan, ih]

private theorem foldLimits_length {n rows : ℕ} (p : Problem n rows)
    (is : List (Fin rows)) (ls : List (Option ℕ)) (hlen : ls.length = n+1) :
    (is.foldl (fun limits i => limits.zipWith minLimit (rowLimits p i)) ls).length = n+1 := by
  induction is generalizing ls with
  | nil => exact hlen
  | cons i is ih =>
    apply ih
    simp [List.length_zipWith, hlen, rowLimits, rowScan_length]

private theorem foldLimits_allows {n rows : ℕ} (p : Problem n rows) (r : Fin (n+1)) (l : ℕ)
    (is : List (Fin rows)) (ls : List (Option ℕ)) :
    allows (is.foldl (fun limits i => limits.zipWith minLimit (rowLimits p i)) ls) r.val l ↔
      allows ls r.val l ∧ ∀ i ∈ is, admissible p i r.val l := by
  induction is generalizing ls with
  | nil => simp
  | cons i is ih =>
    rw [List.foldl_cons, ih, allows_zip]
    have hrow : allows (rowLimits p i) r.val l ↔ admissible p i r.val l :=
      row_limit_characterization p i r l
    rw [hrow]
    simp only [List.mem_cons, forall_eq_or_imp]
    tauto

private theorem combinedLimits_length {n rows : ℕ} (p : Problem n rows) :
    (combinedLimits p).length = n+1 :=
  foldLimits_length p _ _ (by simp)

private theorem combinedLimits_allows {n rows : ℕ} (p : Problem n rows) (r : Fin (n+1)) (l : ℕ) :
    allows (combinedLimits p) r.val l ↔ fitsLeft p r.val l := by
  unfold combinedLimits
  rw [foldLimits_allows]
  simp only [List.mem_finRange, true_implies, allows, List.getElem?_map,
    List.getElem?_range r.isLt, Option.map_some, Option.some.injEq, exists_eq_left', Nat.le_min]
  constructor
  · rintro ⟨⟨h1,h2⟩,h3⟩
    exact ⟨h1,h2,fun i => (h3 i).2⟩
  · rintro ⟨h1,h2,h3⟩
    exact ⟨⟨h1,h2⟩,fun i => ⟨h1,h3 i⟩⟩

private def cutKey {n rows : ℕ} (p : Problem n rows) (c : Cut) : ℚ ×ₗ (ℕ ×ₗ ℕᵒᵈ) :=
  toLex (value p c, toLex (c.right - c.left, OrderDual.toDual c.left))

private theorem preferred_iff {n rows : ℕ} (p : Problem n rows) (a b : Cut) :
    preferred p a b ↔ cutKey p b < cutKey p a := by
  simp only [preferred, cutKey, Prod.Lex.toLex_lt_toLex]
  change _ ↔ value p b < value p a ∨ value p b = value p a ∧
    (b.right-b.left < a.right-a.left ∨ b.right-b.left = a.right-a.left ∧ a.left < b.left)
  tauto

private theorem cutKey_injective {n rows : ℕ} (p : Problem n rows) {a b : Cut}
    (ha : a.left ≤ a.right) (hb : b.left ≤ b.right) (hk : cutKey p a = cutKey p b) : a = b := by
  unfold cutKey at hk
  have h := congrArg Prod.snd (toLex.injective hk)
  have hw := congrArg Prod.fst (toLex.injective h)
  have hl := congrArg Prod.snd (toLex.injective h)
  have he : a.left = b.left := hl
  have hw' : a.right-a.left = b.right-b.left := hw
  have hr : a.right = b.right := by omega
  cases a
  cases b
  simp_all

private theorem outranks_iff {n rows : ℕ} (p : Problem n rows) (a b : Cut) :
    outranks p a b = true ↔ cutKey p b < cutKey p a := by
  rw [← preferred_iff]
  simp only [outranks, preferred, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  tauto

private def leftStateOK {n rows : ℕ} (p : Problem n rows) (next best : ℕ) : Prop :=
  (best < next ∨ next = 0 ∧ best = 0) ∧ ∀ l < next,
    leftGain p l < leftGain p best ∨ leftGain p l = leftGain p best ∧ best ≤ l

private theorem advanceBestLeft_spec {n rows : ℕ} (p : Problem n rows)
    (cap fuel next best : ℕ) (hnext : next ≤ cap+1) (hfuel : cap < next+fuel)
    (hok : leftStateOK p next best) :
    (advanceBestLeft p cap fuel next best).1 = cap+1 ∧
      leftStateOK p (advanceBestLeft p cap fuel next best).1
        (advanceBestLeft p cap fuel next best).2 := by
  induction fuel generalizing next best with
  | zero =>
    rw [advanceBestLeft]
    exact ⟨by change next = cap+1; omega, hok⟩
  | succ fuel ih =>
    by_cases hcap : next ≤ cap
    · rw [advanceBestLeft, ite_eq_left hcap]
      by_cases hgt : leftGain p best < leftGain p next
      · rw [ite_eq_left hgt]
        apply ih _ _ (by omega) (by omega)
        refine ⟨Or.inl (Nat.lt_succ_self _), ?_⟩
        intro l hl
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hl) with he | he
        · subst l
          exact Or.inr ⟨rfl, le_rfl⟩
        · exact Or.inl ((hok.2 l he).elim (fun h => h.trans hgt) (fun h => h.1 ▸ hgt))
      · rw [ite_eq_right hgt]
        apply ih _ _ (by omega) (by omega)
        have hb : best ≤ next := hok.1.elim Nat.le_of_lt (fun h => by omega)
        refine ⟨Or.inl (Nat.lt_succ_of_le hb), ?_⟩
        intro l hl
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hl) with he | he
        · subst l
          exact (lt_or_eq_of_le (le_of_not_gt hgt)).elim Or.inl
            (fun h => Or.inr ⟨h,hb⟩)
        · exact hok.2 l he
    · rw [advanceBestLeft, ite_eq_right hcap]
      exact ⟨by omega, hok⟩

private theorem sameRight_key_le {n rows : ℕ} (p : Problem n rows) (r l best : ℕ)
    (hl : l ≤ r) (hb : best ≤ r)
    (h : leftGain p l < leftGain p best ∨ leftGain p l = leftGain p best ∧ best ≤ l) :
    cutKey p ⟨l,r⟩ ≤ cutKey p ⟨best,r⟩ := by
  cases h with
  | inl h =>
    apply le_of_lt
    apply (preferred_iff p _ _).mp
    exact Or.inl (by unfold value; dsimp; linarith)
  | inr h =>
    rcases eq_or_lt_of_le h.2 with he | he
    · subst l
      exact le_rfl
    · apply le_of_lt
      apply (preferred_iff p _ _).mp
      exact Or.inr (Or.inl ⟨by simp [value, h.1], by dsimp; omega⟩)

private theorem considerRight_spec {n rows : ℕ} (p : Problem n rows) (r : ℕ)
    (limit : Option ℕ) (state : ℕ × ℕ) (best : Cut) (hr : r ≤ n)
    (hcap : ∀ l, l < nextLeft limit ↔ fitsLeft p r l)
    (hstate : leftStateOK p state.1 state.2)
    (hvisited : ∀ l < state.1, fitsLeft p r l) (hbest : feasible p best) :
    let step := considerRight p r limit state best
    leftStateOK p step.1.1 step.1.2 ∧
      (∀ l < step.1.1, fitsLeft p r l) ∧
      feasible p step.2 ∧ cutKey p best ≤ cutKey p step.2 ∧
      ∀ l, p.rightFloor.val ≤ r → fitsLeft p r l → cutKey p ⟨l,r⟩ ≤ cutKey p step.2 := by
  cases limit with
  | none =>
    change leftStateOK p state.1 state.2 ∧ (∀ l < state.1, fitsLeft p r l) ∧
      feasible p best ∧ cutKey p best ≤ cutKey p best ∧ _
    exact ⟨hstate,hvisited,hbest,le_rfl,fun l _ h => False.elim (Nat.not_lt_zero l ((hcap l).mpr h))⟩
  | some cap =>
    by_cases hfloor : r < p.rightFloor.val
    · simp only [considerRight, ite_eq_left hfloor]
      exact ⟨hstate,hvisited,hbest,le_rfl,fun _ h _ => False.elim (hfloor.not_ge h)⟩
    · have ha : cap ≤ r := ((hcap cap).mp (Nat.lt_succ_self cap)).1
      have hnext : state.1 ≤ cap+1 := by
        by_contra! hn
        exact (Nat.lt_irrefl _) ((hcap (cap+1)).mpr (hvisited (cap+1) hn))
      let updated := advanceBestLeft p cap (n+2) state.1 state.2
      have hadvance := advanceBestLeft_spec p cap (n+2) state.1 state.2 hnext (by omega) hstate
      have hused : ∀ l < updated.1, fitsLeft p r l := by
        intro l hl
        apply (hcap l).mp
        change l < cap+1
        rw [← hadvance.1]
        exact hl
      have hu : updated.2 < updated.1 := by
        rcases hadvance.2.1 with h | h
        · exact h
        · have h' : updated.1 = cap+1 := hadvance.1
          omega
      let c : Cut := ⟨updated.2,r⟩
      have hb := hused _ hu
      have hc : feasible p c := ⟨hb.1,hr,hb.2.1,le_of_not_gt hfloor,hb.2.2⟩
      have hmajor (l : ℕ) (hl : fitsLeft p r l) : cutKey p ⟨l,r⟩ ≤ cutKey p c := by
        apply sameRight_key_le p r l updated.2 hl.1 hb.1
        apply hadvance.2.2
        rw [hadvance.1]
        exact (hcap l).mpr hl
      simp only [considerRight, ite_eq_right hfloor]
      change leftStateOK p updated.1 updated.2 ∧
        (∀ l < updated.1, fitsLeft p r l) ∧ feasible p (if outranks p c best then c else best) ∧
        cutKey p best ≤ cutKey p (if outranks p c best then c else best) ∧
        ∀ l, p.rightFloor.val ≤ r → fitsLeft p r l →
          cutKey p ⟨l,r⟩ ≤ cutKey p (if outranks p c best then c else best)
      by_cases ho : outranks p c best = true
      · simp only [ho, ite_true]
        exact ⟨hadvance.2,hused,hc,((outranks_iff p c best).mp ho).le,fun l _ => hmajor l⟩
      · have hn : cutKey p c ≤ cutKey p best := not_lt.mp (fun h => ho ((outranks_iff p c best).mpr h))
        simp only [ho]
        exact ⟨hadvance.2,hused,hbest,le_rfl,fun l _ hl => (hmajor l hl).trans hn⟩

private theorem scanRight_spec {n rows : ℕ} (p : Problem n rows)
    (limits : List (Option ℕ)) (r : ℕ) (state : ℕ × ℕ) (best : Cut)
    (hlen : r + limits.length ≤ n+1)
    (hlimits : ∀ q < limits.length, ∀ l, allows limits q l ↔ fitsLeft p (r+q) l)
    (hstate : leftStateOK p state.1 state.2) (hvisited : ∀ l < state.1, fitsLeft p r l)
    (hbest : feasible p best) :
    let result := scanRight p limits r state best
    feasible p result ∧ cutKey p best ≤ cutKey p result ∧
      ∀ c, feasible p c → r ≤ c.right → c.right < r+limits.length →
        cutKey p c ≤ cutKey p result := by
  induction limits generalizing r state best with
  | nil =>
    exact ⟨hbest, le_rfl, fun c _ h1 h2 => by simp at h2; omega⟩
  | cons limit rest ih =>
    have hr : r ≤ n := by simp at hlen; omega
    let step := considerRight p r limit state best
    have hcap (l : ℕ) : l < nextLeft limit ↔ fitsLeft p r l := by
      have h := hlimits 0 (by simp) l
      simpa only [allows, List.getElem?_cons_zero, Option.some.injEq, Nat.add_zero,
        ← nextLeft_spec] using h
    obtain ⟨hok,hused,hfit,hprev,hstep⟩ := considerRight_spec p r limit state best hr hcap hstate hvisited hbest
    have hrest (q : ℕ) (hq : q < rest.length) (l : ℕ) :
        allows rest q l ↔ fitsLeft p (r+1+q) l := by
      have h := hlimits (q+1) (by simp; omega) l
      simpa only [allows,List.getElem?_cons_succ,show r+(q+1) = r+1+q by omega] using h
    have hh := ih (r+1) step.1 step.2 (by simp at hlen; omega) hrest
      hok (fun l hl => fitsLeft_right (hused l hl) (Nat.le_succ r)) hfit
    change feasible p (scanRight p rest (r+1) step.1 step.2) ∧ _
    refine ⟨hh.1,hprev.trans hh.2.1,?_⟩
    intro c hc hcr hcn
    rcases eq_or_lt_of_le hcr with he | he
    · have h : fitsLeft p r c.left := ⟨he ▸ hc.1,hc.2.2.1,fun i => he ▸ hc.2.2.2.2 i⟩
      have hh' := hstep c.left (he ▸ hc.2.2.2.1) h
      cases c with
      | mk l right =>
        dsimp at he
        subst right
        exact hh'.trans hh.2.1
    · exact hh.2.2 c hc he (by simp at hcn; omega)

theorem cut_is_optimal {n rows : ℕ} (p : Problem n rows)
    (hMin : ∀ i, p.minimum i ≤ countPrefix p i n)
    (_hLeftCost : 0 ≤ p.leftCost) (_hRightCost : 0 ≤ p.rightCost) :
    feasible p (optimalCut p) ∧
      ∀ c, feasible p c → c = optimalCut p ∨ preferred p (optimalCut p) c := by
  have hf : feasible p ⟨0,n⟩ := by
    refine ⟨Nat.zero_le _,le_rfl,Nat.zero_le _,Nat.le_of_lt_succ p.rightFloor.isLt,?_⟩
    intro i
    simpa [countPrefix] using hMin i
  have hlen := combinedLimits_length p
  have hlim (q : ℕ) (hq : q < (combinedLimits p).length) (l : ℕ) :
      allows (combinedLimits p) q l ↔ fitsLeft p (0+q) l := by
    rw [hlen] at hq
    simpa only [Nat.zero_add] using combinedLimits_allows p ⟨q,hq⟩ l
  have h := scanRight_spec p (combinedLimits p) 0 (0,0) ⟨0,n⟩ (by simp [hlen])
    hlim (by simp [leftStateOK]) (by simp) hf
  refine ⟨h.1,?_⟩
  intro c hc
  have hle := h.2.2 c hc (Nat.zero_le _) (by rw [hlen, Nat.zero_add]; exact Nat.lt_succ_of_le hc.2.1)
  rcases lt_or_eq_of_le hle with ht | he
  · exact Or.inr ((preferred_iff p _ _).mpr ht)
  · exact Or.inl (cutKey_injective p hc.1 h.1.1 he)

theorem optimal_cut_earns_each_charge {n rows : ℕ} (p : Problem n rows)
    (hMin : ∀ i, p.minimum i ≤ countPrefix p i n)
    (hLeftCost : 0 ≤ p.leftCost) (hRightCost : 0 ≤ p.rightCost) :
    ((optimalCut p).left > 0 → 0 < leftGain p (optimalCut p).left) ∧
      ((optimalCut p).right < n → 0 < rightGain p (optimalCut p).right) := by
  let c := optimalCut p
  obtain ⟨hf,hopt⟩ := cut_is_optimal p hMin hLeftCost hRightCost
  change feasible p c at hf
  change ∀ d, feasible p d → d = c ∨ preferred p c d at hopt
  change (c.left > 0 → 0 < leftGain p c.left) ∧ (c.right < n → 0 < rightGain p c.right)
  have hzero : leftGain p 0 = 0 := by simp [leftGain, gainPrefix]
  have hn : rightGain p n = 0 := by simp [rightGain]
  constructor
  · intro hl
    by_contra! hg
    let extended : Cut := ⟨0,c.right⟩
    have he : feasible p extended := by
      refine ⟨Nat.zero_le _, hf.2.1, Nat.zero_le _, hf.2.2.2.1, fun i => ?_⟩
      exact (Nat.add_le_add_right (countPrefix_mono p i (Nat.zero_le c.left)) _).trans
        (hf.2.2.2.2 i)
    have hv : value p c ≤ value p extended := by
      simp only [value,extended,hzero,zero_add]
      linarith
    rcases hopt extended he with hx | hx
    · have hh := congrArg Cut.left hx
      change 0 = c.left at hh
      omega
    · rcases hx with h | h | h
      · exact h.not_ge hv
      · have hh := h.2
        change c.right - 0 < c.right - c.left at hh
        omega
      · have hh := h.2.2
        change c.left < 0 at hh
        omega
  · intro hr
    by_contra! hg
    let extended : Cut := ⟨c.left,n⟩
    have he : feasible p extended := by
      refine ⟨hf.1.trans hf.2.1, le_rfl, hf.2.2.1, hf.2.2.2.1.trans hf.2.1, fun i => ?_⟩
      exact (hf.2.2.2.2 i).trans (countPrefix_mono p i hf.2.1)
    have hv : value p c ≤ value p extended := by
      simp only [value,extended,hn,add_zero]
      linarith
    rcases hopt extended he with hx | hx
    · have hh := congrArg Cut.right hx
      change n = c.right at hh
      omega
    · rcases hx with h | h | h
      · exact h.not_ge hv
      · have hh := h.2
        change n - c.left < c.right - c.left at hh
        omega
      · have hh := h.2.2
        change c.left < c.left at hh
        omega

theorem upper_rank_count {k : ℕ} (scores : Fin k → ℚ) (h : ℕ) :
    ((Finset.univ : Finset (Fin k)).filter (fun i => upperRank scores i ≤ h)).card ≤ h := by
  let s := (Finset.univ : Finset (Fin k)).filter (fun i => upperRank scores i ≤ h)
  change s.card ≤ h
  by_cases hn : s.Nonempty
  · obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image s scores hn
    have hbound : s.card ≤ upperRank scores i := by
      unfold upperRank
      apply Finset.card_le_card
      intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, hmin j hj⟩
    exact hbound.trans (Finset.mem_filter.mp hi).2
  · simp [Finset.not_nonempty_iff_eq_empty.mp hn]

private theorem upperRank_perm {k : ℕ} (scores : Fin k → ℚ) (π : Equiv.Perm (Fin k))
    (i : Fin k) : upperRank (fun j => scores (π j)) i = upperRank scores (π i) := by
  unfold upperRank
  apply Finset.card_bij (fun j _ => π j)
  · simp
  · intro _ _ _ _ h
    exact π.injective h
  · intro j hj
    refine ⟨π.symm j, ?_, π.apply_symm_apply j⟩
    simpa using hj

open MeasureTheory in
theorem calibrated_global_null {k : ℕ} (μ : Measure (Fin k → ℚ))
    [IsProbabilityMeasure μ] (hExchangeable : Exchangeable μ) (target : Fin k)
    (h : ℕ) :
    μ {scores | upperRank scores target ≤ h} ≤ ENNReal.ofReal ((h : ℝ) / (k : ℝ)) := by
  classical
  let E (i : Fin k) := {scores : Fin k → ℚ | upperRank scores i ≤ h}
  have hE (i : Fin k) : MeasurableSet (E i) := (Set.to_countable _).measurableSet
  have hsym (i : Fin k) : μ (E i) = μ (E target) := by
    let π := Equiv.swap target i
    have he : (fun (scores : Fin k → ℚ) j => scores (π j)) ⁻¹' E target = E i := by
      ext scores
      change upperRank (fun j => scores (π j)) target ≤ h ↔ upperRank scores i ≤ h
      simp [upperRank_perm, π]
    simpa only [he] using hExchangeable π (E target)
  let f (i : Fin k) : (Fin k → ℚ) → ℝ≥0∞ := (E i).indicator fun _ => 1
  have hfi (i : Fin k) : Measurable (f i) := measurable_const.indicator (hE i)
  have hI : (∫⁻ scores, ∑ i, f i scores ∂μ) = (k : ℝ≥0∞) * μ (E target) := by
    rw [lintegral_finsetSum _ (fun i _ => hfi i)]
    simp only [f, lintegral_indicator_const (hE _), one_mul, hsym, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hpoint (scores : Fin k → ℚ) : (∑ i, f i scores) ≤ (h : ℝ≥0∞) := by
    simpa only [f, Set.indicator_apply, E, Set.mem_ofPred_eq, Finset.sum_boole, Nat.cast_le]
      using upper_rank_count scores h
  have hbound : (k : ℝ≥0∞) * μ (E target) ≤ (h : ℝ≥0∞) := by
    rw [← hI]
    exact (lintegral_mono hpoint).trans_eq (by simp)
  have hk : k ≠ 0 := by have := target.isLt; omega
  rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast Nat.pos_of_ne_zero hk),
    ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  apply (ENNReal.le_div_iff_mul_le (Or.inl (by simpa using hk)) (Or.inl (by simp))).2
  simpa [mul_comm] using hbound

end TerminalTrim
