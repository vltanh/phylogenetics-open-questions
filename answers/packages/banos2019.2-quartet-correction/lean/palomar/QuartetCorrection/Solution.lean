module

public import QuartetCorrection.Defs

public section

open QuartetCorrection
namespace QuartetCorrectionChallenge

private def relabelCall (σ : Equiv.Perm (Fin 5)) (c : Call (Fin 5)) : Call (Fin 5) :=
  ⟨c.cyclic, c.pairs.image (Finset.image σ)⟩
private theorem relabelSplit (σ : Equiv.Perm (Fin 5)) (support pair : Finset (Fin 5)) :
    relabelCall σ (splitCall support pair) = splitCall (support.image σ) (pair.image σ) := by
  simp [relabelCall, splitCall, Finset.image_sdiff _ _ σ.injective]
@[simp] private theorem imageQuartet (σ : Equiv.Perm (Fin 5)) (i : Fin 5) :
    (quartet i).image σ = quartet (σ i) := by
  rw [quartet, Finset.image_erase σ.injective]
  congr
  exact Finset.image_univ_of_surjective σ.surjective
private theorem relabelTree (σ : Equiv.Perm (Fin 5)) (i : Fin 5) :
    relabelCall σ (fiveCall (.tree (Equiv.refl _)) i) = fiveCall (.tree σ) (σ i) := by
  by_cases h : i = 0 ∨ i = 1 <;>
    simp [fiveCall, relabelSplit, h]
private theorem relabelSquare (σ : Equiv.Perm (Fin 5)) (i : Fin 5) :
    relabelCall σ (fiveCall (.square (Equiv.refl _)) i) = fiveCall (.square σ) (σ i) := by
  by_cases h : i = 0 ∨ i = 1
  · rcases h with rfl | rfl <;> simp [fiveCall, cyclicCall, relabelCall]
  · simp [fiveCall, relabelSplit, h]
private theorem relabelPentagon (σ : Equiv.Perm (Fin 5)) (i : Fin 5) :
    relabelCall σ (fiveCall (.pentagon (Equiv.refl _)) i) = fiveCall (.pentagon σ) (σ i) := by
  fin_cases i
  · simp [fiveCall, relabelSplit]
  all_goals simp [fiveCall, cyclicCall, relabelCall, List.ofFn_succ]
private def shapeByKind (k : Fin 3) (o : Equiv.Perm (Fin 5)) : ReducedFive :=
  if k = 0 then .tree o else if k = 1 then .square o else .pentagon o
private theorem normalForm (N : ReducedFive) : ∃ k o, N = shapeByKind k o := by
  cases N with
  | tree o => exact ⟨0, o, by simp [shapeByKind]⟩
  | square o => exact ⟨1, o, by simp [shapeByKind]⟩
  | pentagon o => exact ⟨2, o, by simp [shapeByKind]⟩
private theorem relabelCanonical (σ : Equiv.Perm (Fin 5)) (k : Fin 3) (i : Fin 5) :
    relabelCall σ (fiveCall (shapeByKind k (Equiv.refl _)) i) =
      fiveCall (shapeByKind k σ) (σ i) := by
  fin_cases k
  · simpa [shapeByKind] using relabelTree σ i
  · simpa [shapeByKind] using relabelSquare σ i
  · simpa [shapeByKind] using relabelPentagon σ i
private theorem relabelCompose (σ τ : Equiv.Perm (Fin 5)) (c : Call (Fin 5)) :
    relabelCall σ (relabelCall τ c) = relabelCall (τ.trans σ) c := by
  unfold relabelCall
  congr 1
  rw [Finset.image_image]
  apply Finset.image_congr
  intro pair hp
  exact Finset.image_image
private theorem relabelIdentity (c : Call (Fin 5)) : relabelCall (Equiv.refl _) c = c := by
  cases c
  simp only [relabelCall, show (⇑(Equiv.refl (Fin 5))) = id from rfl]
  rw [show (Finset.image (id : Fin 5 → Fin 5)) = id by funext p; exact Finset.image_id]
  simp
private theorem relabelAction (σ τ : Equiv.Perm (Fin 5)) (k : Fin 3) (a : Fin 5) :
    relabelCall σ (fiveCall (shapeByKind k τ) a) =
      fiveCall (shapeByKind k (τ.trans σ)) (σ a) := by
  let i := τ.symm a
  have hi : τ i = a := τ.apply_symm_apply a
  have left := relabelCanonical τ k i
  have right := relabelCanonical (τ.trans σ) k i
  rw [hi] at left
  rw [← left, relabelCompose, right]
  simp [hi]
private def sameCall (a b : Call (Fin 5)) : Bool := decide (a.cyclic = b.cyclic) && decide (a.pairs = b.pairs)
private theorem sameCall_iff (a b : Call (Fin 5)) : sameCall a b = true ↔ a = b := by
  cases a
  cases b
  simp [sameCall]
private def normalizedCheck (k m : Fin 3) (o : Equiv.Perm (Fin 5)) (a : Fin 5) : Bool :=
  !((List.finRange 5).all fun i =>
      decide (i = a) ||
        sameCall (fiveCall (shapeByKind k (Equiv.refl _)) i) (fiveCall (shapeByKind m o) i)) ||
    sameCall (fiveCall (shapeByKind k (Equiv.refl _)) a) (fiveCall (shapeByKind m o) a)

/-- The first profile has the identity order. The second spans all permutations,
and both profiles span the three shape constructors. -/
private def normalizedCensus : Bool :=
  (List.finRange 3).all fun k => (List.finRange 3).all fun m =>
    (permsOfList (List.finRange 5)).all fun o =>
      (List.finRange 5).all fun a => normalizedCheck k m o a

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem normalizedCensus_true : normalizedCensus = true := by
  decide +kernel

private theorem normalizedTables (k m : Fin 3) (o : Equiv.Perm (Fin 5)) (a : Fin 5)
    (agree : ∀ i : Fin 5, i ≠ a → fiveCall (shapeByKind k (Equiv.refl _)) i = fiveCall (shapeByKind m o) i) :
    fiveCall (shapeByKind k (Equiv.refl _)) a = fiveCall (shapeByKind m o) a := by
  have ho : o ∈ permsOfList (List.finRange 5) := by
    rw [mem_permsOfList_iff]
    intro i _
    exact List.mem_finRange i
  have hc := normalizedCensus_true
  simp only [normalizedCensus, List.all_eq_true] at hc
  have h := hc k (List.mem_finRange k) m (List.mem_finRange m) o ho a (List.mem_finRange a)
  have hAgree : (List.finRange 5).all (fun i => decide (i = a) ||
      sameCall (fiveCall (shapeByKind k (Equiv.refl _)) i) (fiveCall (shapeByKind m o) i)) = true := by
    apply List.all_eq_true.mpr
    intro i _
    by_cases hi : i = a
    · simp [hi]
    · simp [hi, sameCall_iff, agree i hi]
  exact (sameCall_iff _ _).mp (by simpa [normalizedCheck, hAgree] using h)
theorem five_completion (N M : ReducedFive) (anchor : Fin 5)
    (hagree : ∀ omitted, omitted ≠ anchor → fiveCall N omitted = fiveCall M omitted) :
    fiveCall N anchor = fiveCall M anchor := by
  obtain ⟨kindN, orderN, rfl⟩ := normalForm N
  obtain ⟨kindM, orderM, rfl⟩ := normalForm M
  let a := orderN.symm anchor
  have hAgree : ∀ i : Fin 5, i ≠ a →
      fiveCall (shapeByKind kindN (Equiv.refl _)) i =
        fiveCall (shapeByKind kindM (orderM.trans orderN.symm)) i := by
    intro i hi
    have hidx : orderN i ≠ anchor := by
      intro hh
      apply hi
      simp [a, ← hh]
    have hMapped := congrArg (relabelCall orderN.symm) (hagree (orderN i) hidx)
    simpa only [relabelAction, Equiv.self_trans_symm, Equiv.symm_apply_apply] using hMapped
  have hNormalized := normalizedTables kindN kindM (orderM.trans orderN.symm) a hAgree
  have hBack := congrArg (relabelCall orderN) hNormalized
  simpa only [relabelAction, Equiv.refl_trans, Equiv.trans_assoc, Equiv.symm_trans_self,
    Equiv.trans_refl, Equiv.apply_symm_apply, a] using hBack

theorem pentagon_cyclic (order : Fin 5 ≃ Fin 5) (omitted : Fin 5) :
    (fiveCall (.pentagon order) omitted).cyclic = decide (omitted ≠ order 0) := by
  by_cases h : omitted = order 0
  · simp [fiveCall, h, splitCall]
  · simp [fiveCall, h, cyclicCall]

theorem good_vote_lower {Q V L : Type*} [DecidableEq Q] [Fintype V] [DecidableEq L]
    (inputs : V → Finset Q) (vote : V → Option L) (truth : L) (bad erased : Finset Q)
    (hdisjoint : ∀ i j, i ≠ j → Disjoint (inputs i) (inputs j))
    (hclean : ∀ i, Disjoint (inputs i) (bad ∪ erased) → vote i = some truth) :
    Fintype.card V ≤ (votesFor vote truth).card + bad.card + erased.card := by
  classical
  let good := votesFor vote truth
  let affected := Finset.univ \ good
  have pick (i : affected) : ∃ q, q ∈ inputs i ∧ q ∈ bad ∪ erased := by
    have hi : (i : V) ∉ good := (Finset.mem_sdiff.mp i.2).2
    by_contra hn
    apply hi
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, hclean i ?_⟩
    exact Finset.disjoint_left.mpr fun q h₁ h₂ => hn ⟨q, h₁, h₂⟩
  let f (i : affected) : (bad ∪ erased : Finset Q) :=
    ⟨(pick i).choose, (pick i).choose_spec.2⟩
  have hinj : Function.Injective f := by
    intro i j hij
    apply Subtype.ext
    by_contra hne
    have h := Finset.disjoint_left.mp (hdisjoint i j hne) ((pick i).choose_spec.1)
    apply h
    have heq : (pick i).choose = (pick j).choose := congrArg Subtype.val hij
    rw [heq]
    exact (pick j).choose_spec.1
  have ha := Finset.card_le_card_of_injective hinj
  have hu := Finset.card_union_le bad erased
  have he := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ good)
  change affected.card ≤ (bad ∪ erased).card at ha
  change affected.card + good.card = Finset.univ.card at he
  change Finset.univ.card ≤ good.card + bad.card + erased.card
  omega

theorem false_vote_upper {Q V L : Type*} [DecidableEq Q] [Fintype V] [DecidableEq L]
    (inputs : V → Finset Q) (vote : V → Option L) (truth : L) (bad : Finset Q)
    (hdisjoint : ∀ i j, i ≠ j → Disjoint (inputs i) (inputs j))
    (hwrong : ∀ i l, vote i = some l → l ≠ truth → ∃ q, q ∈ inputs i ∧ q ∈ bad) :
    (wrongFor vote truth).card ≤ bad.card := by
  classical
  let wrong := wrongFor vote truth
  have pick (i : wrong) : ∃ q, q ∈ inputs i ∧ q ∈ bad := by
    obtain ⟨l, hl, hne⟩ := (Finset.mem_filter.mp i.2).2
    exact hwrong i l hl hne
  let f (i : wrong) : bad := ⟨(pick i).choose, (pick i).choose_spec.2⟩
  apply Finset.card_le_card_of_injective (f := f)
  intro i j hij
  apply Subtype.ext
  by_contra hne
  have h := Finset.disjoint_left.mp (hdisjoint i j hne) ((pick i).choose_spec.1)
  apply h
  have heq : (pick i).choose = (pick j).choose := congrArg Subtype.val hij
  rw [heq]
  exact (pick j).choose_spec.1

theorem panel_plurality {Q V L : Type*} [DecidableEq Q] [Fintype V] [DecidableEq L]
    (inputs : V → Finset Q) (vote : V → Option L) (truth : L) (bad erased : Finset Q)
    (t e : ℕ) (hsize : 2 * t + e + 1 ≤ Fintype.card V)
    (ht : bad.card ≤ t) (he : erased.card ≤ e)
    (hdisjoint : ∀ i j, i ≠ j → Disjoint (inputs i) (inputs j))
    (hclean : ∀ i, Disjoint (inputs i) (bad ∪ erased) → vote i = some truth)
    (hwrong : ∀ i l, vote i = some l → l ≠ truth → ∃ q, q ∈ inputs i ∧ q ∈ bad) :
    ∀ l, l ≠ truth → (votesFor vote l).card < (votesFor vote truth).card := by
  intro l hl
  have hGood := good_vote_lower inputs vote truth bad erased hdisjoint hclean
  have hBad := false_vote_upper inputs vote truth bad hdisjoint hwrong
  have hSub : votesFor vote l ⊆ wrongFor vote truth := by
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, (Finset.mem_filter.mp hi).2, hl⟩
  have hCount := Finset.card_le_card hSub
  omega

theorem witness_distance {Q V L : Type*} [DecidableEq Q] [Fintype Q] [Fintype V] [DecidableEq L]
    (a b : Q → L) (q : Q) (witness : V → Q) (hdiff : a q ≠ b q)
    (haway : ∀ v, witness v ≠ q) (hinj : Function.Injective witness)
    (hdiff_witness : ∀ v, a (witness v) ≠ b (witness v)) :
    Fintype.card V + 1 ≤ hamming a b := by
  classical
  let ws := Finset.univ.image witness
  have hws : ws.card = Fintype.card V :=
    Finset.card_image_of_injective _ hinj
  have hnot : q ∉ ws := by
    intro hq
    obtain ⟨v, _, hv⟩ := Finset.mem_image.mp hq
    exact haway v hv
  have hsub : insert q ws ⊆ Finset.univ.filter (fun x => a x ≠ b x) := by
    intro x hx
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hdiff
    · obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hx
      exact hdiff_witness v
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hnot, hws] at hcard
  exact hcard

theorem midpoint_observation {Q L : Type*} [DecidableEq Q] [Fintype Q] [DecidableEq L]
    (a b : Q → L) (t e : ℕ) (h : hamming a b ≤ 2 * t + e) :
    ∃ observed, matchesBudget a observed t e ∧ matchesBudget b observed t e := by
  classical
  let diff : Finset Q := Finset.univ.filter (fun q => a q ≠ b q)
  change diff.card ≤ 2 * t + e at h
  obtain ⟨erased, herased, herasedCard⟩ :=
    Finset.exists_subset_card_eq (s := diff) (min_le_right e diff.card)
  let remaining := diff \ erased
  have hRemaining := Finset.card_sdiff_of_subset herased
  change remaining.card = diff.card - erased.card at hRemaining
  obtain ⟨flip, hflip, hflipCard⟩ :=
    Finset.exists_subset_card_eq (s := remaining) (min_le_right t remaining.card)
  let observed (q : Q) : Option L :=
    if q ∈ erased then none else if q ∈ flip then some (b q) else some (a q)
  have hErase : eraseCount observed ≤ e := by
    have hSub : Finset.univ.filter (fun q => observed q = none) ⊆ erased := by
      intro q hq
      have hNone := (Finset.mem_filter.mp hq).2
      by_contra hn
      by_cases hf : q ∈ flip <;> simp [observed, hn, hf] at hNone
    have hc := Finset.card_le_card hSub
    change eraseCount observed ≤ erased.card at hc
    omega
  have hA : wrongCount a observed ≤ t := by
    have hSub : Finset.univ.filter
        (fun q => observed q ≠ none ∧ observed q ≠ some (a q)) ⊆ flip := by
      intro q hq
      have hw := (Finset.mem_filter.mp hq).2
      by_contra hn
      by_cases he : q ∈ erased <;> simp [observed, he, hn] at hw
    have hc := Finset.card_le_card hSub
    change wrongCount a observed ≤ flip.card at hc
    omega
  have hB : wrongCount b observed ≤ t := by
    have hSub : Finset.univ.filter
        (fun q => observed q ≠ none ∧ observed q ≠ some (b q)) ⊆ remaining \ flip := by
      intro q hq
      have ⟨he, hb⟩ := (Finset.mem_filter.mp hq).2
      have hn : q ∉ erased := fun he' => he (by simp [observed, he'])
      have hf : q ∉ flip := fun hf' => hb (by simp [observed, hn, hf'])
      have hd : a q ≠ b q := by
        intro heq
        apply hb
        simp [observed, hn, hf, heq]
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩, hn⟩, hf⟩
    have hc := Finset.card_le_card hSub
    change wrongCount b observed ≤ (remaining \ flip).card at hc
    rw [Finset.card_sdiff_of_subset hflip] at hc
    omega
  exact ⟨observed, ⟨hA, hErase⟩, ⟨hB, hErase⟩⟩

theorem fifth_port_witness {A P : Type*} [DecidableEq A] [DecidableEq P]
    (port : A → P) (hybrid : P) (q : Finset A) (hsize : q.card = 4)
    (hdistinct : (q.image port).card = 4) (habsent : hybrid ∉ q.image port)
    (leaf : A) (hleaf : port leaf = hybrid) :
    (insert leaf q).card = 5 ∧ ((insert leaf q).image port).card = 5 ∧
      hybrid ∈ (insert leaf q).image port := by
  have hl : leaf ∉ q := fun hh => habsent (hleaf ▸ Finset.mem_image_of_mem port hh)
  rw [Finset.image_insert, hleaf, Finset.card_insert_of_notMem hl,
    Finset.card_insert_of_notMem habsent, hsize, hdistinct]
  exact ⟨rfl, rfl, Finset.mem_insert_self _ _⟩

theorem hybrid_intersection {P : Type*} [DecidableEq P]
    (ports : Finset P) (hybrid : P) (hhybrid : hybrid ∈ ports) (hsize : 5 ≤ ports.card) :
    ∀ x : P, (∀ q : Finset P, q ⊆ ports → q.card = 4 → hybrid ∈ q → x ∈ q) ↔
      x = hybrid := by
  intro x
  constructor
  · intro hx
    by_contra hne
    let other := (ports.erase x).erase hybrid
    have hh : hybrid ∈ ports.erase x := Finset.mem_erase.mpr ⟨Ne.symm hne, hhybrid⟩
    have hc₁ := Finset.card_erase_add_one hh
    have hc₃ : 5 ≤ (ports.erase x).card + 1 := by
      by_cases hm : x ∈ ports
      · have hc := Finset.card_erase_add_one hm
        omega
      · rw [Finset.erase_eq_of_notMem hm]
        omega
    have hc : 3 ≤ other.card := by
      change 3 ≤ ((ports.erase x).erase hybrid).card
      omega
    obtain ⟨three, hthree, hthreeCard⟩ := Finset.exists_subset_card_eq hc
    have hOutside : hybrid ∉ three := fun h => Finset.notMem_erase _ _ (hthree h)
    have hq : insert hybrid three ⊆ ports := by
      intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hp
      · exact hhybrid
      · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hthree hp))
    have hqCard : (insert hybrid three).card = 4 := by
      rw [Finset.card_insert_of_notMem hOutside, hthreeCard]
    have hIn := hx _ hq hqCard (Finset.mem_insert_self _ _)
    rcases Finset.mem_insert.mp hIn with hEq | hMem
    · exact hne hEq
    · exact Finset.notMem_erase _ _ (Finset.mem_of_mem_erase (hthree hMem))
  · rintro rfl q _ _ h
    exact h

end QuartetCorrectionChallenge
