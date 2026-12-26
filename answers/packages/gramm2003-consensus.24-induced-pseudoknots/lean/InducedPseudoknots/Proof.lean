module

public import InducedPseudoknots.Core

@[expose] public section

namespace InducedPseudoknots

private theorem mem_positions {F : Fragment} {i : ℕ} :
    i ∈ positions F ↔ ∃ r ∈ F, r.1 ≤ i ∧ i < r.2 := by
  simp [positions, and_comm]

private theorem mem_cut {s : Input} {F : Fragment} {e : Arc} :
    e ∈ cut s F ↔ e ∈ s.arcs ∧
      ((e.1 ∈ positions F ∧ e.2 ∉ positions F) ∨
       (e.2 ∈ positions F ∧ e.1 ∉ positions F)) := by
  simp [cut]

theorem cut_partition (t : Input) (parent childA childB : Fragment)
    (disjoint : Disjoint (positions childA) (positions childB))
    (covers : positions parent = positions childA ∪ positions childB) :
    cut t parent = (cut t childA \ cut t childB) ∪ (cut t childB \ cut t childA) := by
  ext e
  have h₁ : e.1 ∈ positions childA → e.1 ∈ positions childB → False :=
    fun ha hb => Finset.disjoint_left.mp disjoint ha hb
  have h₂ : e.2 ∈ positions childA → e.2 ∈ positions childB → False :=
    fun ha hb => Finset.disjoint_left.mp disjoint ha hb
  simp only [Finset.mem_union, Finset.mem_sdiff, mem_cut, covers]
  by_cases hA : e.1 ∈ positions childA <;> by_cases hA' : e.2 ∈ positions childA <;>
    by_cases hB : e.1 ∈ positions childB <;> by_cases hB' : e.2 ∈ positions childB <;>
    simp_all only [or_true, or_false, false_or, and_true,
      and_false, false_and, not_true_eq_false, not_false_eq_true, iff_self,
      imp_self, implies_true, imp_false] <;> tauto

theorem mask_combinations (a b k : Nat) (cap : a + b ≤ k) :
    2 ^ a * 3 ^ b ≤ 3 ^ k := by
  calc
    _ ≤ 3 ^ a * 3 ^ b := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)
    _ = 3 ^ (a+b) := (pow_add _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) cap

private theorem placed_inputs {F J : Fragment} {w : Finset Match}
    (placement : extendsPlacement F J w) {p : Match} (hp : p ∈ w) :
    p.1 ∈ positions F ∧ p.2 ∈ positions J := by
  obtain ⟨⟨r,s⟩, hz, h1, h2, h3, h4⟩ := placement p hp
  exact ⟨mem_positions.mpr ⟨r, (List.of_mem_zip hz).1, h1,h2⟩,
    mem_positions.mpr ⟨s, (List.of_mem_zip hz).2, h3,h4⟩⟩

private theorem completeArc {s : Input} {F : Fragment} (hc : complete s F) {e : Arc}
    (he : e ∈ s.arcs) (hleft : e.1 ∈ positions F) : e.2 ∈ positions F := by
  by_contra hright
  have this : e ∈ cut s F := mem_cut.mpr ⟨he,Or.inl ⟨hleft,hright⟩⟩
  change cut s F = ∅ at hc
  rw [hc] at this
  exact Finset.notMem_empty _ this

private theorem completeArc' {s : Input} {F : Fragment} (hc : complete s F) {e : Arc}
    (he : e ∈ s.arcs) (hright : e.2 ∈ positions F) : e.1 ∈ positions F := by
  by_contra hleft
  have this : e ∈ cut s F := mem_cut.mpr ⟨he,Or.inr ⟨hright,hleft⟩⟩
  change cut s F = ∅ at hc
  rw [hc] at this
  exact Finset.notMem_empty _ this

private theorem cutMapPlacement {F : Fragment} {f : ℕ → ℕ} {w : Finset Match}
    (placement : extendsPlacement F (F.map fun r => (f r.1,f r.2)) w)
    {p : Match} (hp : p ∈ w) :
    ∃ r ∈ F, r.1 ≤ p.1 ∧ p.1 < r.2 ∧ (f r.1) ≤ p.2 ∧ p.2 < f r.2 := by
  have mapped : F.zip (F.map (fun r => (f r.1,f r.2))) =
      F.map (fun r => (r,(f r.1,f r.2))) := by
    clear placement hp
    induction F with
    | nil => rfl
    | cons r F ih => simp [ih]
  obtain ⟨⟨r,s⟩, hz, h1,h2,h3,h4⟩ := placement p hp
  rw [mapped] at hz
  obtain ⟨a,ha,eq⟩ := List.mem_map.mp hz
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  exact ⟨a,ha,h1,h2,h3,h4⟩

private theorem acrossFragments_order {A B : Fragment} {f : ℕ → ℕ}
    (disjoint : Disjoint (positions A) (positions B)) (mf : Monotone f)
    {p q : Match} {l r : Interval}
    (hl : l ∈ A) (hr : r ∈ B)
    (pLeft : l.1 ≤ p.1) (pRight : p.1 < l.2)
    (qLeft : r.1 ≤ q.1) (qRight : q.1 < r.2)
    (pImage : p.2 < f l.2) (qImage : f r.1 ≤ q.2)
    (before : p.1 < q.1) : p.2 < q.2 := by
  have apart : l.2 ≤ r.1 := by
    by_contra! h
    have inside : r.1 ∈ positions A ∧ r.1 ∈ positions B := by
      by_cases order : l.1 ≤ r.1
      · exact ⟨mem_positions.mpr ⟨l,hl,order,h⟩, mem_positions.mpr ⟨r,hr,le_rfl,by omega⟩⟩
      · have leftInside : l.1 ∈ positions A := mem_positions.mpr ⟨l,hl,le_rfl,by omega⟩
        have rightInside : l.1 ∈ positions B := mem_positions.mpr ⟨r,hr,by omega,by omega⟩
        exact (Finset.disjoint_left.mp disjoint leftInside rightInside).elim
    exact Finset.disjoint_left.mp disjoint inside.1 inside.2
  exact pImage.trans_le ((mf apart).trans qImage)

private theorem acrossFragments_noArc (s t : Input) (A B JA JB : Fragment)
    (w z : Finset Match) {p q : Match}
    (hp : p ∈ w) (hq : q ∈ z)
    (placedW : extendsPlacement A JA w) (placedZ : extendsPlacement B JB z)
    (disjoint : Disjoint (positions A) (positions B))
    (imageDisjoint : Disjoint (positions JA) (positions JB))
    (comp : complete s A) (maskA maskB : Finset Arc)
    (bitsW : correctMask t JA maskA w) (bitsZ : correctMask t JB maskB z)
    (compatible : Disjoint maskA maskB) :
    (p.1,q.1) ∉ s.arcs ∧ (p.2,q.2) ∉ t.arcs := by
  have atP := placed_inputs placedW hp
  have atQ := placed_inputs placedZ hq
  constructor
  · intro he
    exact Finset.disjoint_left.mp disjoint (completeArc comp he atP.1) atQ.1
  · intro e
    have pOutside : p.2 ∉ positions JB := Finset.disjoint_left.mp imageDisjoint atP.2
    have qOutside : q.2 ∉ positions JA := Finset.disjoint_right.mp imageDisjoint atQ.2
    have pCut : (p.2,q.2) ∈ cut t JA := mem_cut.mpr ⟨e,Or.inl ⟨atP.2,qOutside⟩⟩
    have qCut : (p.2,q.2) ∈ cut t JB := mem_cut.mpr ⟨e,Or.inr ⟨atQ.2,pOutside⟩⟩
    have pBit := (bitsW.2 _ pCut).mpr (by exact ⟨p,hp,by simp [insideEnd,atP.2]⟩)
    have qBit := (bitsZ.2 _ qCut).mpr (by exact ⟨q,hq,by simp [insideEnd,pOutside]⟩)
    exact Finset.disjoint_left.mp compatible pBit qBit

private theorem separatedRuns {F : Fragment} (pairs : F.Pairwise (fun a b => a.2 < b.1))
    {r s : Interval} (hr : r ∈ F) (hs : s ∈ F) (distinct : r ≠ s) :
    r.2 < s.1 ∨ s.2 < r.1 := by
  induction F with
  | nil => simp at hr
  | cons a F ih =>
    obtain ⟨first,later⟩ := List.pairwise_cons.mp pairs
    rcases List.mem_cons.mp hr with h|h <;> rcases List.mem_cons.mp hs with k|k
    · exact (distinct (h.trans k.symm)).elim
    · exact Or.inl (h ▸ first _ k)
    · exact Or.inr (k ▸ first _ h)
    · exact ih later h k

private theorem larger_run {F : Fragment} {limit : ℕ} (canon : canonical limit F)
    {r : Interval} (positive : r.1 < r.2)
    (covers : ∀ j, r.1 ≤ j → j < r.2 → j ∈ positions F) :
    ∃ s ∈ F, s.1 ≤ r.1 ∧ r.2 ≤ s.2 := by
  obtain ⟨s,hs,hl,hr⟩ := mem_positions.mp (covers r.1 le_rfl positive)
  refine ⟨s,hs,hl,?_⟩
  by_contra! bad
  obtain ⟨u,hu,ul,ur⟩ := mem_positions.mp (covers s.2 (by omega) bad)
  have distinct : s ≠ u := by
    intro e
    subst u
    omega
  have su := separatedRuns canon.2 hs hu distinct
  omega

private theorem mapped_zip_member {F : Fragment} {f : ℕ → ℕ}
    {r : Interval} (hr : r ∈ F) :
    (r,(f r.1,f r.2)) ∈ F.zip (F.map (fun u => (f u.1,f u.2))) := by
  induction F with
  | nil => simp at hr
  | cons u F ih =>
    rcases List.mem_cons.mp hr with rfl|hr
    · simp
    · exact List.mem_cons_of_mem _ (ih hr)

private theorem lift_placement {A F : Fragment} {f : ℕ → ℕ} {m : ℕ} {w : Finset Match}
    (mf : Monotone f) (canon : canonical m F) (sub : positions A ⊆ positions F)
    (source : extendsPlacement A (A.map fun r => (f r.1,f r.2)) w) :
    extendsPlacement F (F.map fun r => (f r.1,f r.2)) w := by
  intro p hp
  obtain ⟨r,hr,l,r',jl,jr⟩ := cutMapPlacement source hp
  obtain ⟨s,hs,sl,sr⟩ := larger_run canon (show r.1 < r.2 by omega)
    (fun j lower upper => sub (mem_positions.mpr ⟨r,hr,lower,upper⟩))
  exact ⟨(s,(f s.1,f s.2)), mapped_zip_member hs,
    sl.trans l, r'.trans_le sr, (mf sl).trans jl, jr.trans_le (mf sr)⟩

private theorem merge_induced (s t : Input) (A B JA JB : Fragment) (w z : Finset Match)
    (leftInduced : induced s t w) (rightInduced : induced s t z)
    (placedW : extendsPlacement A JA w) (placedZ : extendsPlacement B JB z)
    (disjoint : Disjoint (positions A) (positions B))
    (imageDisjoint : Disjoint (positions JA) (positions JB))
    (compA : complete s A) (compB : complete s B)
    (maskA maskB : Finset Arc)
    (bitsW : correctMask t JA maskA w) (bitsZ : correctMask t JB maskB z)
    (compatible : Disjoint maskA maskB) (f : ℕ → ℕ) (mf : Monotone f)
    (mapsA : respectsCuts A JA f) (mapsB : respectsCuts B JB f) :
    induced s t (w ∪ z) := by
  have distinctSteps {p q : Match} (hp : p ∈ w) (hq : q ∈ z) :
      (p.1 < q.1 ∧ p.2 < q.2) ∨ (q.1 < p.1 ∧ q.2 < p.2) := by
    have sourceNe : p.1 ≠ q.1 := by
      intro e
      exact Finset.disjoint_left.mp disjoint ((placed_inputs placedW hp).1) (e ▸ (placed_inputs placedZ hq).1)
    have placedW' := placedW
    have placedZ' := placedZ
    change JA = A.map _ at mapsA
    change JB = B.map _ at mapsB
    rw [mapsA] at placedW'
    rw [mapsB] at placedZ'
    obtain ⟨l,hl,pl,pr,pi,pj⟩ := cutMapPlacement placedW' hp
    obtain ⟨r,hr,ql,qr,qi,qj⟩ := cutMapPlacement placedZ' hq
    rcases Nat.lt_or_gt_of_ne sourceNe with pq|qp
    · exact Or.inl ⟨pq,acrossFragments_order disjoint mf hl hr pl pr ql qr pj qi pq⟩
    · exact Or.inr ⟨qp,acrossFragments_order disjoint.symm mf hr hl ql qr pl pr qj pi qp⟩
  have noArcLeft {p q : Match} (hp : p ∈ w) (hq : q ∈ z) :
      (p.1,q.1) ∈ s.arcs ↔ (p.2,q.2) ∈ t.arcs := by
    obtain ⟨a,b⟩ := acrossFragments_noArc s t A B JA JB w z hp hq placedW placedZ
      disjoint imageDisjoint compA maskA maskB bitsW bitsZ compatible
    exact iff_of_false a b
  have noArcRight {p q : Match} (hp : p ∈ z) (hq : q ∈ w) :
      (p.1,q.1) ∈ s.arcs ↔ (p.2,q.2) ∈ t.arcs := by
    obtain ⟨a,b⟩ := acrossFragments_noArc s t B A JB JA z w hp hq placedZ placedW
      disjoint.symm imageDisjoint.symm compB maskB maskA bitsZ bitsW compatible.symm
    exact iff_of_false a b
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    rcases Finset.mem_union.mp hp with h|h
    · exact leftInduced.1 p h
    · exact rightInduced.1 p h
  · intro p hp q hq neq
    rcases Finset.mem_union.mp hp with h|h <;> rcases Finset.mem_union.mp hq with k|k
    · exact leftInduced.2.1 p h q k neq
    · exact distinctSteps h k
    · exact (distinctSteps k h).symm
    · exact rightInduced.2.1 p h q k neq
  · intro p hp q hq before
    rcases Finset.mem_union.mp hp with h|h <;> rcases Finset.mem_union.mp hq with k|k
    · exact leftInduced.2.2 p h q k before
    · exact noArcLeft h k
    · exact noArcRight h k
    · exact rightInduced.2.2 p h q k before

private theorem parentEndpoint (t : Input) (J A B : Fragment) (e : Arc)
    (covers : positions J = positions A ∪ positions B)
    (disjoint : Disjoint (positions A) (positions B))
    (cutHere : e ∈ cut t J) (keptIn : insideEnd J e ∈ positions A) :
    e ∈ cut t A ∧ e ∉ cut t B ∧ insideEnd A e = insideEnd J e := by
  have subA : positions A ⊆ positions J := by rw [covers]; exact Finset.subset_union_left
  have subB : positions B ⊆ positions J := by rw [covers]; exact Finset.subset_union_right
  obtain ⟨arc, split⟩ := mem_cut.mp cutHere
  rcases split with ⟨first,second⟩|⟨second,first⟩
  · have fa : e.1 ∈ positions A := by simpa [insideEnd,first] using keptIn
    have sa : e.2 ∉ positions A := fun h => second (subA h)
    have fb : e.1 ∉ positions B := Finset.disjoint_left.mp disjoint fa
    have sb : e.2 ∉ positions B := fun h => second (subB h)
    exact ⟨mem_cut.mpr ⟨arc,Or.inl ⟨fa,sa⟩⟩,
      by simp [mem_cut,fb,sb], by simp [insideEnd,fa,first]⟩
  · have sa : e.2 ∈ positions A := by simpa [insideEnd,first] using keptIn
    have fa : e.1 ∉ positions A := fun h => first (subA h)
    have sb : e.2 ∉ positions B := Finset.disjoint_left.mp disjoint sa
    have fb : e.1 ∉ positions B := fun h => first (subB h)
    exact ⟨mem_cut.mpr ⟨arc,Or.inr ⟨sa,fa⟩⟩,
      by simp [mem_cut,fb,sb], by simp [insideEnd,fa,first]⟩

private theorem parent_belongs {t : Input} {J : Fragment} {e : Arc}
    (he : e ∈ cut t J) : insideEnd J e ∈ positions J := by
  rcases (mem_cut.mp he).2 with ⟨first,_⟩|⟨second,first⟩
  · simp [insideEnd,first]
  · simpa [insideEnd,first] using second

private theorem keeps_union {w z : Finset Match} {j : ℕ} :
    keeps (w ∪ z) j ↔ keeps w j ∨ keeps z j := by
  simp only [keeps, Finset.mem_union]
  aesop

private theorem keeps_of_placed {w : Finset Match} {A J : Fragment} {j : ℕ}
    (placed : extendsPlacement A J w) (kept : keeps w j) : j ∈ positions J := by
  obtain ⟨p,hp,rfl⟩ := kept
  exact (placed_inputs placed hp).2

private theorem combine_masks (t : Input) (J A B F₁ F₂ : Fragment) (w z : Finset Match)
    (placedW : extendsPlacement F₁ A w) (placedZ : extendsPlacement F₂ B z)
    (covers : positions J = positions A ∪ positions B)
    (disjoint : Disjoint (positions A) (positions B))
    (M MA MB : Finset Arc) (inside : M ⊆ cut t J)
    (passed : inherited (cut t J) M MA MB)
    (wMask : correctMask t A MA w) (zMask : correctMask t B MB z) :
    correctMask t J M (w ∪ z) := by
  refine ⟨inside,?_⟩
  intro e he
  have endIn := parent_belongs he
  rw [covers] at endIn
  rw [passed _ he, keeps_union]
  rcases Finset.mem_union.mp endIn with a|b
  · obtain ⟨ca,cb,eq⟩ := parentEndpoint t J A B e covers disjoint he a
    have offBits : e ∉ MB := fun hb => cb (zMask.1 hb)
    have offKeeps : ¬ keeps z (insideEnd J e) := fun h =>
      Finset.disjoint_left.mp disjoint a (keeps_of_placed placedZ h)
    simpa [offBits, offKeeps, eq] using wMask.2 e ca
  · have swap : positions J = positions B ∪ positions A := by simpa [Finset.union_comm] using covers
    obtain ⟨cb,ca,eq⟩ := parentEndpoint t J B A e swap disjoint.symm he b
    have offBits : e ∉ MA := fun ha => ca (wMask.1 ha)
    have offKeeps : ¬ keeps w (insideEnd J e) := fun h =>
      Finset.disjoint_left.mp disjoint (keeps_of_placed placedW h) b
    simpa [offBits, offKeeps, eq] using zMask.2 e cb

private theorem validBound {s : Input} {tree : Parse} (h : valid s tree) :
    boundedFragment s (fragmentOf tree) := by
  cases tree <;> exact h.1

theorem derivation_sound (s t : Input) (k₁ k₂ : Nat) (band : Bool) (tree : Parse)
    (_sourceValid : isMatching s) (_targetValid : isMatching t) (parseValid : valid s tree)
    (image : Fragment) (mask : Finset Arc) (witness : Finset Match)
    (derivation : Derivation s t k₁ k₂ band tree image mask witness) :
    induced s t witness ∧ extendsPlacement (fragmentOf tree) image witness ∧
      correctMask t image mask witness := by
  induction derivation with
  | atom _ _ _ _ _ _ aligned placed bits => exact ⟨aligned, placed, bits⟩
  | split F J left right A B M MA MB w z placement division _ inside passed compatible _ _ leftIH rightIH =>
    obtain ⟨validF, validA, validB, disjoint, covers⟩ := parseValid
    obtain ⟨lw, wPlaced, wMask⟩ := leftIH validA
    obtain ⟨rz, zPlaced, zMask⟩ := rightIH validB
    obtain ⟨⟨f,mf,mapsF,mapsA,mapsB⟩, imageDisjoint,imageCover⟩ := division
    have arcA := (validBound validA).2.2.2
    have arcB := (validBound validB).2.2.2
    refine ⟨merge_induced s t (fragmentOf left) (fragmentOf right) A B w z lw rz wPlaced zPlaced
      disjoint imageDisjoint arcA arcB MA MB wMask zMask compatible f mf mapsA mapsB, ?_,
      combine_masks t J A B (fragmentOf left) (fragmentOf right) w z wPlaced zPlaced imageCover
        imageDisjoint M MA MB inside passed wMask zMask⟩
    change extendsPlacement F J (w ∪ z)
    intro p hp
    change J = F.map _ at mapsF
    change A = (fragmentOf left).map _ at mapsA
    change B = (fragmentOf right).map _ at mapsB
    rw [mapsF]
    have subL : positions (fragmentOf left) ⊆ positions F := by
      rw [covers]; exact Finset.subset_union_left
    have subR : positions (fragmentOf right) ⊆ positions F := by
      rw [covers]; exact Finset.subset_union_right
    rw [mapsA] at wPlaced
    rw [mapsB] at zPlaced
    rcases Finset.mem_union.mp hp with h|h
    · exact lift_placement mf validF.1 subL wPlaced p h
    · exact lift_placement mf validF.1 subR zPlaced p h

private theorem induced_injective {s t : Input} {w : Finset Match} (aligns : induced s t w) :
    (w : Set Match).InjOn Prod.fst ∧ (w : Set Match).InjOn Prod.snd := by
  constructor <;> intro p hp q hq same <;> by_contra ne
  all_goals
    have order := aligns.2.1 p hp q hq ne
    rcases order with h|h <;> omega

private theorem cardinal_cut_bounds {w : Finset Match} {pred : Match → Prop} [DecidablePred pred]
    {map : Match → ℕ} (injective : (w : Set Match).InjOn map)
    {endAt cutAt : ℕ} (inRange : ∀ p ∈ w, map p < endAt)
    (onSide : ∀ p ∈ w, pred p ↔ map p < cutAt) :
    (w.filter pred).card ≤ cutAt ∧ (w.filter (fun p => ¬pred p)).card ≤ endAt - cutAt := by
  have setInj : ∀ p ∈ w, ∀ q ∈ w, map p = map q → p = q :=
    fun p hp q hq => injective hp hq
  constructor
  · rw [← Finset.card_range cutAt]
    apply Finset.card_le_card_of_injOn map
    · intro p hp
      obtain ⟨hp,less⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_range.mpr ((onSide p hp).mp less)
    · intro p hp q hq eq
      exact setInj p (Finset.mem_filter.mp hp).1 q (Finset.mem_filter.mp hq).1 eq
  · rw [← Finset.card_range (endAt-cutAt)]
    apply Finset.card_le_card_of_injOn (fun p => map p - cutAt)
    · intro p hp
      obtain ⟨hp,other⟩ := Finset.mem_filter.mp hp
      have hp' := inRange p hp
      have hp'' : cutAt ≤ map p := Nat.le_of_not_gt fun h => other ((onSide p hp).mpr h)
      apply Finset.mem_range.mpr
      change map p - cutAt < endAt - cutAt
      omega
    · intro p hp q hq eq
      obtain ⟨hp,np⟩ := Finset.mem_filter.mp hp
      obtain ⟨hq,nq⟩ := Finset.mem_filter.mp hq
      have pp : cutAt ≤ map p := Nat.le_of_not_gt fun h => np ((onSide p hp).mpr h)
      have qq : cutAt ≤ map q := Nat.le_of_not_gt fun h => nq ((onSide q hq).mpr h)
      change map p - cutAt = map q - cutAt at eq
      exact setInj p hp q hq (by omega)

theorem cut_map (s t : Input) (nonempty : 0 < length s) (k₁ k₂ : Nat)
    (witness : Finset Match) (aligns : induced s t witness)
    (feasible : budget s t k₁ k₂ witness) :
    ∃ f : Nat → Nat, Monotone f ∧ f 0 = 0 ∧ f (length s) = length t ∧
      (∀ i ≤ length s, i - k₁ ≤ f i ∧ f i ≤ i + k₂) ∧
      ∀ p ∈ witness, f p.1 ≤ p.2 ∧ p.2 < f (p.1 + 1) := by
  let preMatches (i : ℕ) := witness.filter (fun p => p.1 < i)
  let height (i : ℕ) := (preMatches i).sup (fun p => p.2+1)
  let f (i : ℕ) := if length s ≤ i then length t else height i
  have heightBound (i : ℕ) : height i ≤ length t := by
    apply Finset.sup_le
    intro p hp
    exact (aligns.1 p (Finset.mem_filter.mp hp).1).2.1
  have smaller {p : Match} (hp : p ∈ witness) {q : Match}
      (hq : q ∈ witness) (before : p.1 < q.1) : p.2 < q.2 := by
    have different : p ≠ q := fun eq => by subst q; omega
    rcases aligns.2.1 p hp q hq different with left|right <;> omega
  have heightMono : Monotone height := by
    intro i j ij
    apply Finset.sup_mono
    intro p hp
    obtain ⟨h,lt⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨h,lt.trans_le ij⟩
  have mf : Monotone f := by
    intro i j ij
    by_cases stop : length s ≤ j
    · by_cases done : length s ≤ i
      · simp [f,stop,done]
      · exact (by simpa [f,stop,done] using heightBound i)
    · have notDone : ¬ length s ≤ i := fun h => stop (h.trans ij)
      simpa [f,stop,notDone] using heightMono ij
  have pairedSide (i : ℕ) (p : Match) (hp : p ∈ witness) : p.1 < i ↔ p.2 < f i := by
    by_cases stop : length s ≤ i
    · have bounds := aligns.1 p hp
      simp [f,stop,bounds.1.trans_le stop,bounds.2.1]
    · simp only [f,stop,ite_false]
      constructor
      · intro before
        exact Finset.le_sup (f := fun p : Match => p.2+1)
          (Finset.mem_filter.mpr ⟨hp,before⟩)
      · intro below
        by_contra! beyond
        have bounded : height i ≤ p.2 := by
          apply Finset.sup_le
          intro q hq
          obtain ⟨hq,before⟩ := Finset.mem_filter.mp hq
          exact smaller hq hp (before.trans_le beyond)
        omega
  refine ⟨f,mf,?_,?_,?_,?_⟩
  · simp [f,Nat.not_le.mpr nonempty,height,preMatches]
  · simp [f]
  · intro i hi
    have counts := Finset.card_filter_add_card_filter_not (s := witness) (p := fun p => p.1 < i)
    have injective := induced_injective aligns
    have source := cardinal_cut_bounds (pred := fun p : Match => p.1 < i) injective.1
      (fun p hp => (aligns.1 p hp).1) (fun _ _ => Iff.rfl)
    have target := cardinal_cut_bounds (pred := fun p : Match => p.1 < i) injective.2
      (fun p hp => (aligns.1 p hp).2.1) (pairedSide i)
    obtain ⟨sPre,sPost⟩ := source
    obtain ⟨tPre,tPost⟩ := target
    have tEnd : f i ≤ length t := by
      by_cases stop : length s ≤ i
      · simp [f,stop]
      · simpa [f,stop] using heightBound i
    obtain ⟨fs,ft⟩ := feasible
    constructor <;> omega
  · intro p hp
    have lower : ¬ p.2 < f p.1 := fun h => (Nat.lt_irrefl _) ((pairedSide _ _ hp).mpr h)
    exact ⟨Nat.le_of_not_gt lower,(pairedSide _ _ hp).mp (Nat.lt_succ_self _)⟩

theorem accepts_sound (s t : Input) (k₁ k₂ : Nat) (band : Bool) (tree : Parse)
    (sourceValid : isMatching s) (targetValid : isMatching t)
    (parseValid : rootParse s tree) (accept : accepts s t k₁ k₂ band tree) :
    ∃ witness, induced s t witness ∧ budget s t k₁ k₂ witness := by
  obtain ⟨w, derivation, feasible⟩ := accept
  exact ⟨w,(derivation_sound s t k₁ k₂ band tree sourceValid targetValid parseValid.1
    _ _ _ derivation).1,feasible⟩


theorem aps_accepts_sound (s t : Input) (tree : Parse)
    (sourceValid : isMatching s) (targetValid : isMatching t)
    (parseValid : rootParse s tree) (accept : accepts s t (length s) 0 false tree) :
    ∃ witness, induced s t witness ∧ witness.card = length t := by
  obtain ⟨w, aligns, feasible⟩ :=
    accepts_sound s t (length s) 0 false tree sourceValid targetValid parseValid accept
  have targetRange : w.card ≤ (Finset.range (length t)).card := by
    apply Finset.card_le_card_of_injOn Prod.snd
    · intro p hp
      exact Finset.mem_range.mpr (aligns.1 p hp).2.1
    · exact (induced_injective aligns).2
  have lower : length t - w.card ≤ 0 := feasible.2
  simp only [Finset.card_range] at targetRange
  exact ⟨w,aligns,by omega⟩

end InducedPseudoknots
