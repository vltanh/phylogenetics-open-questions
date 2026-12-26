import SlotLaw

namespace CollessCounts

/-- All binary words on the 2^h slots, stored by their two equal-length halves.
The lexicographic product is the usual left-to-right bit-word order. -/
def BitWord : ℕ → Type
  | 0 => Bool
  | h+1 => Lex (BitWord h × BitWord h)

instance wordOrder : (h : ℕ) → LinearOrder (BitWord h)
  | 0 => inferInstanceAs (LinearOrder Bool)
  | h+1 => by
    letI : LinearOrder (BitWord h) := wordOrder h
    exact inferInstanceAs (LinearOrder (Lex (BitWord h × BitWord h)))

def wordMarks : (h : ℕ) → BitWord h → ℕ
  | 0,b => if (b : Bool) = true then 1 else 0
  | h+1,w => wordMarks h (ofLex w).1 + wordMarks h (ofLex w).2

def wordGain : (h : ℕ) → BitWord h → ℕ
  | 0,_ => 0
  | h+1,w => wordGain h (ofLex w).1 + wordGain h (ofLex w).2 +
      min (wordMarks h (ofLex w).1) (wordMarks h (ofLex w).2)

/-- At each dyadic prefix, order the two subwords by their mark counts,
breaking a tie by the ordinary lexicographic order of their bits. -/
def canonical : (h : ℕ) → BitWord h → Prop
  | 0,_ => True
  | h+1,w => let l := (ofLex w).1; let r := (ofLex w).2
             canonical h l ∧ canonical h r ∧
               (wordMarks h l < wordMarks h r ∨ (wordMarks h l = wordMarks h r ∧ l ≤ r))

def sortPair {X : Type*} [LinearOrder X] : Sym2 X → Lex (X × X) :=
  Sym2.lift ⟨fun a b => toLex (min a b,max a b), fun a b => by dsimp; rw [min_comm a b,max_comm a b]⟩

theorem sortPair_mk {X : Type*} [LinearOrder X] (a b : X) :
    sortPair s(a,b) = toLex (min a b,max a b) := rfl

theorem sortPair_injective {X : Type*} [LinearOrder X] : Function.Injective (@sortPair X _) := by
  have inverse (q : Sym2 X) : Sym2.mk (ofLex (sortPair q)) = q := by
    induction q using Sym2.ind with | _ a b =>
      rcases le_total a b with le|le
      · simp [sortPair_mk,min_eq_left le,max_eq_right le]
      · simp [sortPair_mk,min_eq_right le,max_eq_left le,Sym2.eq_swap (a := b) (b := a)]
  intro x y h
  rw [←inverse x,←inverse y,h]

def encodeWord : (h s : ℕ) → Placement h s → BitWord h
  | 0,s,_ => decide (s=1)
  | h+1,s,.inl ⟨a,l,r⟩ => toLex (encodeWord h a l,encodeWord h (s-a) r)
  | h+1,s,.inr (_,q) => sortPair (q.map (encodeWord h (s/2)))

theorem encode_spec (h s : ℕ) (p : Placement h s) :
    wordMarks h (encodeWord h s p) = s ∧ canonical h (encodeWord h s p) ∧
    wordGain h (encodeWord h s p) = gain h s p := by
  induction h generalizing s with
  | zero =>
    have le := p.down
    rcases (show s=0 ∨ s=1 by omega) with rfl|rfl <;> exact ⟨rfl,True.intro,rfl⟩
  | succ h ih =>
    rcases p with ⟨a,l,r⟩ | ⟨ev,q⟩
    · obtain ⟨ml,cl,gl⟩ := ih _ l
      obtain ⟨mr,cr,gr⟩ := ih _ r
      have small := a.isLt
      have lt : a.val < s-a := by omega
      simp [encodeWord,wordMarks,wordGain,canonical,ml,mr,cl,cr,gl,gr,lt,min_eq_left lt.le,gain]
      omega
    · have even := ev.down
      have total : s/2+s/2=s := by omega
      induction q using Sym2.ind with | _ x y =>
        obtain ⟨mx,cx,gx⟩ := ih _ x
        obtain ⟨my,cy,gy⟩ := ih _ y
        rcases le_total (encodeWord h _ x) (encodeWord h _ y) with lt|lt
        · simp [encodeWord,Sym2.map_pair_eq,sortPair_mk,min_eq_left lt,max_eq_right lt,
            wordMarks,wordGain,canonical,mx,my,cx,cy,gx,gy,total,lt,gain]
        · simp [encodeWord,Sym2.map_pair_eq,sortPair_mk,min_eq_right lt,max_eq_left lt,
            wordMarks,wordGain,canonical,mx,my,cx,cy,gx,gy,total,lt,gain,Nat.add_comm]

private theorem equal_first (h s : ℕ) (q : Sym2 (Placement h s)) :
    wordMarks h (ofLex (sortPair (q.map (encodeWord h s)))).1 = s := by
  induction q using Sym2.ind with | _ x y =>
    rcases le_total (encodeWord h _ x) (encodeWord h _ y) with le|le
    · simpa [sortPair_mk,min_eq_left le] using (encode_spec h s x).1
    · simpa [sortPair_mk,min_eq_right le] using (encode_spec h s y).1

theorem encodeWord_injective (h s : ℕ) : Function.Injective (encodeWord h s) := by
  induction h generalizing s with
  | zero => exact fun a b _ => @Subsingleton.elim (PLift (s≤1)) _ a b
  | succ h ih =>
    intro p q eq
    rcases p with ⟨a,l,r⟩ | ⟨ev,p⟩ <;> rcases q with ⟨b,u,v⟩ | ⟨ew,q⟩
    · change toLex (encodeWord h a l,encodeWord h (s-a) r) =
        toLex (encodeWord h b u,encodeWord h (s-b) v) at eq
      have pair := Prod.mk.inj (toLex.injective eq)
      have index : a=b := Fin.ext <| by
        simpa only [(encode_spec h _ l).1,(encode_spec h _ u).1] using congrArg (wordMarks h) pair.1
      subst b
      rw [ih _ pair.1,ih _ pair.2]
    · have left := congrArg (fun w : BitWord (h+1) => wordMarks h (ofLex w).1) eq
      change wordMarks _ (encodeWord _ _ _) = wordMarks h (ofLex (sortPair (q.map (encodeWord h _)))).1 at left
      rw [(encode_spec _ _ l).1,equal_first] at left
      have := a.isLt
      have := ew.down
      omega
    · have left := congrArg (fun w : BitWord (h+1) => wordMarks h (ofLex w).1) eq
      change wordMarks h (ofLex (sortPair (p.map (encodeWord h _)))).1 = wordMarks _ (encodeWord _ _ _) at left
      rw [(encode_spec _ _ u).1,equal_first] at left
      have := b.isLt
      have := ev.down
      omega
    · have ee := (Sym2.map.injective (ih (s/2))) (sortPair_injective eq)
      subst q; rw [Subsingleton.elim ev ew]

private theorem encode_cast {h a b : ℕ} (e : a=b) (r : Placement h b) :
    encodeWord h a (e.symm ▸ r) = encodeWord h b r := by subst b; rfl

private theorem encode_sym_cast {h a b : ℕ} (e : a=b) (q : Sym2 (Placement h b)) :
    (e.symm ▸ q : Sym2 (Placement h a)).map (encodeWord h a) = q.map (encodeWord h b) := by subst b; rfl

private theorem strict_word {h a b : ℕ} (lt : a<b) (l : Placement h a) (r : Placement h b) :
    ∃ p : Placement (h+1) (a+b), encodeWord (h+1) (a+b) p = toLex (encodeWord h a l,encodeWord h b r) := by
  have eq : a+b-a=b := by omega
  refine ⟨.inl ⟨⟨a,by omega⟩,l,eq.symm ▸ r⟩,?_⟩
  change toLex (encodeWord h a l,encodeWord h (a+b-a) (eq.symm ▸ r)) = _
  rw [encode_cast eq]

private theorem tied_word {h a : ℕ} (l r : Placement h a) (le : encodeWord h a l ≤ encodeWord h a r) :
    ∃ p : Placement (h+1) (a+a), encodeWord (h+1) (a+a) p = toLex (encodeWord h a l,encodeWord h a r) := by
  have eq : (a+a)/2=a := by omega
  refine ⟨.inr (⟨by omega⟩,eq.symm ▸ Sym2.mk (l,r)),?_⟩
  change sortPair ((eq.symm ▸ Sym2.mk (l,r) : Sym2 (Placement h ((a+a)/2))).map _) = _
  rw [encode_sym_cast eq,Sym2.map_pair_eq,sortPair_mk,min_eq_left le,max_eq_right le]

private theorem weak_tied_word {h a b : ℕ} (eq : a=b) (l : Placement h a) (r : Placement h b)
    (le : encodeWord h a l ≤ encodeWord h b r) :
    ∃ p : Placement (h+1) (a+b), encodeWord (h+1) (a+b) p = toLex (encodeWord h a l,encodeWord h b r) := by
  subst b
  exact tied_word l r le

theorem canonical_has_placement (h : ℕ) (w : BitWord h) (hw : canonical h w) :
    ∃ p : Placement h (wordMarks h w), encodeWord h (wordMarks h w) p = w := by
  induction h with
  | zero =>
    change Bool at w
    cases w
    · exact ⟨⟨by decide⟩,rfl⟩
    · exact ⟨⟨by decide⟩,rfl⟩
  | succ h ih =>
    let l := (ofLex w).1
    let r := (ofLex w).2
    change canonical h l ∧ canonical h r ∧ (wordMarks h l < wordMarks h r ∨
      wordMarks h l = wordMarks h r ∧ l ≤ r) at hw
    obtain ⟨cl,cr,cmp⟩ := hw
    obtain ⟨lp,el⟩ := ih l cl
    obtain ⟨rp,er⟩ := ih r cr
    change ∃ p : Placement (h+1) (wordMarks h l+wordMarks h r),
      encodeWord (h+1) (wordMarks h l+wordMarks h r) p = toLex (l,r)
    rcases cmp with lt | ⟨eq,le⟩
    · simpa only [el,er] using strict_word lt lp rp
    · have ord : encodeWord h _ lp ≤ encodeWord h _ rp := by rw [el,er]; exact le
      simpa only [el,er] using weak_tied_word eq lp rp ord

/-- Identify the recursive halves with ordinary binary vectors of the specified length. -/
def wordBits : (h : ℕ) → BitWord h ≃ (Fin (2^h) → Bool)
  | 0 => {
      toFun := fun b _ => b
      invFun := fun f => f 0
      left_inv := fun _ => rfl
      right_inv := by intro f; funext i; have : i=0 := Fin.ext (by have q := i.isLt; norm_num at q; omega); subst i; rfl }
  | h+1 => ofLex.trans <| ((wordBits h).prodCongr (wordBits h)).trans <|
      (Equiv.sumArrowEquivProdArrow (Fin (2^h)) (Fin (2^h)) Bool).symm.trans <|
      Equiv.arrowCongr (finSumFinEquiv.trans (finCongr (by rw [pow_succ]; omega))) (Equiv.refl Bool)

instance canonicalDecidable : (h : ℕ) → (w : BitWord h) → Decidable (canonical h w)
  | 0,_ => isTrue True.intro
  | h+1,w => by
    letI := canonicalDecidable h (ofLex w).1
    letI := canonicalDecidable h (ofLex w).2
    unfold canonical; infer_instance

/-- Elementary test on one length-2^h bit vector. -/
def acceptsWord (h s : ℕ) (v : Fin (2^h) → Bool) : Prop :=
  let w := (wordBits h).symm v
  wordMarks h w = s ∧ canonical h w ∧ wordGain h w = digitTotal s

instance (h s : ℕ) (v : Fin (2^h) → Bool) : Decidable (acceptsWord h s v) := by
  unfold acceptsWord; infer_instance

/-- Bijection underlying the finite bit-vector expression for the coefficients. -/
noncomputable def bestEquivVectors (h s : ℕ) :
    BestPlacement h s ≃ {v : Fin (2^h) → Bool // acceptsWord h s v} := by
  let f (p : BestPlacement h s) : {v : Fin (2^h) → Bool // acceptsWord h s v} :=
    ⟨wordBits h (encodeWord h s p.val), by
      have spec := encode_spec h s p.val
      simp only [acceptsWord,Equiv.symm_apply_apply]
      exact ⟨spec.1,spec.2.1,spec.2.2.trans p.property⟩⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro x y eq
    apply Subtype.ext
    apply encodeWord_injective h s
    exact (wordBits h).injective (congrArg Subtype.val eq)
  · rintro ⟨v,valid⟩
    let w := (wordBits h).symm v
    change wordMarks h w = s ∧ canonical h w ∧ wordGain h w = digitTotal s at valid
    obtain ⟨ms,can,good⟩ := valid
    subst s
    obtain ⟨p,ep⟩ := canonical_has_placement h w can
    have stat := (encode_spec _ _ p).2.2
    rw [ep] at stat
    refine ⟨⟨p,stat.symm.trans good⟩,Subtype.ext ?_⟩
    change wordBits h (encodeWord _ _ p) = v
    rw [ep]
    exact (wordBits h).apply_symm_apply v

/-- An explicit finite sum on bit vectors; no smaller optimizer counts occur on the right. -/
theorem slotCount_bitwords (h s : ℕ) :
    slotCount h s = ∑ v : Fin (2^h) → Bool, if acceptsWord h s v then 1 else 0 := by
  classical
  rw [slotCount,Nat.card_congr (bestEquivVectors h s),Nat.card_eq_fintype_card]
  simp [Fintype.card_subtype]

/-- A closed finite sum depending only on h,s, binary words, and binomial coefficients. -/
theorem slotCount_newton_words (h s : ℕ) (positive : 1≤s) :
    (slotCount h s : ℚ) = ∑ j ∈ Finset.range s, h.choose j •
      (∑ i ∈ Finset.range (j+1), ((-1:ℤ)^(j-i) * j.choose i) •
        ((∑ v : Fin (2^i) → Bool, if acceptsWord i s v then 1 else 0 : ℕ) : ℚ)) := by
  calc
    _ = ∑ j ∈ Finset.range s, h.choose j • coefficient (slotSeq s) j := count_closed slotLaw s h positive
    _ = _ := by simp only [coefficient,slotSeq,slotCount_bitwords]

end CollessCounts
