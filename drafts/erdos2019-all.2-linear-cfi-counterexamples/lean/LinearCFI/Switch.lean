import LinearCFI.Cards

/-! The path from the deleted boundary to the charged last block determines
an explicit involution on the actual vertices. Its restriction to survivors
is the required isomorphism of ordinary leaf-deleted, suppressed cards. -/
namespace LinearCFI
variable {m : ℕ}

def leftFlip (x : Label m) (v : Block m) : Bool :=
  match x with
  | .inl w => decide (w.val<v.val)
  | .inr false => true
  | .inr true => false

def pendantFlip (x : Label m) (v : Block m) : Bool :=
  match x with
  | .inl w => decide (v=w)
  | .inr _ => false

def rightFlip (x : Label m) (v : Block m) : Bool :=
  bxor (leftFlip x v) (bxor (pendantFlip x v) (oddCharge m v))

theorem valid_switch (x : Label m) (v : Block m) :
    ValidFlips (isLeft v) (isRight v) false (oddCharge m v) (kind x v)
      (leftFlip x v) (rightFlip x v) (pendantFlip x v) := by
  refine ⟨switch_charge_cancel _ _ _, (kind_geometry x v).1,
    (kind_geometry x v).2, ?_, ?_, ?_⟩
  · intro hl hk
    have hv : v.val=0 := by simpa [isLeft] using hl
    cases x with
    | inl w => simp [leftFlip,hv]
    | inr b => cases b
               · have he : v=first m := Fin.ext hv
                 simp [kind,he] at hk
               · rfl
  · intro hr hk
    have hv : v.val=m+1 := by simpa [isRight] using hr
    have hd : oddCharge m v=true := hr
    cases x with
    | inl w =>
        by_cases he : v=w
        · subst w
          simp [rightFlip,leftFlip,pendantFlip,bxor,hd]
        · have hlt : w.val<v.val := by
            have hw := w.isLt
            have hn : w.val≠v.val := by intro h; exact he (Fin.ext h.symm)
            omega
          simp [rightFlip,leftFlip,pendantFlip,bxor,hd,he,hlt]
    | inr b => cases b
               · simp [rightFlip,leftFlip,pendantFlip,bxor,hd]
               · have he : v=last m := Fin.ext hv
                 simp [kind,he] at hk
  · intro hk
    cases x with
    | inl w =>
        have he : v≠w := by intro h; simp [kind,h] at hk
        simp [pendantFlip,he]
    | inr b => cases b <;> rfl

theorem matching_flips (x : Label m) (v w : Block m) (hvw : v.val+1=w.val) :
    rightFlip x v = leftFlip x w := by
  have hv : v.val < m + 1 := by have := w.isLt; omega
  have hd := (before_last hv).2
  cases x with
  | inl u =>
      by_cases he : v=u
      · subst u
        have hlt : v.val<w.val := by omega
        simp [rightFlip,leftFlip,pendantFlip,bxor,hd,hlt]
      · have hne : u.val≠v.val := by intro h; exact he (Fin.ext h.symm)
        by_cases hlt : u.val<v.val
        · have hlw : u.val<w.val := by omega
          simp [rightFlip,leftFlip,pendantFlip,bxor,hd,he,hlt,hlw]
        · have hlw : ¬u.val<w.val := by omega
          simp [rightFlip,leftFlip,pendantFlip,bxor,hd,he,hlt,hlw]
  | inr b => cases b <;> simp [rightFlip,leftFlip,pendantFlip,bxor,hd]

def switch (x : Label m) : Equiv.Perm (Vertex m) where
  toFun u := vertexAt u.1 (permSlot (leftFlip x u.1) (rightFlip x u.1) (pendantFlip x u.1) u.2)
  invFun u := vertexAt u.1 (permSlot (leftFlip x u.1) (rightFlip x u.1) (pendantFlip x u.1) u.2)
  left_inv u := by rcases u with ⟨v,s⟩; simp [vertexAt,permSlot_involutive]
  right_inv u := by rcases u with ⟨v,s⟩; simp [vertexAt,permSlot_involutive]

theorem switch_survives (x : Label m) (u : Vertex m) :
    Survives x (switch x u) ↔ Survives x u := by
  rcases u with ⟨v,s⟩
  change Survives x (vertexAt v (permSlot (leftFlip x v) (rightFlip x v) (pendantFlip x v) s)) ↔ Survives x (vertexAt v s)
  rw [survives_iff,survives_iff]
  exact not_congr (perm_preserves_erasure _ _ _ _ _ _ _ _ (valid_switch x v) s)

def cardSwitch (x : Label m) : Equiv.Perm (CardVertex m x) :=
  (switch x).subtypeEquiv (fun u => (switch_survives x u).symm)

theorem connector_switch (x : Label m) (u v : Vertex m) :
    Connector u v ↔ Connector (switch x u) (switch x v) := by
  by_cases h : u.1.val+1=v.1.val
  · change (_ ∧ _) ↔ (_ ∧ _)
    simp only [show (switch x u).1=u.1 from rfl, show (switch x v).1=v.1 from rfl, h, true_and]
    exact connector_slots_switch _ _ _ _ _ _ (matching_flips x u.1 v.1 h) u.2 v.2
  · simp [Connector,switch,vertexAt,h]

theorem switch_card_adjacency (x : Label m) (u v : CardVertex m x) :
    CardAdj (evenCharge m) x u v ↔
      CardAdj (oddCharge m) x (cardSwitch x u) (cardSwitch x v) := by
  rcases u with ⟨⟨a,s⟩,hs⟩
  rcases v with ⟨⟨b,t⟩,ht⟩
  by_cases hab : a=b
  · subst b
    let s' := permSlot (leftFlip x a) (rightFlip x a) (pendantFlip x a) s
    let t' := permSlot (leftFlip x a) (rightFlip x a) (pendantFlip x a) t
    have hs' : Survives x (vertexAt a s') := (cardSwitch x ⟨(a, s), hs⟩).2
    have ht' : Survives x (vertexAt a t') := (cardSwitch x ⟨(a, t), ht⟩).2
    exact (card_same_block (evenCharge m) x a s t hs ht).trans
      ((local_card_switch _ _ _ _ _ _ _ _ (valid_switch x a) s t).trans
        (card_same_block (oddCharge m) x a s' t' hs' ht').symm)
  · rw [card_different_blocks _ _ _ _ hab,
      card_different_blocks _ _ _ _ (show (cardSwitch x ⟨(a,s),hs⟩).1.1 ≠
        (cardSwitch x ⟨(b,t),ht⟩).1.1 from hab)]
    exact or_congr (connector_switch x (a,s) (b,t)) (connector_switch x (b,t) (a,s))

theorem switch_label_fixed (x y : Label m) (hy : Survives x (labelVertex y)) :
    switch x (labelVertex y)=labelVertex y := by
  have apply_slot : ∀v s,
      (s=9 ∨ (isLeft v=true ∧ s=5) ∨ (isRight v=true ∧ s=7)) →
      Survives x (vertexAt v s) → switch x (vertexAt v s)=vertexAt v s := by
    intro v s hleaf hs
    apply congrArg (vertexAt v)
    exact surviving_leaf_slot_fixed _ _ _ _ _ _ _ _ (valid_switch x v) s hleaf
      ((survives_iff x v s).mp hs)
  cases y with
  | inl v => exact apply_slot v 9 (Or.inl rfl) hy
  | inr b => cases b
             · exact apply_slot (first m) 5
                 (Or.inr (Or.inl ⟨(first_flags (m := m)).1,rfl⟩)) hy
             · exact apply_slot (last m) 7
                 (Or.inr (Or.inr ⟨(last_flags (m := m)).2,rfl⟩)) hy

/-- A fully specified isomorphism of each pair of actual suppressed cards. -/
def deletionIso (m : ℕ) (x : Label m) : CardIso (evenCharge m) (oddCharge m) x where
  index := cardSwitch x
  adjacency := switch_card_adjacency x
  labels y hy := by
    apply Subtype.ext
    exact switch_label_fixed x y hy

theorem all_leaf_cards_isomorphic (m : ℕ) :
    ∀ x : Label m, Nonempty (CardIso (evenCharge m) (oddCharge m) x) :=
  fun x => ⟨deletionIso m x⟩

end LinearCFI
