module
public import TrinetBlocks.Extension
public import TrinetBlocks.Key

public noncomputable section
namespace TrinetBlocks

private theorem decode_empty_iff {d : Tree} (hd : legal false d) :
    decode d = .empty ↔ d = .empty := by
  constructor
  · intro he
    apply legal_empty_of_no_leaves hd
    rw [← leaves_decode d, he]
    rfl
  · rintro rfl
    rfl

private theorem decodeF_cons {a : Tree} {f : Forest}
    (h : forestLegal false (.cons a f)) :
    decodeF (.cons a f) = .cons (decode a) (decodeF f) := by
  have ha : decode a ≠ .empty := fun he => h.1 ((decode_empty_iff h.2.1).mp he)
  simp [decodeF, prepend, ha]

private theorem decodeF_items_length {f : Forest} (h : forestLegal false f) :
    (decodeF f).items.length = f.items.length := by
  cases f with
  | nil => rfl
  | cons a f => simp [decodeF_cons h, Forest.items, decodeF_items_length h.2.2]

private theorem decode_slots_length {b : Tree} {l r : Forest}
    (hb : legal false b) (hl : forestLegal false l) (hr : forestLegal false r) :
    (present (decode b) ++ (decodeF l).items ++ (decodeF r).items).length =
      (present b ++ l.items ++ r.items).length := by
  have hl' := decodeF_items_length hl
  have hr' := decodeF_items_length hr
  by_cases h : b = .empty <;> simp [present, decode_empty_iff hb, h, hl', hr', decode]

private theorem catSide_cons_ne_empty {a : Tree} {f : Forest}
    (h : a ≠ .empty) : catSide (.cons a f) ≠ .empty := by
  rw [catSide]
  by_cases he : catSide f = .empty <;> simp [smartFork,h,he]

private theorem ordinaryGall_noBottom_fork {l r : Forest} (hl : forestLegal true l)
    (hr : forestLegal true r) (hs : 2 ≤ (l.items ++ r.items).length) :
    ∃ a b, ordinaryGall .empty l r = .fork a b := by
  cases l with
  | nil =>
    cases r with
    | nil => simp [Forest.items] at hs
    | cons c r =>
      cases r with
      | nil => simp [Forest.items] at hs
      | cons a rest =>
        have hcat := catSide_cons_ne_empty (f := rest) hr.2.2.1
        refine ⟨c,catSide (.cons a rest),?_⟩
        change smartFork .empty (smartFork c (catSide (.cons a rest))) = _
        simp [smartFork,hr.1,hcat]
  | cons c rest =>
    cases r with
    | nil =>
      cases rest with
      | nil => simp [Forest.items] at hs
      | cons a rest =>
        have hcat := catSide_cons_ne_empty (f := rest) hl.2.2.1
        have hwhole := catSide_cons_ne_empty (f := .cons a rest) hl.1
        refine ⟨c,catSide (.cons a rest),?_⟩
        change smartFork (catSide (.cons c (.cons a rest))) .empty = _
        have hstep : catSide (.cons c (.cons a rest)) = smartFork c (catSide (.cons a rest)) := rfl
        simp only [smartFork, hwhole, ite_false, ite_true] at *
        simpa only [smartFork, hl.1, hcat, ite_false] using hstep
    | cons d tail =>
      have hl' := catSide_cons_ne_empty (f := rest) hl.1
      have hr' := catSide_cons_ne_empty (f := tail) hr.1
      refine ⟨catSide (.cons c rest),catSide (.cons d tail),?_⟩
      simp only [ordinaryGall, ite_true, smartFork, hl', hr', ite_false]

private theorem codeTip_of_decode {d : Tree} {x : Nat} (hd : legal false d)
    (hi : CodeIso (decode d) (.tip x)) : d = .tip x := by
  have he : decode d = .tip x := by
    cases hx : decode d with
    | tip y => simp [hx, CodeIso] at hi ⊢; exact hi
    | _ => simp [hx, CodeIso] at hi
  exact legal_tip_of_leaf hd (by rw [← leaves_decode d, he]; rfl)

private theorem code_side_tips {f : Forest} (hf : forestLegal false f)
    (xs : List Nat) (hi : SideIso (decodeF f) (Forest.pack (xs.map Tree.tip))) :
    f = Forest.pack (xs.map Tree.tip) := by
  induction xs generalizing f with
  | nil =>
    cases f with
    | nil => rfl
    | cons a f => simp [Forest.pack, decodeF_cons hf, SideIso] at hi
  | cons x xs ih =>
    cases f with
    | nil => simp [Forest.pack, decodeF, SideIso] at hi
    | cons a f =>
      rw [decodeF_cons hf] at hi
      change CodeIso (decode a) (.tip x) ∧ SideIso (decodeF f) (Forest.pack (xs.map Tree.tip)) at hi
      change Forest.cons a f = .cons (.tip x) (Forest.pack (xs.map Tree.tip))
      rw [codeTip_of_decode hf.2.1 hi.1, ih hf.2.2 hi.2]

private theorem decoded_attachment {d : Tree} {a b c : Nat} (hd : legal false d)
    (hi : key (decode d) = key (attachment a b c)) :
    d = .gall (.tip c) .nil (.cons (.tip a) (.cons (.tip b) .nil)) ∨
    d = .gall (.tip c) (.cons (.tip a) (.cons (.tip b) .nil)) .nil := by
  have hh := (key_eq_codeIso _ _).mp hi
  cases d with
  | empty => simp [decode, attachment, CodeIso] at hh
  | tip x => simp [decode, attachment, CodeIso] at hh
  | fork u v =>
    obtain ⟨hu,hv,hlu,hlv⟩ := hd
    have hdu : decode u ≠ .empty := fun h => hu ((decode_empty_iff hlu).mp h)
    have hdv : decode v ≠ .empty := fun h => hv ((decode_empty_iff hlv).mp h)
    simp [decode, smartFork, hdu, hdv, attachment, CodeIso] at hh
  | gall bot l r =>
    obtain ⟨_, hs, hb, hl, hr⟩ := hd
    have hs' := (decode_slots_length hb hl hr).symm ▸ hs
    by_cases h : bot = .empty
    · subst bot
      have hsR : 2 ≤ ((decodeF l).items ++ (decodeF r).items).length := by
        simpa [present, decode] using hs'
      obtain ⟨a,b,hab⟩ := ordinaryGall_noBottom_fork (legal_decodeF l) (legal_decodeF r) hsR
      simp [decode,hab,attachment,CodeIso] at hh
    · have hb' : decode bot ≠ .empty := fun he => h ((decode_empty_iff hb).mp he)
      have htree : decode (.gall bot l r) = .gall (decode bot) (decodeF l) (decodeF r) := by
        rw [decode, ordinaryGall, if_neg hb', smartGall_keep _ _ _ hs']
      rw [htree] at hh
      change CodeIso (decode bot) (.tip c) ∧
        ((SideIso (decodeF l) .nil ∧ SideIso (decodeF r) (Forest.pack ([a,b].map Tree.tip))) ∨
          (SideIso (decodeF l) (Forest.pack ([a,b].map Tree.tip)) ∧ SideIso (decodeF r) .nil)) at hh
      have hc := codeTip_of_decode hb hh.1
      rcases hh.2 with h | h
      · exact Or.inl (by rw [hc, code_side_tips hl [] h.1, code_side_tips hr [a,b] h.2]; rfl)
      · exact Or.inr (by rw [hc, code_side_tips hl [a,b] h.1, code_side_tips hr [] h.2]; rfl)

theorem opposite_orders : ¬ ∃ n, Ordinary {0,1,2,3} n ∧
    key (restrictOrd {0,1,2} n) = key (attachment 0 1 2) ∧
    key (restrictOrd {0,1,3} n) = key (attachment 1 0 3) := by
  rintro ⟨n,hn,h012,h013⟩
  obtain ⟨hstate,hdec⟩ := ordinary_code hn
  have h012' : key (decode (trace {0,1,2} n)) = key (attachment 0 1 2) := by
    rw [decode_trace_tree,hdec]
    exact h012
  have h013' : key (decode (trace {0,1,3} n)) = key (attachment 1 0 3) := by
    rw [decode_trace_tree,hdec]
    exact h013
  have hA := decoded_attachment (legal_trace {0,1,2} n hstate.1) h012'
  have hB := decoded_attachment (legal_trace {0,1,3} n hstate.1) h013'
  have eqTrace : trace {0,1} (trace {0,1,2} n) = trace {0,1} (trace {0,1,3} n) := by
    rw [trace_comp,trace_comp]
    congr 1
  rcases hA with hA | hA <;> rcases hB with hB | hB <;> rw [hA,hB] at eqTrace
  all_goals contradiction

end TrinetBlocks
