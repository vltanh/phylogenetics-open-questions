module

public import EditRadius.RoundBox

@[expose] public noncomputable section

namespace EditRadius

open Finset

def beforeBlock (r s : ℕ) (l : List Event) := ∀ e ∈ l, e.pos+3*H r < s
def afterBlock (r t : ℕ) (u : List Event) := ∀ e ∈ u, t+3*H r < e.pos

theorem frame {W : Word} {A : Finset ℕ} {r a b p s t : ℕ} {l m u : List Event}
    (hp : p ∈ shortPeriods W r a b) (hm : p = sInf (shortPeriods W r a b)) (hw : b ≤ W.length)
    (lo : a+3*H r < s) (st : s ≤ t) (hi : t+3*H r < b)
    (hl : legal W.length A 0 l) (hmid : legal W.length A 0 m) (hu : legal W.length A 0 u)
    (left : beforeBlock r s l) (middle : ∀ e ∈ m, s ≤ e.pos ∧ e.pos ≤ t) (right : afterBlock r t u) :
    zone W A r (boxLeft r a p s) (boxRight r a p t) l m u := by
  obtain ⟨g, _, _, _, _, ls, tr, sl, rt⟩ := round_box hp hm hw lo st hi
  refine ⟨Nat.le_add_right .., g.wide, Nat.sub_le .., (box_size g).2.1,
    legal_restrict hl ?_, legal_restrict hmid ?_, legal_restrict hu ?_⟩
  · intro e he
    have before := Nat.lt_of_add_lt_add_right ((left e he).trans sl)
    exact ⟨Nat.zero_le _, (Nat.add_le_add_left (Bool.toNat_le e.read) e.pos).trans
      (before.trans_le (Nat.sub_le ..))⟩
  · intro e he
    obtain ⟨le, et⟩ := middle e he
    exact ⟨ls.trans le, (Nat.add_le_add_left (Bool.toNat_le e.read) e.pos).trans
      (et.trans_lt tr)⟩
  · intro e he
    exact ⟨(Nat.le_add_right ..).trans (rt.trans (right e he)).le,
      ((legal_iff.mp hu).1 e he).2.1⟩

theorem frame_legal {W : Word} {A : Finset ℕ} {r i j : ℕ} {l m u : List Event}
    (f : zone W A r i j l m u) : legal W.length A 0 (l++m++u) := by
  obtain ⟨hl, hm, hu⟩ := f.widen f.ia le_rfl le_rfl f.bj
  exact legal_join (Nat.zero_le _) (f.bj.trans f.jw)
    (legal_join (Nat.zero_le _) f.ab hl hm) hu

end EditRadius
