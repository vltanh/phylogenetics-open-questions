module

public import EditRadius.Origin
public import EditRadius.WindowSymbol
public import EditRadius.Emission

@[expose] public noncomputable section

namespace EditRadius

open Finset

def colorOK (W : Word) (r : ℕ) (z : List Event) (e f : Event) :=
  e.emit.isSome = f.emit.isSome ∧
  (∀ c, e.emit = some c → (∃ v ∈ z, v.emit = some c) → f.emit = some c) ∧
  nearLetter r W e = nearLetter r W f ∧ windowsAgree W r e.pos f.pos

theorem paint_cost {W : Word} {A : Finset ℕ} {l u z : List Event} {e f : Event} {r : ℕ}
    (hs : legal W.length A 0 (l++[e]++u)) (hf : ∀ c ∈ f.emit, c ∈ A)
    (ok : colorOK W r z e f) (hz : legal W.length A 0 z) (sz : z.length ≤ 2*r)
    (size : (l++[e]++u).length ≤ r) (dist : lev (write 0 W (l++[e]++u)) (write 0 W z) ≤ r) :
    lev (write 0 W (l++[repaint e f]++u)) (write 0 W z) ≤
    lev (write 0 W (l++[e]++u)) (write 0 W z) := by
  have h' := repaint_legal hs hf ok.1
  obtain ⟨out,da,db⟩ := output_emit hs
  rw [(output_emit h').1,out]
  simp only [repaint,advance]
  have flag := ok.1
  cases he : e.emit with
  | none =>
    have hnone : f.emit = none := by simpa [he] using flag.symm
    rw [hnone]
  | some c =>
    obtain ⟨d,hd⟩ : ∃ d, f.emit = some d := by
      cases hh : f.emit <;> simp_all only [Option.isSome_none,Option.isSome_some,
        reduceCtorEq, Option.some.injEq, exists_eq']
    rw [hd]
    by_cases eq : c = d
    · rw [eq]
    rw [out,he] at dist
    simp only [Option.toList_some,List.append_assoc,List.singleton_append] at dist ⊢
    let p := part W 0 e.pos l
    let q := part W (e.pos+e.read.toNat) W.length u
    let T := write 0 W z
    let n := lev (p++c::q) T
    have hn : n ≤ r := dist
    apply (lev_iff ..).mpr
    apply change_letter d ((lev_iff (p++c::q) T _).mp le_rfl)
    intro i hi hi' hit
    have same : f.emit = some c := by
      rcases from_script hz hit with emit|⟨k,hk,h1,h2⟩
      · exact ok.2.1 c he emit
      refine near_agree ok.2.2.1 ok.2.2.2 he hk ?_ ?_ <;>
        simp only [List.length_append,List.length_cons,List.length_nil] at size <;>
        change i ≤ p.length+n at hi <;> change p.length ≤ i+n at hi' <;>
        unfold D <;> unfold p at * <;> omega
    exact eq (Option.some.inj (same.symm.trans hd))

end EditRadius
