module

public import EditRadius.Reduce
public import EditRadius.Pinning

@[expose] public noncomputable section

namespace EditRadius

open Finset

def ink (d : Duo) := repaint d.1 d.2
def painted (v : List Duo) := v.map ink

theorem position_bounds {W : Word} {A : Finset ℕ} {v : List Duo}
    (hs : legal W.length A 0 (lefts v)) (ht : legal W.length A 0 (rights v)) :
    ∀ d ∈ v, d.1.pos ≤ W.length ∧ d.2.pos ≤ W.length := by
  intro d hd
  have left := (legal_iff.mp hs).1 d.1 (List.mem_map_of_mem hd)
  have right := (legal_iff.mp ht).1 d.2 (List.mem_map_of_mem hd)
  exact ⟨(Nat.le_add_right _ _).trans left.2.1, (Nat.le_add_right _ _).trans right.2.1⟩

private theorem paint_suffix {W : Word} {A : Finset ℕ} {r : ℕ} {v : List Duo} {z : List Event}
    (l : List Event) (colors : ∀ a ∈ v, colorOK W r z a.1 a.2 ∧ ∀ c ∈ a.2.emit, c ∈ A)
    (hs : legal W.length A 0 (l++lefts v)) (hz : legal W.length A 0 z) (sz : z.length ≤ 2*r)
    (size : (l++lefts v).length ≤ r) (d : lev (write 0 W (l++lefts v)) (write 0 W z) ≤ r) :
    legal W.length A 0 (l++painted v) ∧
    lev (write 0 W (l++painted v)) (write 0 W z) ≤
      lev (write 0 W (l++lefts v)) (write 0 W z) := by
  induction v generalizing l with
  | nil => exact ⟨hs, le_rfl⟩
  | cons a v ih =>
    obtain ⟨⟨ok, hf⟩, tail⟩ := List.forall_mem_cons.mp colors
    have source : l++lefts (a::v) = l++[a.1]++lefts v := by simp [lefts]
    have target : l++painted (a::v) = l++[ink a]++painted v := by simp [painted]
    rw [source] at hs size d ⊢
    rw [target]
    have cost := paint_cost hs hf ok hz sz size d
    have step := repaint_legal hs hf ok.1
    obtain ⟨legal', bound⟩ := ih (l++[ink a]) tail step (by simpa using size) (cost.trans d)
    exact ⟨legal', bound.trans cost⟩

/-- **Lemma 11** (`lem:letters`). Replacing the surviving emissions by their partners preserves the distance budget. -/
theorem paint_all {W : Word} {A : Finset ℕ} {r : ℕ} {v : List Duo} {z : List Event}
    (ok : coupled W r z v) (fix : fixedSegments W r v)
    (hs : legal W.length A 0 (lefts v)) (ht : legal W.length A 0 (rights v))
    (hz : legal W.length A 0 z) (sz : z.length ≤ 2*r)
    (size : v.length ≤ r) (d : lev (write 0 W (lefts v)) (write 0 W z) ≤ r) :
    legal W.length A 0 (painted v) ∧
    lev (write 0 W (painted v)) (write 0 W z) ≤ lev (write 0 W (lefts v)) (write 0 W z) := by
  have colors (a : Duo) (ha : a ∈ v) : colorOK W r z a.1 a.2 ∧ ∀ c ∈ a.2.emit, c ∈ A := by
    obtain ⟨vis, mark⟩ := ok.1 a ha
    obtain ⟨h1, h2⟩ := position_bounds hs ht a ha
    exact ⟨color_of_pair vis mark (fix a ha) h1 h2,
      ((legal_iff.mp ht).1 a.2 (List.mem_map_of_mem ha)).2.2.2⟩
  exact paint_suffix [] colors hs hz sz (by simpa [lefts] using size) d

end EditRadius
