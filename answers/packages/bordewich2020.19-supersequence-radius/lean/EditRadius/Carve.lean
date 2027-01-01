module

public import EditRadius.Box

@[expose] public noncomputable section

namespace EditRadius

open Finset

def Carve {X T : Word} {n : ℕ} (t : Track X T n) (L A R U : Word) :=
  ∃ x y h v k, x ≤ y ∧ y ≤ X.length ∧
    X.take x = L ++ copies U h ∧ X.drop y = copies U k ++ R ∧
    A = copies U h ++ sl X x y ++ copies U k ∧
    sl T (t.f x) (t.f y) = copies U v

theorem carve_box {W : Word} {A : Finset ℕ} {r a b p i j n : ℕ} {l m u z : List Event}
    (g : Box W r a b p i j) (s : zone W A r i j l m u)
    (hz : legal W.length A 0 z) (sz : z.length ≤ 2*r) (away : clearBox r i j z)
    (size : (l++m++u).length ≤ r) (hn : n ≤ r)
    (t : Track (write 0 W (l++m++u)) (write 0 W z) n) :
    Carve t (part W 0 i l) (part W i j m) (part W j W.length u) (sl W a (a+p)) := by
  sorry

end EditRadius
