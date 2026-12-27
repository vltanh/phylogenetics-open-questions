module
public import EditDetour.Upper
public section

namespace EditDetourChallenge
open EditDetour

theorem pair_optimum {A} [DecidableEq A] (z x : List A) :
    Arm z x (edit z x) ∧ ∀ c, Arm z x c → edit z x ≤ c := by
  exact EditDetour.pair_optimum z x

theorem fork_optimum {A} [DecidableEq A] (z x y : List A) :
    Fork false x y z (edit z x + edit z y) ∧
      ∀ n, Fork false x y z n → edit z x + edit z y ≤ n := by
  exact EditDetour.fork_optimum z x y

theorem unrestricted {A} [DecidableEq A] (X Y : List A → Prop) (z : List A) (B : Nat) :
    (∃ x y, X x ∧ Y y ∧ edit z x + edit z y ≤ B) ↔
      ∃ x y v d, X x ∧ Y y ∧ v.Sublist z ∧ Fork true x y v d ∧
        d+2*(z.length-v.length) ≤ B := by
  exact EditDetour.unrestricted X Y z B

theorem one_slack {A} [DecidableEq A] (X Y : List A → Prop) (D : Nat)
    (lower : ∀ x y, X x → Y y → D ≤ edit x y) (z : List A) :
    (∃ x y, X x ∧ Y y ∧ edit z x + edit z y ≤ D+1) ↔
      ∃ x y d, X x ∧ Y y ∧ Fork true x y z d ∧ d ≤ D+1 := by
  exact EditDetour.one_slack X Y D lower z

theorem two_slack {A} [DecidableEq A] (a : A) :
    Fork false [] [] [a] 2 ∧ ∀ d, ¬ Fork true [] [] [a] d := by
  exact EditDetour.two_slack a

theorem graph_language {Q R A} [DecidableEq A] (g : Q → A → Q → Prop) (h : R → A → R → Prop)
    (u u' : Q) (v v' : R) (B : Nat) (z : List A) :
    (∃ t, Run (ProductEdge g h) (u,v,B) z (u',v',t)) ↔
      ∃ x y, Walk g u x u' ∧ Walk h v y v' ∧ edit z x + edit z y ≤ B := by
  exact EditDetour.graph_language g h u u' v v' B z

theorem acyclic {Q R A} [DecidableEq A] {g : Q → A → Q → Prop} {h : R → A → R → Prop}
    (U : Q → Nat) (V : R → Nat) (gu : ∀ a c b, g a c b → U b < U a)
    (hv : ∀ a c b, h a c b → V b < V a) {p q : Vertex Q R} {c : Option A}
    (e : ProductEdge g h p c q) :
    U q.1 + V q.2.1 + q.2.2 < U p.1 + V p.2.1 + p.2.2 := by
  exact EditDetour.acyclic U V gu hv e

theorem state_lower {Q} [Fintype Q] (n k : Nat) (e : Q → Option Bool → Q → Prop)
    (start final : Q → Prop)
    (recognizes : ∀ z, accepts e start final z ↔
      edit z (List.replicate n false) + edit z (List.replicate n false) ≤ 2*k) :
    (n+1)*(k+1) ≤ Fintype.card Q := by
  exact EditDetour.state_lower n k e start final recognizes

theorem state_upper (n k : Nat) :
    ∃ (e : Cell n k → Option Bool → Cell n k → Prop) (start final : Cell n k → Prop),
      (∀ z, accepts e start final z ↔
        edit z (List.replicate n false) + edit z (List.replicate n false) ≤ 2*k) ∧
      Fintype.card (Cell n k) = (n+1)*(k+1) := by
  exact EditDetour.state_upper n k

end EditDetourChallenge
