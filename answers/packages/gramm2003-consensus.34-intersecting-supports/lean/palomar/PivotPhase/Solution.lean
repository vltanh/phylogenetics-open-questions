module
public import PivotPhase.Paths
public section

namespace PivotPhaseChallenge
open PivotPhase Finset
open scoped Classical
variable {X R V : Type*} {D : Petal X R} {c : X → Bool}

theorem test (L : Local D) (P : pins D c) : safe D c ↔ proper D c :=
  PivotPhase.test L P

theorem sound (L : Local D) (P : pins D c) (G : signed D c) : proper D c :=
  PivotPhase.sound L P G

theorem complete (L : Local D) (P : pins D c) (fit : proper D c) :
    ∃ d, fixed D c d ∧ signed D d :=
  PivotPhase.complete L P fit

theorem triple (a b c : Bool) (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c) : False :=
  PivotPhase.triple a b c ab bc ac

theorem small (A : samples D) (x y z : X) (sx : D.shared x) (sy : D.shared y)
    (sz : D.shared z) (xy : x ≠ y) (yz : y ≠ z) (xz : x ≠ z) : False :=
  PivotPhase.small A x y z sx sy sz xy yz xz

theorem bound (A : samples D) (kept : ∀ x, D.next x → D.shared x) : Local D :=
  PivotPhase.bound A kept

theorem reduction {J : Type*} (F : J → Petal X R)
    (A : ∀ j, samples (F j)) (kept : ∀ j x, (F j).next x → (F j).shared x)
    (link : ∀ j k x, j ≠ k → (F j).shared x →
      (F k).shared x ∨ live (F k) x → live (F j) x) :
    (∃ c, ∀ j, pins (F j) c ∧ safe (F j) c) ↔
    (∃ d, ∀ j, pins (F j) d ∧ signed (F j) d) :=
  PivotPhase.reduction F A kept link

theorem edge (a b : Bool) : a ≠ b ↔ ∃ t : Bool, t = a ∧ t ≠ b :=
  PivotPhase.edge a b

theorem gate (a : Bool) (Q : R → Prop) (bits : R → Bool) :
    (∀ r, Q r → a ≠ bits r) ↔ (∃ t : Bool, a ≠ t ∧ ∀ r, Q r → t = bits r) :=
  PivotPhase.gate a Q bits

theorem toggle (a b c d e : Bool) (h : (a ^^ b) = e) :
    ((c ^^ d) = e) ↔ (a ^^ c) = (b ^^ d) :=
  PivotPhase.toggle a b c d e h

theorem separator (E : V → V → Bool → Prop) (Y K : V → Prop)
    (base guess : V → Bool) (symm : ∀ u v e, E u v e → E v u e)
    (old : consistent E (fun u => ¬Y u) base)
    (trial : consistent E (fun u => K u ∧ Y u) guess) :
    (∃ c, consistent E K c ∧ ∀ u, K u → Y u → c u = guess u) ↔
    (∃ side, separates E (fun u => K u ∧ ¬Y u) side ∧
      ∀ u v e, K u → Y u → K v → ¬Y v → E u v e →
        side v = (base v ^^ (guess u ^^ e))) :=
  PivotPhase.separator E Y K base guess symm old trial

theorem branch (fit : Finset V → Prop) (hered : ∀ S T, S ⊆ T → fit T → fit S)
    (U W : Finset V) (sub : W ⊆ U) (bad : ¬fit W) (k : ℕ) :
    (∃ S ⊆ U, fit S ∧ (U \ S).card ≤ k+1) ↔
    ∃ r ∈ W, ∃ S ⊆ U.erase r, fit S ∧ (U.erase r \ S).card ≤ k :=
  PivotPhase.branch fit hered U W sub bad k

theorem chain (x y z c : X → Bool)
    (xy : ∀ i j, x i ≠ y i → x j ≠ y j → (c i ^^ x i) = (c j ^^ x j))
    (xz : ∀ i j, x i ≠ z i → x j ≠ z j → (c i ^^ x i) = (c j ^^ x j))
    (yz : ∀ i j, y i ≠ z i → y j ≠ z j → (c i ^^ y i) = (c j ^^ y j))
    (i j k : X) (a : x i ≠ y i) (b : x j ≠ y j) (d : y i = z i)
    (e : x j = z j) (h : x k = y k) (ne : x k ≠ z k) : False :=
  PivotPhase.chain x y z c xy xz yz i j k a b d e h ne

theorem span [Fintype X] (x y z : X → Bool)
    (mx : #{i | y i ≠ z i} ≤ #{i | x i ≠ y i})
    (my : #{i | x i ≠ z i} ≤ #{i | x i ≠ y i})
    (c : X → Bool)
    (xy : ∀ i j, x i ≠ y i → x j ≠ y j → (c i ^^ x i) = (c j ^^ x j))
    (xz : ∀ i j, x i ≠ z i → x j ≠ z j → (c i ^^ x i) = (c j ^^ x j))
    (yz : ∀ i j, y i ≠ z i → y j ≠ z j → (c i ^^ y i) = (c j ^^ y j))
    (k : X) (h : x k = y k) : x k = z k :=
  PivotPhase.span x y z mx my c xy xz yz k h

theorem anchor (B : R → X → Bool) (x y : R)
    (bounds : ∀ k, B x k = B y k → ∀ r, B x k = B r k)
    (d : X → Bool)
    (xy : ∀ i j, B x i ≠ B y i → B x j ≠ B y j → (d i ^^ B x i) = (d j ^^ B x j))
    (u v : R) (i j : X) (a : B u i ≠ B v i) (b : B u j ≠ B v j)
    (covers : ∃ p q, (∀ r, B r i ≠ p ∨ B r j ≠ q)) :
    (d i ^^ B u i) = (d j ^^ B u j) :=
  PivotPhase.anchor B x y bounds d xy u v i j a b covers

theorem phase (p q : Bool) (xs ys : R → Bool) :
    (∃ a b, ¬diagonal p q a b ∧ ∀ r, xs r ≠ a ∨ ys r ≠ b) ↔
    ∀ r s, xs r ≠ xs s → ys r ≠ ys s → (p ^^ xs r) = (q ^^ ys r) :=
  PivotPhase.phase p q xs ys

end PivotPhaseChallenge
