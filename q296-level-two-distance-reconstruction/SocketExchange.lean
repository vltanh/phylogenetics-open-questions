module
public import Connector
@[expose] public section

namespace LevelTwo
open NetworkDistances

variable {X V W : Type*}

/-- A marked graph carrying certified extrema of actual vertex-simple paths. -/
structure Gadget (X V : Type*) where
  graph : SimpleGraph V
  connected : graph.Preconnected
  tip : X → V
  socket : V
  inner : End → X → X → ℕ
  arm : End → X → ℕ
  inner_spec : ∀ d x y, Extreme d (spectrum graph (tip x) (tip y)) (inner d x y)
  arm_spec : ∀ d x, Extreme d (spectrum graph (tip x) socket) (arm d x)

def doubled (P : Gadget X V) (Q : Gadget X W) :=
  bridge P.graph Q.graph P.socket Q.socket

def doubledTips (P : Gadget X V) (Q : Gadget X W) := pairLabels P.tip Q.tip

def joinedEntry (P : Gadget X V) (Q : Gadget X W) (d : End) : X ⊕ X → X ⊕ X → ℕ
  | .inl x,.inl y => P.inner d x y
  | .inr x,.inr y => Q.inner d x y
  | .inl x,.inr y => P.arm d x + 1 + Q.arm d y
  | .inr x,.inl y => P.arm d y + 1 + Q.arm d x

/-- Every matrix entry used by the exchange is a path extremum of the
literal graph obtained by inserting a bridge. -/
theorem joinedEntry_spec (P : Gadget X V) (Q : Gadget X W) (d : End) (i j : X ⊕ X) :
    Extreme d (spectrum (doubled P Q) (doubledTips P Q i) (doubledTips P Q j))
      (joinedEntry P Q d i j) := by
  have cross (x y : X) :
      Extreme d (spectrum (doubled P Q) (.inl (P.tip x)) (.inr (Q.tip y)))
        (P.arm d x + 1 + Q.arm d y) := by
    rw [doubled,spectrum_bridge,spectrum_comm Q.graph Q.socket]
    exact extreme_series (P.arm_spec d _) (Q.arm_spec d _)
  cases i with
  | inl x =>
    cases j with
    | inl y =>
      change Extreme d (spectrum (bridge _ _ _ _) (.inl _) (.inl _)) _
      rw [spectrum_inside_left]
      exact P.inner_spec d x y
    | inr y => exact cross x y
  | inr x =>
    cases j with
    | inl y =>
      rw [spectrum_comm]
      exact cross y x
    | inr y =>
      change Extreme d (spectrum (bridge _ _ _ _) (.inr _) (.inr _)) _
      rw [spectrum_inside_right]
      exact Q.inner_spec d x y

def FitsTogether (P : Gadget X V) (Q : Gadget X W) : Prop :=
  (∀ d x y, P.inner d x y = Q.inner d x y) ∧
  ∀ d, ∃ a b : ℕ, ∀ x, P.arm d x + a = Q.arm d x + b

theorem swap_entries (P : Gadget X V) (Q : Gadget X W) (fit : FitsTogether P Q)
    (d : End) (i j : X ⊕ X) : joinedEntry P Q d i j = joinedEntry Q P d i j := by
  obtain ⟨a,b,h⟩ := fit.2 d
  cases i with
  | inl x =>
    cases j with
    | inl y => exact fit.1 d x y
    | inr y =>
      have hx := h x
      have hy := h y
      simp only [joinedEntry]
      omega
  | inr x =>
    cases j with
    | inr y => exact (fit.1 d x y).symm
    | inl y =>
      have hx := h x
      have hy := h y
      simp only [joinedEntry]
      omega

/-- Both complete literal graphs have the same extremal-distance predicates. -/
theorem swapped_extrema (P : Gadget X V) (Q : Gadget X W) (fit : FitsTogether P Q)
    (d : End) (i j : X ⊕ X) (k : ℕ) :
    Extreme d (spectrum (doubled P Q) (doubledTips P Q i) (doubledTips P Q j)) k ↔
    Extreme d (spectrum (doubled Q P) (doubledTips Q P i) (doubledTips Q P j)) k := by
  have hp := joinedEntry_spec P Q d i j
  have hq := joinedEntry_spec Q P d i j
  rw [← swap_entries P Q fit d i j] at hq
  exact ⟨fun h => extreme_unique h hp ▸ hq, fun h => extreme_unique h hq ▸ hp⟩

/-- The only external reconstructibility premise is the published injectivity
result on the two doubled graphs. The unique-connector premise is the
source's unique induced split condition restricted to the two-copy split. -/
theorem socket_exchange (P : Gadget X V) (Q : Gadget X W) (a : X)
    (fit : FitsTogether P Q)
    (unique : UniqueConnector (doubled Q P) (doubledTips Q P) (.inl Q.socket) (.inr P.socket))
    (encoded : (∀ d i j k,
        Extreme d (spectrum (doubled P Q) (doubledTips P Q i) (doubledTips P Q j)) k ↔
        Extreme d (spectrum (doubled Q P) (doubledTips Q P i) (doubledTips Q P j)) k) →
      ∃ e : doubled P Q ≃g doubled Q P, ∀ i, e (doubledTips P Q i) = doubledTips Q P i) :
    ∃ f : P.graph ≃g Q.graph, f P.socket = Q.socket ∧ ∀ i, f (P.tip i) = Q.tip i := by
  obtain ⟨e,fixed⟩ := encoded (swapped_extrema P Q fit)
  exact restrict_iso P.connected Q.connected Q.connected P.connected P.socket Q.socket
    Q.socket P.socket P.tip Q.tip Q.tip P.tip a e fixed unique

/-- Subtracting the tip-to-socket arm gives exactly the new entry after
replacing a gadget by its socket at the existing end of the bridge. -/
theorem reduce_entry (P : Gadget X V) (Q : Gadget X W) (x y : X) (d : End) :
    joinedEntry P Q d (.inl x) (.inr y) - P.arm d x = 1 + Q.arm d y := by
  simp [joinedEntry,Nat.add_assoc]

end LevelTwo
