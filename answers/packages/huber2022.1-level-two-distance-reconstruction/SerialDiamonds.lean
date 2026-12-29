module
public import ThetaPorts
@[expose] public section
namespace LevelTwo.SerialDiamonds
open NetworkDistances

def diamond : SimpleGraph (Fin 4) where
  Adj x y := x ≠ y ∧ ¬ (x=0 ∧ y=1 ∨ x=1 ∧ y=0)
  symm.symm := by rintro _ _ ⟨ne,no⟩; exact ⟨ne.symm,by tauto⟩
  loopless.irrefl := by simp

instance : DecidableRel diamond.Adj := by unfold diamond; infer_instance

theorem diamond_spectrum : spectrum diamond 0 1 = ({2,3} : Set ℕ) := by
  rw [enumerate_spectrum]
  have h : lengths diamond (Fintype.card (Fin 4)-1) Finset.univ 0 1 = {2,3} := by decide
  rw [h]
  simp

def span : End → ℕ | .low => 2 | .high => 3

theorem diamond_extreme (d : End) : Extreme d (spectrum diamond 0 1) (span d) := by
  rw [diamond_spectrum]
  cases d <;> simp [Extreme,span]

def Sites : ℕ → Type | 0 => Unit | n+1 => Fin 4 ⊕ Sites n
def entry : (n : ℕ) → Sites n | 0 => () | _+1 => .inl 0
def terminal : (n : ℕ) → Sites n | 0 => () | n+1 => .inr (terminal n)
def chain : (n : ℕ) → SimpleGraph (Sites n)
  | 0 => ⊥
  | n+1 => bridge diamond (chain n) 1 (entry n)

def graph (n : ℕ) := bridge (⊥ : SimpleGraph Unit) (chain n) () (entry n)

theorem chain_extreme (d : End) (n : ℕ) :
    Extreme d (spectrum (chain n) (entry n) (terminal n)) ((span d + 1)*n) := by
  induction n with
  | zero => simpa [entry,terminal] using extreme_self d (chain 0) (entry 0)
  | succ n ih =>
    change Extreme d (spectrum (bridge diamond (chain n) 1 (entry n)) (.inl 0) (.inr (terminal n))) _
    rw [spectrum_bridge]
    convert extreme_series (diamond_extreme d) ih using 1; ring

theorem literal_extrema (d : End) (n : ℕ) :
    Extreme d (spectrum (graph n) (.inl ()) (.inr (terminal n))) ((span d + 1)*n+1) := by
  rw [graph,spectrum_bridge]
  convert extreme_series (extreme_self d (⊥ : SimpleGraph Unit) ()) (chain_extreme d n) using 1; omega

instance (n : ℕ) : Fintype (Sites n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ n ih => exact inferInstanceAs (Fintype (Fin 4 ⊕ Sites n))

theorem site_count (n : ℕ) : Fintype.card (Sites n) = 4*n+1 := by
  induction n with
  | zero => change Fintype.card Unit = 1; exact Fintype.card_unique
  | succ n ih =>
    change Fintype.card (Fin 4 ⊕ Sites n) = _
    rw [Fintype.card_sum,Fintype.card_fin,ih]
    omega

theorem vertex_count (n : ℕ) : Fintype.card (Unit ⊕ Sites n) = 4*n+2 := by
  rw [Fintype.card_sum,Fintype.card_unique,site_count]
  omega

end LevelTwo.SerialDiamonds
