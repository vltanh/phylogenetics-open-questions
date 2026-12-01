module
public import PortNeighbors
public import SplitTransfer
public import SerialDiamonds

@[expose] public section
namespace Macaron
open NetworkDistances LevelTwo.SerialDiamonds

/-- Insert a chain of diamonds before a designated vertex of an arbitrary graph. -/
def Tower (W : Type*) : ℕ → Type _ | 0 => W | n+1 => Fin 4 ⊕ Tower W n
def tower {W : Type*} (H : SimpleGraph W) (v : W) : (n : ℕ) → SimpleGraph (Tower W n)
  | 0 => H
  | n+1 => bridge diamond (tower H v n) 1 (match n with | 0 => v | _+1 => Sum.inl 0)

def entrance {W : Type*} (v : W) : (n : ℕ) → Tower W n | 0 => v | _+1 => Sum.inl 0
def embed {W : Type*} (w : W) : (n : ℕ) → Tower W n | 0 => w | n+1 => Sum.inr (embed w n)

theorem tower_extreme {W : Type*} (H : SimpleGraph W) (v w : W) (n : ℕ) (d : End)
    (k : ℕ) (h : Extreme d (spectrum H v w) k) :
    Extreme d (spectrum (tower H v n) (entrance v n) (embed w n)) ((span d+1)*n+k) := by
  induction n with
  | zero =>
    change Extreme d (spectrum H v w) ((span d+1)*0+k)
    simpa only [Nat.mul_zero,Nat.zero_add] using h
  | succ n ih =>
    change Extreme d (spectrum (bridge diamond (tower H v n) 1 (entrance v n))
      (.inl 0) (.inr (embed w n))) _
    rw [spectrum_bridge]
    convert extreme_series (diamond_extreme d) ih using 1; ring

theorem extended_bridge {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    (x u : V) (v y : W) (n : ℕ) (d : End) {a b : ℕ}
    (one : Extreme d (spectrum G x u) a) (two : Extreme d (spectrum H v y) b) :
    Extreme d (spectrum (bridge G (tower H v n) u (entrance v n)) (.inl x) (.inr (embed y n)))
      (a+1+(span d+1)*n+b) := by
  rw [spectrum_bridge]
  convert extreme_series one (tower_extreme H v y n d b two) using 1; omega

theorem exterior_unchanged {W : Type*} (H : SimpleGraph W) (v x y : W) (n : ℕ) :
    spectrum (tower H v n) (embed x n) (embed y n) = spectrum H x y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change spectrum (bridge _ (tower H v n) _ _) (.inr (embed x n)) (.inr (embed y n)) = _
    rw [spectrum_inside_right,ih]

inductive Reading where
  | single (distance : ℤ)
  | pendant (twice : ℤ)
  | internal (first second cross : ℤ)

def Reading.count : Reading → ℤ
  | .single d => (d-1)/3
  | .pendant d => pendantCount d
  | .internal l r x => internalCount l r x

/-- Local distance identities delivered by the port charts and literal bridges. -/
inductive Consistent (t : ℤ) : Reading → Prop where
  | single : Consistent t (.single (1+3*t))
  | pendant (l : ℤ) (h : 0 ≤ l ∧ l ≤ 3) : Consistent t (.pendant (2*(1+3*t)+l))
  | internal (a b l r : ℤ) (hl : 0 ≤ l ∧ l ≤ 3) (hr : 0 ≤ r ∧ r ≤ 3) :
      Consistent t (.internal (2*(a+1+3*t)+l) (2*(b+1+3*t)+r) (a+1+3*t+b))

theorem every_count {t : ℤ} {q : Reading} (h : Consistent t q) : q.count=t := by
  cases h with
  | single => simp [Reading.count]
  | pendant l hl => exact pendant_count hl
  | internal a b l r hl hr => exact internal_count hl hr

variable {K E X : Type*} [Fintype E]

/-- The difference between the expanded and suppressed matrices, per bridge split. -/
def correction (separates : E → X → X → Bool) (t : E → ℤ) (x y : X) :=
  ∑ e, if separates e x y then 3*t e else 0

def expanded (base : K → X → X → ℤ) (separates : E → X → X → Bool)
    (p : K × (E → ℤ)) (x y : X) := base p.1 x y + correction separates p.2 x y

/-- After the common bridge tree is identified, equality of expanded distances
is exactly equality of both the suppressed matrices and the entire count vector. -/
theorem equal_iff_suppressed (base : K → X → X → ℤ) (separates : E → X → X → Bool)
    (readings : (X → X → ℤ) → E → Reading) (p q : K × (E → ℤ))
    (hp : ∀ e, Consistent (p.2 e) (readings (expanded base separates p) e))
    (hq : ∀ e, Consistent (q.2 e) (readings (expanded base separates q) e)) :
    expanded base separates p = expanded base separates q ↔ p.2=q.2 ∧ base p.1=base q.1 := by
  refine ⟨fun eq=>?_,?_⟩
  · have counts : p.2=q.2 := by
      funext e; have h := every_count (hp e); rw [eq] at h
      exact h.symm.trans (every_count (hq e))
    refine ⟨counts,?_⟩;funext x y
    have h := congrFun (congrFun eq x) y
    simp only [expanded,counts,add_left_inj] at h
    exact h
  · rintro ⟨c,b⟩; funext x y; simp only [expanded,c,b]

/-- The fibre of the distance map over a fixed expanded network is in bijection
with the full distance fibre of its suppressed network on the same skeleton. -/
noncomputable def fibre_equiv (base : K → X → X → ℤ) (separates : E → X → X → Bool)
    (readings : (X → X → ℤ) → E → Reading)
    (cert : ∀ (p : K × (E → ℕ)) e, Consistent (p.2 e : ℤ)
      (readings (expanded base separates (p.1,fun i => (p.2 i : ℤ))) e))
    (k : K) (t : E → ℕ) :
    {p : K × (E → ℕ) // expanded base separates (p.1,fun i => (p.2 i : ℤ)) =
       expanded base separates (k,fun i => (t i : ℤ))} ≃ {j : K // base j=base k} where
  toFun p := ⟨p.1.1,((equal_iff_suppressed base separates readings _ _ (cert p.1) (cert (k,t))).mp p.2).2⟩
  invFun j := ⟨(j.1,t),by funext x y; simp only [expanded,j.2]⟩
  left_inv p := by
    apply Subtype.ext
    change (p.val.1,t) = p.val
    refine Prod.ext rfl ?_
    change t = p.val.2
    funext e
    have counts := ((equal_iff_suppressed base separates readings _ _ (cert p.1) (cert (k,t))).mp p.2).1
    have h := congrFun counts e
    change ((p.val.2 e : ℕ) : ℤ) = ((t e : ℕ) : ℤ) at h
    exact_mod_cast h.symm
  right_inv _ := rfl

/-- The reduced alt-path characterization lifts to all nonnegative decorations
on the common skeleton. K indexes reduced labelled isomorphism classes. -/
theorem suppression_conjecture (base : K → X → X → ℤ) (separates : E → X → X → Bool)
    (readings : (X → X → ℤ) → E → Reading)
    (cert : ∀ (p : K × (E → ℕ)) e, Consistent (p.2 e : ℤ)
      (readings (expanded base separates (p.1,fun i => (p.2 i : ℤ))) e))
    (hasAlt : K → Prop) (k : K) (t : E → ℕ)
    (reduced : (∀ j, base j = base k → j=k) ↔ ¬ hasAlt k) :
    (∀ p : K × (E → ℕ), expanded base separates (p.1,fun i => (p.2 i : ℤ)) =
      expanded base separates (k,fun i => (t i : ℤ)) → p=(k,t)) ↔ ¬ hasAlt k := by
  rw [← reduced]
  constructor
  · intro unique j eq
    have h := unique (j,t) (by funext x y; simp only [expanded,eq])
    exact congrArg Prod.fst h
  · intro unique p eq
    obtain ⟨counts,cores⟩ :=
      (equal_iff_suppressed base separates readings _ _ (cert p) (cert (k,t))).mp eq
    refine Prod.ext (unique p.1 cores) ?_
    funext e
    have h := congrFun counts e
    change ((p.2 e : ℕ) : ℤ) = ((t e : ℕ) : ℤ) at h
    exact_mod_cast h

end Macaron
