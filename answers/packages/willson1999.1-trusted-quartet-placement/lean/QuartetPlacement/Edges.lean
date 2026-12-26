module
public import QuartetPlacement.Defs
public section
namespace QuartetPlacement

theorem site_valid (T : Tree) (p : Addr) (h : site T p) : valid T p := by
  induction p generalizing T with
  | nil => trivial
  | cons b bs ih =>
    cases T with
    | leaf => exact False.elim h
    | fork l r => exact ih _ h

theorem site_child (T : Tree) (p : Addr) (b : Bool) :
    site T p ↔ valid T (p++[b]) := by
  induction p generalizing T with
  | nil => cases T <;> simp [site,valid]
  | cons c cs ih =>
    cases T with
    | leaf => simp [site,valid]
    | fork l r => exact ih _

theorem prefix_valid (p s : Addr) (T : Tree) (h : valid T (p++s)) : valid T p := by
  induction p generalizing T with
  | nil => trivial
  | cons b bs ih =>
    cases T with
    | leaf => exact False.elim h
    | fork l r => exact ih _ h

theorem site_of_extension (p s : Addr) (b : Bool) (T : Tree)
    (h : valid T (p++b::s)) : site T p := by
  apply (site_child T p b).2
  apply prefix_valid _ s
  simpa using h

theorem reply_prefix (q s : Addr) : reply q (q++s) = s.head? := by
  induction q with
  | nil => rfl
  | cons b bs ih => simpa [reply] using ih

theorem reply_self (q : Addr) : reply q q = none := by simpa using reply_prefix q []

theorem reply_selects (q f : Addr) (b : Bool) :
    reply q f = some b ↔ ∃ s, f = q ++ b::s := by
  induction q generalizing f with
  | nil => cases f <;> simp [reply]
  | cons a q ih =>
    cases f with
    | nil => simp [reply]
    | cons c f =>
      by_cases h : a=c
      · subst c; simpa [reply] using ih f
      · simp [reply,h,Ne.symm h]

/-- Theorem 1. Two incident candidate edges are distinguished by exactly the
quartets whose three old leaves have this common branch vertex. -/
theorem adjacent_detect (q p : Addr) (b : Bool) :
    reply q p ≠ reply q (p++[b]) ↔ q=p := by
  induction p generalizing q with
  | nil =>
    cases q with
    | nil => simp [reply]
    | cons c q => cases q <;> by_cases h : c=b <;> simp [reply,h]
  | cons a p ih =>
    cases q with
    | nil => simp [reply]
    | cons c q =>
      by_cases h : c=a
      · subst c; simpa [reply] using ih q
      · simp [reply,h]

end QuartetPlacement
