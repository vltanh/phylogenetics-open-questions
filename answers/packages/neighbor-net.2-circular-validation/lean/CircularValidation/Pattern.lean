module

public import CircularValidation.Contrast
public import CircularValidation.Basis

set_option autoImplicit false

@[expose] public section

namespace CircularValidation
noncomputable section
open Finset
open scoped Classical

variable {n : ℕ} {d o f : Distance n} {p q u v : Chord n} {x y a b c e : Fin n}
  {ε η : ℝ} {t : Quartet n} {w z : Chord n → ℝ}


def ll (t : Quartet n) (p : Chord n) := side (inside p) t.a t.b t.c t.e
def mm (t : Quartet n) (p : Chord n) := side (inside p) t.a t.c t.b t.e
def rr (t : Quartet n) (p : Chord n) := side (inside p) t.a t.e t.b t.c

def alternate (a b c e : Fin n) : Prop :=
  (min a.val b.val ≤ min c.val e.val ∧ min c.val e.val ≤ max a.val b.val ∧ max a.val b.val ≤ max c.val e.val) ∨
  (min c.val e.val ≤ min a.val b.val ∧ min a.val b.val ≤ max c.val e.val ∧ max c.val e.val ≤ max a.val b.val)

lemma no_side (l : alternate a b c e) (p : Chord n) :
    ¬ side (inside p) a b c e := by
  unfold alternate at l
  unfold side inside
  omega

lemma some_alt (a b c e : Fin n) :
    alternate a b c e ∨ alternate a c b e ∨ alternate a e b c := by
  unfold alternate
  omega

lemma has_cross (h : side (inside p) a b c e) (k : side (inside q) a c b e) :
    crossing p q := by
  unfold side inside at *
  unfold crossing
  omega

lemma rr_swap (k : rr t q) : side (inside q) t.a t.e t.c t.b := by
  unfold rr side at *
  tauto

lemma witness_pattern (d : p.1 < q.1) (a : q.1 < p.2) (b : p.2 < q.2) :
    let r : Quartet n := ⟨after p.1,after q.1,after p.2,after q.2⟩
    r.distinct ∧ ll r p ∧ rr r q ∧ alternate r.a r.c r.b r.e := by
  have h := after_spec p.1
  have k := after_spec p.2
  have u := after_spec q.1
  have v := after_spec q.2
  dsimp
  refine ⟨?_,?_,?_,?_⟩
  · simp [Quartet.distinct];omega
  · unfold ll side inside; dsimp; omega
  · unfold rr side inside; dsimp; omega
  · unfold alternate; omega

lemma boundary_pattern (hp : p ∈ chords n) :
    let t : Quartet n := ⟨after p.1,p.2,after p.2,p.1⟩
    ll t p ∧ alternate t.a t.c t.b t.e := by
  have i := chord_iff.mp hp
  have a := after_spec p.1
  have b := after_spec p.2
  dsimp
  constructor
  · unfold ll side inside; dsimp; omega
  · unfold alternate; omega

end
end CircularValidation
