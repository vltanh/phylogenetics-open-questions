module
public import Mathlib

@[expose] public section
namespace WeightedSunlet

structure Triple where
  total : ℝ
  least : ℝ

def triple (x y z : ℝ) : Triple := ⟨x+y+z,min x (min y z)⟩
def fits (t : Triple) (C : ℝ) := C=t.total ∨ C=t.total-2*t.least
def delta (C a : ℝ) := |C-2*a|
def gapTriple (C a b c : ℝ) := triple (delta C a) (delta C b) (delta C c)

theorem triple_fits {a b c C : ℝ} (ha : 0<a) (hb : 0<b) (hc : 0<c) (sum : C=a+b+c) :
    fits (gapTriple C a b c) C := by
  unfold fits gapTriple triple delta
  simp only
  rw [abs_eq_max_neg,abs_eq_max_neg,abs_eq_max_neg]
  simp only [max_def,min_def]
  split_ifs <;> first | left; linarith | right; linarith

theorem delta_complement (C a b : ℝ) (h : C = a+b) : delta C a = delta C b := by
  unfold delta
  rw [show C-2*a = -(C-2*b) by linarith,abs_neg]

theorem unequal_candidates {t : Triple} {C K : ℝ} (nonneg : 0 ≤ t.least) (small : C < K)
    (one : fits t C) (two : fits t K) : K=t.total := by
  rcases one with h|h <;> rcases two with k|k <;> linarith

/-- Entries correspond to the four triples of a four-taxon sample in cyclic order.
A triple merging two consecutive arcs has the same contrast for an arc and its complement. -/
def profiles (C a b c d : ℝ) : Fin 4 → Triple := ![
  gapTriple C a b (c+d),gapTriple C b c (d+a),gapTriple C c d (a+b),gapTriple C d a (b+c)]

theorem profiles_fit (a b c d C : ℝ) (pa : 0<a) (pb : 0<b) (pc : 0<c) (pd : 0<d)
    (total : C=a+b+c+d) (i : Fin 4) : fits (profiles C a b c d i) C := by
  fin_cases i <;> simp [profiles] <;> apply triple_fits <;> linarith

theorem profiles_nonnegative (a b c d C : ℝ) (i : Fin 4) : 0 ≤ (profiles C a b c d i).least := by
  fin_cases i <;> simp [profiles,gapTriple,triple,delta,abs_nonneg]

/-- Equal triple totals force equal opposite gaps, hence an antipodal pair
and a total equal to the physical circumference. This uses no genericity. -/
theorem equal_totals (a b c d C T : ℝ) (pa : 0<a) (pb : 0<b) (pc : 0<c) (pd : 0<d)
    (total : C=a+b+c+d) (scores : ∀ i, (profiles C a b c d i).total = T) : C=T := by
  have e0 := scores 0; have e1 := scores 1; have e2 := scores 2; have e3 := scores 3
  change delta C a+delta C b+delta C (c+d)=T at e0
  change delta C b+delta C c+delta C (d+a)=T at e1
  change delta C c+delta C d+delta C (a+b)=T at e2
  change delta C d+delta C a+delta C (b+c)=T at e3
  have diagonal := delta_complement C (a+b) (c+d) (by linarith)
  have other := delta_complement C (b+c) (d+a) (by linarith)
  have opp1 : delta C a=delta C c := by linarith
  have opp2 : delta C b=delta C d := by linarith
  have ac : a=c := by
    rcases abs_eq_abs.mp opp1 with h|h <;> linarith
  have bd : b=d := by
    rcases abs_eq_abs.mp opp2 with h|h <;> linarith
  have z : C-2*(c+d)=0 := by linarith
  unfold delta at e0
  rw [abs_of_nonneg (by linarith : 0≤C-2*a),abs_of_nonneg (by linarith : 0≤C-2*b),
    z,abs_zero] at e0
  linarith

/-- The order of the four taxa around the circle is unknown. The associated
permutation freely relabels the four observed triples. -/
structure FourRealization (obs : Fin 4 → Triple) (C : ℝ) where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  pa : 0<a
  pb : 0<b
  pc : 0<c
  pd : 0<d
  total : C=a+b+c+d
  perm : Equiv.Perm (Fin 4)
  record : ∀ i, obs (perm i) = profiles C a b c d i

theorem FourRealization.fits_each {obs : Fin 4 → Triple} {C : ℝ} (r : FourRealization obs C)
    (i : Fin 4) : fits (obs i) C := by
  obtain ⟨j,rfl⟩ := r.perm.surjective i
  rw [r.record]
  exact profiles_fit r.a r.b r.c r.d C r.pa r.pb r.pc r.pd r.total j

theorem FourRealization.nonneg {obs : Fin 4 → Triple} {C : ℝ} (r : FourRealization obs C)
    (i : Fin 4) : 0 ≤ (obs i).least := by
  obtain ⟨j,rfl⟩ := r.perm.surjective i
  rw [r.record];exact profiles_nonnegative ..

theorem FourRealization.common {obs : Fin 4 → Triple} {C : ℝ} (r : FourRealization obs C)
    (t : ℝ) (same : ∀ i, (obs i).total=t) : C=t := by
  apply equal_totals r.a r.b r.c r.d C t r.pa r.pb r.pc r.pd r.total
  intro i;rw [←r.record];exact same _

theorem circumference_unique {obs : Fin 4 → Triple} {C K : ℝ}
    (r : FourRealization obs C) (s : FourRealization obs K) : C=K := by
  wlog order : C ≤ K generalizing C K
  · exact (this s r (by linarith)).symm
  by_contra ne
  have lt : C<K := lt_of_le_of_ne order ne
  exact ne (r.common K (fun i => (unequal_candidates (r.nonneg i) lt (r.fits_each i) (s.fits_each i)).symm))

/-- A directly testable specification of the constant from four triples. -/
theorem unique_candidate {obs : Fin 4 → Triple} {C K : ℝ} (r : FourRealization obs C)
    (fitsK : ∀ i, fits (obs i) K)
    (selection : ∀ t, (∀ i, (obs i).total=t) → K=t) : K=C := by
  rcases lt_trichotomy K C with lt|eq|gt
  · have same (i : Fin 4) := (unequal_candidates (r.nonneg i) lt (fitsK i) (r.fits_each i)).symm
    exact selection C same
  · exact eq
  · exact (r.common K (fun i => (unequal_candidates (r.nonneg i) gt (r.fits_each i) (fitsK i)).symm)).symm

end WeightedSunlet
