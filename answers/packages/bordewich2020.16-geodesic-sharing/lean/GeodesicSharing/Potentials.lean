module
public import GeodesicSharing.Names
@[expose] public noncomputable section
namespace GeodesicSharing
open scoped NNReal ENNReal Classical
open Finset

variable {x y z u v : V} {a b : ℝ≥0} {X : Finset V} {d : Dist} {E : Finset Pair}
  {G : Network} {f : V → Point}

def Close (p q : Point) (a : ℝ≥0) :=
  ∀ i, p i ≤ q i + a ∧ q i ≤ p i + a

theorem Close.symm {p q : Point} (h : Close p q a) : Close q p a := fun _ => (h _).symm

theorem Close.zero {p q : Point} (h : Close p q 0) : p = q := by
  funext i
  simpa using le_antisymm (show p i ≤ q i from by simpa using (h i).1)
    (show q i ≤ p i from by simpa using (h i).2)

theorem Close.add {p q r : Point} (h : Close p q a) (k : Close q r b) :
    Close p r (a+b) := by
  intro i
  constructor
  · exact (h i).1.trans ((add_le_add_left (k i).1 a).trans_eq (by ac_rfl))
  exact (k i).2.trans ((add_le_add_left (h i).2 b).trans_eq (by ac_rfl))

def Fits (f : V → Point) (G : Network) := ∀ e ∈ G, Close (f e.1) (f e.2.1) e.2.2

theorem Fits.walk (h : Fits f G) (p : WalkLen G x y a) : Close (f x) (f y) a := by
  induction p with
  | nil => intro i;simp
  | step m _ ih =>
    rcases m with k|k
    · exact (h _ k).add ih
    exact (h _ k).symm.add ih

theorem Fits.lower (h : Fits f G) (hd : validMetric X d) (j : y ∈ X)
    (i : f x = place X d x) (k : f y = place X d y) : ↑(d x y) ≤ distIn G x y := by
  apply le_dist_iff.mpr
  intro a p
  simpa only [i,k,place,ite_eq_left j,hd.diag j,zero_add] using (h.walk p y).1

theorem validMetric.fits (h : validMetric X d) (i : x ∈ X) (j : y ∈ X) :
    Close (place X d x) (place X d y) (d x y) := by
  intro z
  by_cases k : z ∈ X
  · rw [place,place,ite_eq_left k,ite_eq_left k]
    exact ⟨(h.tri i j k).trans_eq (add_comm ..),
      (h.tri j i k).trans_eq (by rw [h.sym j i,add_comm])⟩
  simp [place,k]

def diam (X : Finset V) (d : Dist) := X.sup fun x => X.sup (d x)

def values (X : Finset V) (d : Dist) (E : Finset Pair) (G : Network) (v z : V) : Set ℝ≥0 :=
  insert 0 {s | ∃ x ∈ terminals E, ∃ a, WalkLen G v x a ∧ s = place X d x z - a}

def potential (X : Finset V) (d : Dist) (E : Finset Pair) (G : Network) (v : V) : Point :=
  fun z => sSup (values X d E G v z)

theorem potential_le {b : ℝ≥0}
    (h : ∀ x ∈ terminals E, ∀ a, WalkLen G v x a → place X d x z ≤ b + a) :
    potential X d E G v z ≤ b := by
  refine csSup_le (s := values X d E G v z) ⟨0,Set.mem_insert _ _⟩ ?_
  rintro _ (rfl|⟨x,i,a,p,rfl⟩)
  · exact bot_le
  exact tsub_le_iff_right.mpr (h x i a p)

theorem place_le (s : E ⊆ pairs X) (i : x ∈ terminals E) :
    place X d x z ≤ diam X d := by
  unfold place diam
  split
  next m => exact (le_sup (f := d x) m).trans (le_sup (f := fun x => X.sup (d x)) (terminals_sub s i))
  exact bot_le

theorem potential_bound (s : E ⊆ pairs X) :
    potential X d E G v z ≤ diam X d :=
  potential_le fun _ i _ _ => (place_le s i).trans le_self_add

theorem le_potential (s : E ⊆ pairs X) (i : x ∈ terminals E)
    (p : WalkLen G v x a) : place X d x z ≤ potential X d E G v z + a := by
  apply tsub_le_iff_right.mp
  apply le_csSup _ (show _ ∈ values X d E G v z from .inr ⟨x,i,a,p,rfl⟩)
  refine ⟨diam X d,?_⟩
  rintro _ (rfl|⟨u,j,b,q,rfl⟩)
  · exact bot_le
  exact (tsub_le_self ..).trans (place_le s j)

theorem potential_walk (s : E ⊆ pairs X) (p : WalkLen G v u a) :
    potential X d E G v z ≤ potential X d E G u z + a := by
  apply potential_le
  intro x i b q
  rw [add_assoc]
  exact le_potential s i (p.rev.add q)

theorem potential_fits (s : E ⊆ pairs X) : Fits (potential X d E G) G := by
  rintro ⟨u,v,a⟩ m z
  have p : WalkLen G u v a := .single (.inl m)
  exact ⟨potential_walk s p,potential_walk s p.rev⟩

theorem potential_eq (h : validMetric X d) (s : E ⊆ pairs X)
    (r : realizes d E G) (i : x ∈ terminals E) : potential X d E G x = place X d x := by
  funext z
  refine le_antisymm (potential_le ?_) (by simpa using
    (le_potential (G := G) (d := d) (z := z) s i (.nil x)))
  intro y j a p
  exact ((h.fits (terminals_sub s i) (terminals_sub s j) z).2).trans
    (add_le_add_right (le_dist_iff.mp (r.2.1 _ i _ j) a p) _)

end GeodesicSharing
