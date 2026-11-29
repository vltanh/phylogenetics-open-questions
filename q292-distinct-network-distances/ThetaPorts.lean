module
public import BridgePaths

@[expose] public section
namespace NetworkDistances
open Finset
variable {V : Type*} [DecidableEq V]

/-- Depth-limited enumeration with a set of vertices still available after the start. -/
def lengths (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ → Finset V → V → V → Finset ℕ
  | 0,_,s,t => if s=t then {0} else ∅
  | d+1,A,s,t => (if s=t then {0} else ∅) ∪
      (((A.erase s).filter (fun x=>G.Adj s x)).biUnion fun x => (lengths G d (A.erase s) x t).image Nat.succ)

theorem lengths_iff (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (A : Finset V) (s t : V) (k : ℕ) :
    k∈lengths G d A s t ↔ ∃ l, Route G s l t ∧ l.length=k ∧ k≤d ∧ ∀ z∈l,z∈A := by
  induction d generalizing A s k with
  | zero =>
    constructor
    · intro h; by_cases eq:s=t
      · simp [lengths,eq] at h; subst s; subst k; exact ⟨[],.nil _,rfl,le_rfl,by simp⟩
      · simp [lengths,eq] at h
    · rintro ⟨l,r,len,sz,_⟩
      have z : k=0 := by omega
      have nil : l=[] := List.length_eq_zero_iff.mp (by omega)
      subst l; cases r; simp [lengths,z]
  | succ d ih =>
    constructor
    · intro h; rcases mem_union.mp h with z|add
      · by_cases eq:s=t
        · simp [eq] at z;subst s;subst k;exact ⟨[],.nil _,rfl,by omega,by simp⟩
        · simp [eq] at z
      · obtain ⟨x,hx,hk⟩ := mem_biUnion.mp add
        obtain ⟨⟨ne,xa⟩,edge⟩ := (show (x≠s ∧ x∈A) ∧ G.Adj s x from by simpa using hx)
        obtain ⟨j,mj,rfl⟩ := mem_image.mp hk
        obtain ⟨l,r,sz,le,allowed⟩ := (ih _ _ _).mp mj
        have fresh : s∉x::l := by
          intro h; rcases List.mem_cons.mp h with eq|here
          · exact ne eq.symm
          · exact (mem_erase.mp (allowed s here)).1 rfl
        refine ⟨x::l,.step edge r fresh,by simp [sz],by omega,?_⟩
        intro z hz; rcases List.mem_cons.mp hz with rfl|m
        · exact xa
        · exact (mem_erase.mp (allowed z m)).2
    · rintro ⟨l,r,rfl,le,allowed⟩
      cases r with
      | nil => simp [lengths]
      | @step s x t l edge r fresh =>
        have f : s≠x ∧ s∉l := by simpa only [List.mem_cons,not_or] using fresh
        have h : x∈A := allowed x (by simp)
        apply mem_union_right _
        refine mem_biUnion.mpr ⟨x,mem_filter.mpr ⟨mem_erase.mpr ⟨f.1.symm,h⟩,edge⟩,mem_image.mpr ⟨l.length,?_,rfl⟩⟩
        apply (ih _ _ _).mpr
        refine ⟨l,r,rfl,by simpa using le,?_⟩
        intro z hz
        exact mem_erase.mpr ⟨fun eq => f.2 (eq ▸ hz),allowed z (List.mem_cons_of_mem _ hz)⟩

theorem enumerate_spectrum [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (s t : V) :
    spectrum G s t = (↑(lengths G (Fintype.card V-1) univ s t):Set ℕ) := by
  ext k
  change (∃ l, Route G s l t ∧ l.length=k) ↔ k∈lengths G _ _ _ _
  rw [lengths_iff]
  constructor
  · rintro ⟨l,r,rfl⟩
    have := r.nodup.length_le_card
    simp only [List.length_cons] at this
    exact ⟨l,r,rfl,by omega,by simp⟩
  · rintro ⟨l,r,sz,_,_⟩; exact ⟨l,r,sz⟩

inductive Shape where | balanced | leftBud | budRight | leftRight
deriving DecidableEq, Fintype, Repr
inductive Port where | left | bud | right
deriving DecidableEq, Fintype, Repr

def portID : Port → Fin 5 | .left => 2 | .bud => 3 | .right => 4
def strands (a b c : Fin 5) : List (Fin 5 × Fin 5) :=
  [(0,1),(0,c),(c,1),(0,a),(a,b),(b,1)]

def edges : Shape → List (Fin 5 × Fin 5)
  | .balanced => [(0,2),(0,3),(0,4),(1,2),(1,3),(1,4)]
  | .leftBud => strands 2 3 4
  | .budRight => strands 3 4 2
  | .leftRight => strands 2 4 3

def localGraph (c : Shape) : SimpleGraph (Fin 5) where
  Adj a b := a≠b ∧ ((a,b)∈edges c ∨ (b,a)∈edges c)
  symm.symm _ _ h := ⟨h.1.symm,h.2.symm⟩
  loopless.irrefl _ h := h.1 rfl

instance (c : Shape) : DecidableRel (localGraph c).Adj :=
  fun a b => inferInstanceAs (Decidable (a≠b ∧ ((a,b)∈edges c ∨ (b,a)∈edges c)))

def price (d : End) (c : Shape) (a b : Port) : ℕ :=
  if a=b then 0 else if d=.high then 4 else if (portID a,portID b)∈edges c ∨ (portID b,portID a)∈edges c then 1 else 2

def localSupport (c : Shape) (a b : Port) := lengths (localGraph c) 4 univ (portID a) (portID b)

private theorem ledger : ∀ (c:Shape) (a b:Port),
    price .low c a b ∈ localSupport c a b ∧ price .high c a b ∈ localSupport c a b ∧
    ∀ j ∈ localSupport c a b, price .low c a b≤j ∧ j≤price .high c a b := by decide +kernel

theorem ports (d : End) (c : Shape) (a b : Port) :
    Extreme d (spectrum (localGraph c) (portID a) (portID b)) (price d c a b) := by
  rw [enumerate_spectrum]
  change Extreme d (↑(localSupport c a b):Set ℕ) _
  obtain ⟨lo,hi,bounds⟩ := ledger c a b
  cases d with
  | low => exact ⟨lo,fun j h=>(bounds j h).1⟩
  | high => exact ⟨hi,fun j h=>(bounds j h).2⟩

/-- The pair of ports separated by a single edge identifies the asymmetric configurations. -/
theorem local_decode (c e : Shape)
    (first : price .low c .left .bud = price .low e .left .bud)
    (other : price .low c .bud .right + price .low e .left .right =
             price .low e .bud .right + price .low c .left .right) : c=e := by
  have finite : ∀ c e : Shape, price .low c .left .bud = price .low e .left .bud →
    price .low c .bud .right + price .low e .left .right =
    price .low e .bud .right + price .low c .left .right → c=e := by decide +kernel
  exact finite c e first other

end NetworkDistances
