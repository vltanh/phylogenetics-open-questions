module

public import GallCoverage.Critical
public import GallCoverage.Orbits
public import GallCoverage.Alignment

set_option autoImplicit false

@[expose] public section

namespace GallCoverageProof

open GallCoverageDraft Finset

lemma moving_charge (l : List Fan) :
    mass l Fan.units + 2 * mass l Fan.links + 2 * mass l Fan.turn ≤ mass l Fan.size := by
  induction l with
  | nil => simp [mass]
  | cons f l ih =>
    have pos := f.pos
    have localCharge : f.units + 2*f.links + 2*f.turn ≤ f.size := by
      cases e : f.paired <;>
        simp [Fan.units,Fan.links,Fan.turn,e] <;> split_ifs <;> omega
    simp only [mass,List.map_cons,List.sum_cons] at ih ⊢
    omega

/-- `lem:motion` -/
theorem motion_budget {G V : Type*} (D : BinaryAction G V) (k a : ℕ)
    (o : OrbitData D k a) (gap : 2 ≤ k-a) :
    mass o.splits Fan.sources + mass o.joins Fan.turn ≤ k-a := by
  have c := moving_charge o.joins
  have m := o.charge
  have f := o.fixed
  rcases channel_count _ _ _ o.paths with count|⟨e,b,r⟩ <;> omega

/-- `lem:motion` -/
theorem motion_trace {G S : Type*} [Group G] [Fintype G] [MulAction G S]
    (e d : ℕ) (m : Motion G S e d) (x : S) (orbit : doubleOrbit G x) :
    ∃ i, sameStabilizer G x (m.source i) := by
  induction x using WellFounded.induction (measure m.depth).wf with
  | h x ih =>
    rcases m.trace x orbit with found|⟨y,rise,oy,same⟩
    · exact found
    obtain ⟨i,eq⟩ := ih y rise oy
    exact ⟨i,fun g => (same g).trans (eq g)⟩

/-- `thm:tight` -/
theorem extra_alignment {X S G V : Type*} [Group G] [Fintype G] [MulAction G S]
    (D : BinaryAction G V) (k a : ℕ) (o : OrbitData D k a)
    (f t : X → S) (M : Finset X) (size : M.card = k-a+1) (gap : a < k)
    (fits : properFits G f t M)
    (m : Motion G S (mass o.splits Fan.sources) (mass o.joins Fan.turn))
    (wings : k-a = 1 → (∀ x ∈ M, doubleOrbit G (f x)) → wingTest G M f t) :
    ∃ g : G, aligns f t M g := by
  classical
  have bound : Fintype.card G ≤ 2^(k-a) := by
    rcases generator_symmetry D k a o with h|⟨eq,_⟩
    · exact h
    omega
  by_contra bad
  have two (x) (hx : x ∈ M) : doubleOrbit G (f x) := by
    apply critical_orbit f t M (k-a-1) (by omega) _ fits bad x hx
    rwa [show k-a-1+1 = k-a by omega]
  by_cases one : k-a = 1
  · apply bad
    apply align_wings M f t (wings one two)
    intro x hx
    have sub : ({x} : Finset X) ⊂ M := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨singleton_subset_iff.mpr hx,fun e => ?_⟩
      rw [←e,card_singleton] at size
      omega
    obtain ⟨g,hg⟩ := fits _ sub
    exact ⟨g,hg _ (mem_singleton_self _)⟩
  have upper := motion_budget D k a o (by omega)
  have trace (x : M) := motion_trace _ _ m _ (two _ x.property)
  choose tag tagEq using trace
  have inj : Function.Injective tag := by
    intro x y eq
    apply Subtype.ext
    by_contra ne
    apply distinct_stabilizers f t M (by omega) fits bad _ _ x.property y.property ne
    intro g
    rw [tagEq x g,tagEq y g,eq]
  have count := Fintype.card_le_of_injective tag inj
  rw [Fintype.card_coe,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin] at count
  omega

end GallCoverageProof
