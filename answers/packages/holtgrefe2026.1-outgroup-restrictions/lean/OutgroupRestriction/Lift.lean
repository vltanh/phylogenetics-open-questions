module

public import OutgroupRestriction.Trace
public import OutgroupRestriction.Graph

set_option autoImplicit false

@[expose] public section

namespace OutgroupRestrictionProof
open OutgroupRestriction Finset

/-- `lem:protected`. There are distinct labels outside a protecting set. -/
theorem two_protected {L V : Type*} [DecidableEq L]
    (S : Finset L) (k : ℕ) (count : V → ℕ) (D : L → Card L V)
    (size : k + 2 ≤ S.card) (hp : ProtectedBy S k count D) :
    ∃ y ∈ S, ∃ z ∈ S, y ≠ z ∧ 0 < count (D y).view ∧ 0 < count (D z).view := by
  obtain ⟨C,hC,hc,p⟩ := hp
  obtain ⟨y,hy,z,hz,yz⟩ := one_lt_card.mp (show 1 < (S \ C).card by
    rw [card_sdiff_of_subset hC]
    omega)
  obtain ⟨ys,yc⟩ := mem_sdiff.mp hy
  obtain ⟨zs,zc⟩ := mem_sdiff.mp hz
  exact ⟨y,ys,z,zs,yz,p _ ys yc,p _ zs zc⟩

private lemma visible_no_loss {L V : Type*} {count : V → ℕ} {D : Card L V}
    (h : D.loss ≠ ∅ → BlockBudget (count D.view)) (pos : 0 < count D.view) :
    D.loss = ∅ := by
  by_contra hx
  obtain ⟨r,t,b,level,drop,balance,source⟩ := h hx
  exact pos.ne' (loss_budget r t b _ level drop balance source).2.2.2

private lemma card_ext {L V : Type*} {D E : Card L V}
    (h : D.view = E.view) (hh : D.loss = E.loss) : D = E := by
  cases D
  cases E
  simp_all

/-- `thm:lift`. The joint normalized deletion family recovers every ordinary
card under the simple-network card laws. -/
theorem lift_cards {L V : Type*} [DecidableEq L] (S : Finset L) (k : ℕ)
    (count : V → ℕ) (probe : Card L V → L → Finset L)
    (D E : L → Card L V) (four : 4 ≤ S.card) (size : k + 2 ≤ S.card)
    (hd : CardLaws S count probe D) (he : CardLaws S count probe E)
    (hp : ProtectedBy S k count D) (eq : ∀ x ∈ S, (D x).view = (E x).view) :
    ∀ x ∈ S, D x = E x := by
  have safe (x : L) (hx : x ∈ S) (pos : 0 < count (D x).view) : D x = E x := by
    apply card_ext (eq x hx)
    have pe : 0 < count (E x).view := eq x hx ▸ pos
    rw [visible_no_loss (hd x hx).2.1 pos,visible_no_loss (he x hx).2.1 pe]
  obtain ⟨y,hy,z,hz,yz,py,pz⟩ := two_protected S k count D size hp
  intro x hx
  by_cases pos : 0 < count (D x).view
  · exact safe x hx pos
  have nd := Nat.eq_zero_of_not_pos pos
  have ne : count (E x).view = 0 := eq x hx ▸ nd
  have read (u : L) (hu : u ∈ S) (pu : 0 < count (D u).view) :
      traceCut (S.erase x) (D x).loss u = traceCut (S.erase x) (E x).loss u := by
    have ux : u ∈ S.erase x := mem_erase.mpr ⟨fun h => pos (h ▸ pu),hu⟩
    rw [← trim_trace,← trim_trace,← (hd x hx).2.2.2 nd u ux,← (he x hx).2.2.2 ne u ux,
      (hd x hx).2.2.1 u ux,(he x hx).2.2.1 u ux,safe u hu pu]
  apply card_ext (eq x hx)
  exact trace_rigidity (S.erase x) _ _ y z
    (by rw [card_erase_of_mem hx]; omega)
    (hd _ hx).1 (he _ hx).1 yz (read y hy py) (read z hz pz)

end OutgroupRestrictionProof
