module
public import BackboneSearch.Tree

/-! Every insertion replaces one original-edge region by three edges in that region. -/
@[expose] public section
namespace BackboneSearch

/-- Contract the most recently inserted leaf and identify the original edge. -/
def originSite : BTree → List Bool → List Bool → List Bool
  | _, [], [] => []
  | _, [], false::q => q
  | _, [], true::_ => []
  | .fork a _, false::p, false::q => false :: originSite a p q
  | .fork _ _, false::_, true::q => true :: q
  | .fork _ b, true::p, true::q => true :: originSite b p q
  | .fork _ _, true::_, false::q => false :: q
  | _, _::_, [] => []
  | .tip _, _::_, q => q

theorem originSite_mem (B : BTree) (p q : List Bool) (x : Nat)
    (hp : p ∈ sites B) (hq : q ∈ sites (insertAt B p x)) :
    originSite B p q ∈ sites B := by
  induction B generalizing p q with
  | tip y =>
    have h : p = [] := by simpa [sites] using hp
    subst p
    simp only [sites, insertAt, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> simp [originSite, sites]
  | fork a b ha hb =>
    cases p with
    | nil =>
      cases q with
      | nil => simp [originSite, sites]
      | cons bit q =>
        cases bit with
        | false => simpa [originSite, sites] using
            (show q ∈ sites (.fork a b) by simpa [insertAt, sites] using hq)
        | true => simp [originSite, sites]
    | cons bit p =>
      cases q with
      | nil => simp [originSite, sites]
      | cons side q =>
        cases bit <;> cases side
        · have hp' : p ∈ sites a := by simpa [sites] using hp
          have hq' : q ∈ sites (insertAt a p x) := by simpa [insertAt, sites] using hq
          simpa [originSite, sites] using ha p q hp' hq'
        · have hq' : q ∈ sites b := by simpa [insertAt, sites] using hq
          simpa [originSite, sites] using hq'
        · have hq' : q ∈ sites a := by simpa [insertAt, sites] using hq
          simpa [originSite, sites] using hq'
        · have hp' : p ∈ sites b := by simpa [sites] using hp
          have hq' : q ∈ sites (insertAt b p x) := by simpa [insertAt, sites] using hq
          simpa [originSite, sites] using hb p q hp' hq'

theorem sites_origin_perm (B : BTree) (p : List Bool) (x : Nat) (hp : p ∈ sites B) :
    ((sites (insertAt B p x)).map (originSite B p)).Perm (sites B ++ [p,p]) := by
  induction B generalizing p with
  | tip y =>
    have h : p = [] := by simpa [sites] using hp
    subst p
    simp [sites, insertAt, originSite]
  | fork a b ha hb =>
    cases p with
    | nil =>
      simpa [insertAt, sites, originSite, List.map_append, List.map_map, Function.comp_def,
        List.append_assoc] using
        (List.Perm.append_right ([[]] : List (List Bool))
          (List.perm_append_comm (l₁ := [[]]) (l₂ := sites (.fork a b))))
    | cons bit p =>
      cases bit with
      | false =>
        have hp' : p ∈ sites a := by simpa [sites] using hp
        have hi := List.Perm.append_right ((sites b).map (true::·))
          ((ha p hp').map (false::·))
        have swap := List.Perm.append_left ((sites a).map (false::·))
          (List.perm_append_comm (l₁ := [false::p,false::p]) (l₂ := (sites b).map (true::·)))
        have h := hi.trans (by simpa [List.map_append, List.append_assoc] using swap)
        simpa [insertAt, sites, originSite, List.map_append, List.map_map, Function.comp_def,
          List.append_assoc] using h.cons []
      | true =>
        have hp' : p ∈ sites b := by simpa [sites] using hp
        have h := List.Perm.append_left ((sites a).map (false::·))
          ((hb p hp').map (true::·))
        simpa [insertAt, sites, originSite, List.map_append, List.map_map, Function.comp_def,
          List.append_assoc] using h.cons []

theorem sameOn_origin_root (Q : Finset Nat) (B : BTree) (r : List Bool)
    (x y : Nat) (hy : y ∉ Q) (hr : r ∈ sites (insertAt B [] y)) :
    SameOn Q (insertAt (insertAt B [] y) r x) (insertAt B (originSite B [] r) x) := by
  cases r with
  | nil =>
    simpa only [insertAt, originSite] using
      (sameOn_fork_tip_away Q B y hy).fork (SameOn.refl Q (.tip x))
  | cons bit r =>
    cases bit with
    | false =>
      simpa only [insertAt, originSite] using
        sameOn_fork_tip_away Q (insertAt B r x) y hy
    | true =>
      have h : r = [] := by simpa [insertAt, sites] using hr
      subst r
      simpa only [insertAt, originSite] using
        (SameOn.refl Q B).fork (sameOn_tip_fork_away Q (.tip x) y hy)

/-- Contracting an unobserved insertion sends each later insertion site to its original region. -/
theorem sameOn_origin (Q : Finset Nat) (B : BTree) (p r : List Bool)
    (x y : Nat) (hy : y ∉ Q) (hp : p ∈ sites B)
    (hr : r ∈ sites (insertAt B p y)) :
    SameOn Q (insertAt (insertAt B p y) r x) (insertAt B (originSite B p r) x) := by
  induction B generalizing p r with
  | tip z =>
    have h : p = [] := by simpa [sites] using hp
    subst p
    exact sameOn_origin_root Q (.tip z) r x y hy hr
  | fork a b ha hb =>
    cases p with
    | nil => exact sameOn_origin_root Q (.fork a b) r x y hy hr
    | cons bit p =>
      cases r with
      | nil =>
        simpa only [insertAt, originSite] using
          (sameOn_insert_away Q (.fork a b) (bit::p) y hy hp).fork
            (SameOn.refl Q (.tip x))
      | cons side r =>
        cases bit <;> cases side
        · have hp' : p ∈ sites a := by simpa [sites] using hp
          have hr' : r ∈ sites (insertAt a p y) := by simpa [insertAt, sites] using hr
          simpa only [insertAt, originSite] using
            (ha p r hp' hr').fork (SameOn.refl Q b)
        · have hp' : p ∈ sites a := by simpa [sites] using hp
          simpa only [insertAt, originSite] using
            (sameOn_insert_away Q a p y hy hp').fork (SameOn.refl Q (insertAt b r x))
        · have hp' : p ∈ sites b := by simpa [sites] using hp
          simpa only [insertAt, originSite] using
            (SameOn.refl Q (insertAt a r x)).fork (sameOn_insert_away Q b p y hy hp')
        · have hp' : p ∈ sites b := by simpa [sites] using hp
          have hr' : r ∈ sites (insertAt b p y) := by simpa [insertAt, sites] using hr
          simpa only [insertAt, originSite] using
            (SameOn.refl Q a).fork (hb p r hp' hr')

end BackboneSearch
