module

public import PairwiseBlob.Trace
public import PairwiseBlob.Crossing

@[expose] public section

namespace PairwiseBlob.Example

open Network Finset

variable {M : Menu} {N : Model Taxon Node} {A : Finset Taxon}
variable {P Q : Finset Node} {u v : Node}

/-- Equality of the distance-set observations connection by connection. -/
theorem support_checked (h : Good M) (hc : lawCheck M) (hn : Represents N M) (a b : Taxon) :
    N.data (lengths M) a b = support (masses a b) := by
  rw [← rows_eq_data h hn]
  ext s
  constructor
  · rintro ⟨r, hr, rfl⟩
    obtain ⟨p, hp, he⟩ := List.mem_map.mp ((hc a b).1 _ hr).2
    exact ⟨_, hp, by rw [he]⟩
  rintro ⟨r, hr, rfl⟩
  obtain ⟨p, hp, he⟩ := List.mem_map.mp ((hc a b).2 _ hr).2.1
  exact ⟨_, hp, by rw [he]⟩

private theorem mass_zero {t : Table} {d : ℕ} (hn : d ∉ t.map Prod.fst) : mass t d = 0 := by
  have he : t.filter (fun r => r.1 == d) = [] := by
    refine List.filter_eq_nil_iff.mpr ?_
    intro r hr he
    exact hn (List.mem_map.mpr ⟨r, hr, eq_of_beq he⟩)
  unfold mass
  rw [he]
  rfl

theorem mass_checked (hc : lawCheck M) (a b : Taxon) (d : ℕ) :
    mass (rows M a b) d = 10^19 * mass (masses a b) d := by
  by_cases hm : d ∈ (masses a b).map Prod.fst
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
    exact ((hc a b).2 _ hp).2.2
  have hn : d ∉ (rows M a b).map Prod.fst := by
    intro he
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
    exact hm ((hc a b).1 _ hp).2
  rw [mass_zero hm, mass_zero hn, mul_zero]

theorem masses_equal (a b : Taxon) (d : ℕ) :
    mass (rows star a b) d = mass (rows resolved a b) d := by
  rw [mass_checked laws_checked.1, mass_checked laws_checked.2]

private theorem hits (h : N.Split univ A) (hp : Mixed N A (univ \ A) P)
    (hq : Mixed N A (univ \ A) Q) (jp : Joined N P u) (jq : Joined N Q v) :
    ¬Disjoint P Q := by
  have hit {A B P w z} (hctrl : Controls N A B z) (hm : Mixed N A B P)
      (hj : Joined N P w) : z ∈ P := by
    obtain ⟨⟨a, ha, h₁⟩, b, hb, h₂⟩ := hm
    obtain ⟨_, p, hs⟩ := hj.walk h₁
    obtain ⟨_, q, _⟩ := hj.walk h₂
    exact hs (hctrl _ ha _ hb p q)
  intro hd
  rcases h.oriented with ⟨_, _, _, hc⟩ | ⟨_, _, _, hc⟩
  · exact disjoint_left.mp hd (hit hc.controls hp jp) (hit hc.controls hq jq)
  exact disjoint_left.mp hd (hit hc.controls ⟨hp.2, hp.1⟩ jp)
    (hit hc.controls ⟨hq.2, hq.1⟩ jq)

private theorem no_split (hn : Represents N M) (P Q : Finset Node) (u v : Node)
    (hp : (∃ a ∈ A, leaf a ∈ P) ∧ ∃ b ∈ univ \ A, leaf b ∈ P)
    (hq : (∃ a ∈ A, leaf a ∈ Q) ∧ ∃ b ∈ univ \ A, leaf b ∈ Q)
    (jp : ∀ z ∈ P, z ≠ u → ∃ y ∈ P, y ∈ parents M z)
    (jq : ∀ z ∈ Q, z ≠ v → ∃ y ∈ Q, y ∈ parents M z)
    (hd : Disjoint P Q) : ¬N.Split univ A := by
  intro hs
  rw [← hn.2.1] at hp hq
  apply hits hs hp hq (u := u) (v := v) _ _ hd
  · intro z hz he
    obtain ⟨y, hy, e⟩ := jp z hz he
    exact ⟨_, hy, (hn.2.2.2 _ _).mpr e⟩
  intro z hz he
  obtain ⟨y, hy, e⟩ := jq z hz he
  exact ⟨_, hy, (hn.2.2.2 _ _).mpr e⟩

theorem star_splits (hn : Represents N star) :
    ¬N.Split univ {0,1} ∧ ¬N.Split univ {0,2} ∧ ¬N.Split univ {0,3} := by
  refine ⟨no_split hn {7,3,1,2,9} {8,5,6,10} 1 5 ?_ ?_ ?_ ?_ ?_,
    no_split hn {7,3,4,5,8} {9,2,1,0,6,10} 3 0 ?_ ?_ ?_ ?_ ?_,
    no_split hn {7,3,1,2,9} {8,5,6,10} 1 5 ?_ ?_ ?_ ?_ ?_⟩ <;> decide +kernel

theorem resolved_splits (hn : Represents N resolved) :
    ¬N.Split univ {0,1} ∧ N.Split univ {0,2} ∧ ¬N.Split univ {0,3} := by
  refine ⟨no_split hn {7,5,9} {8,4,1,0,6,10} 5 0 ?_ ?_ ?_ ?_ ?_, ?_,
    no_split hn {7,5,9} {8,4,1,0,6,10} 5 0 ?_ ?_ ?_ ?_ ?_⟩
  all_goals try decide +kernel
  let C (v : Node) := v = 5 ∨ v = 7 ∨ v = 9
  have he : N.edge 2 5 := (hn.2.2.2 _ _).mpr (by decide)
  have ha : N.edge 5 (N.taxon 0) := by rw [hn.2.1, hn.2.2.2]; decide
  refine ⟨subset_univ _, by decide, by decide, C,
    ⟨2, 5, he, ⟨0, mem_univ _, .single ha⟩, by unfold C; decide, ?_⟩, ?_⟩
  · have h : ∀ x y, x ∈ parents resolved y → ¬(C x ↔ C y) → x = 2 ∧ y = 5 := by
      unfold C; decide +kernel
    exact fun x y e _ => h x y ((hn.2.2.2 _ _).mp e)
  rw [hn.2.1]
  unfold C
  decide

theorem binary_collision :
    ∃ S R : Model Taxon Node, Represents S star ∧ Represents R resolved ∧
      ¬S.Split univ {0,2} ∧ R.Split univ {0,2} ∧ S.data (lengths star) = R.data (lengths resolved) := by
  obtain ⟨S, hs⟩ := menus_good.1.model
  obtain ⟨R, hr⟩ := menus_good.2.model
  refine ⟨S, R, hs, hr, (star_splits hs).2.1, (resolved_splits hr).2.1, ?_⟩
  funext a b
  rw [support_checked menus_good.1 laws_checked.1 hs, support_checked menus_good.2 laws_checked.2 hr]

end PairwiseBlob.Example
