module

public import TripletHardness.Defs

@[expose] public section

namespace TripletHardness

lemma port_pair_symm (p q r : Port) : portTriplet p q r ↔ portTriplet q p r := by
  rcases p with _ | ⟨s,i⟩ <;> rcases q with _ | ⟨t,j⟩ <;>
    rcases r with _ | ⟨u,k⟩ <;>
    simp only [portTriplet, Option.some.injEq, Prod.mk.injEq] <;> aesop

lemma port_not_constant (p : Port) : ¬portTriplet p p p := by
  simp [portTriplet]

lemma port_ne_first {p q r : Port} (h : portTriplet p q r) : p ≠ r := by
  rcases h with h | h
  · exact h.2
  · exact h.2.1

lemma port_ne_second {p q r : Port} (h : portTriplet p q r) : q ≠ r := by
  exact port_ne_first ((port_pair_symm p q r).1 h)

lemma compatible_first_out {p q : Port} (h : portCompatible p q p) : q = p := by
  rcases h with h | h
  · exact h.1.symm
  · exact False.elim ((port_ne_first h) rfl)

lemma compatible_second_out {p q : Port} (h : portCompatible p q q) : p = q := by
  rcases h with h | h
  · exact h.1
  · exact False.elim ((port_ne_second h) rfl)

lemma compatible_to_port {p q r : Port} (h : portCompatible p q r) (hpq : p ≠ q) :
    portTriplet p q r := by
  rcases h with h | h
  · exact False.elim (hpq h.1)
  · exact h

/-- Four scaffold observations imply the other three at every gall port.
The proof splits only the finite bottom/side choices; side indices stay arbitrary.
-/
theorem four_scaffold_completion {A B C Z : Port}
    (h2 : portCompatible A B Z) (h4 : portCompatible A Z C)
    (h3 : portCompatible B Z A) (h7 : portCompatible C Z B) :
    portCompatible A B C ∧ portCompatible C Z A ∧ portCompatible B Z C := by
  rcases A with _ | ⟨s,i⟩ <;> rcases B with _ | ⟨t,j⟩ <;>
    rcases C with _ | ⟨u,k⟩ <;> rcases Z with _ | ⟨v,l⟩
  all_goals try cases s
  all_goals try cases t
  all_goals try cases u
  all_goals try cases v
  all_goals simp_all [portCompatible,portTriplet,Prod.mk.injEq]
  all_goals omega

/-- Distinct resolutions on one triple require the bottom port. -/
lemma two_resolutions_have_bottom {p q r : Port}
    (h : portTriplet p q r) (h' : portTriplet q r p) :
    p = none ∨ q = none ∨ r = none := by
  rcases p with _ | ⟨s,i⟩
  · exact Or.inl rfl
  rcases q with _ | ⟨t,j⟩
  · exact Or.inr (Or.inl rfl)
  rcases r with _ | ⟨u,k⟩
  · exact Or.inr (Or.inr rfl)
  exfalso
  cases s <;> cases t <;> cases u <;>
    simp_all [portTriplet, Prod.mk.injEq] <;> omega

/-- The seven scaffold constraints have no proper cut block. -/
lemma scaffold_ports_distinct {A B C Z : Port}
    (h1 : portCompatible A B C) (h2 : portCompatible A B Z)
    (h3 : portCompatible B Z A) (h4 : portCompatible A Z C)
    (h5 : portCompatible C Z A) (h6 : portCompatible B Z C)
    (h7 : portCompatible C Z B)
    (hs : ¬(A = B ∧ A = C ∧ A = Z)) :
    A ≠ B ∧ A ≠ C ∧ A ≠ Z ∧ B ≠ C ∧ B ≠ Z ∧ C ≠ Z := by
  have hab : A ≠ B := by
    intro h
    subst B
    have hz : Z = A := compatible_first_out h3
    subst Z
    have hc : C = A := compatible_second_out h5
    exact hs ⟨rfl, hc.symm, rfl⟩
  have hac : A ≠ C := by
    intro h
    subst C
    have hz : Z = A := compatible_first_out h5
    subst Z
    have hb : B = A := compatible_first_out h2
    exact hab hb.symm
  have haz : A ≠ Z := by
    intro h
    subst Z
    exact hab (compatible_first_out h2).symm
  have hbc : B ≠ C := by
    intro h
    subst C
    have hz : Z = B := compatible_first_out h6
    subst Z
    exact hab (compatible_second_out h2)
  have hbz : B ≠ Z := by
    intro h
    subst Z
    exact hab (compatible_second_out h2)
  have hcz : C ≠ Z := by
    intro h
    subst Z
    exact hac (compatible_second_out h4)
  exact ⟨hab, hac, haz, hbc, hbz, hcz⟩

/-- Exact local scaffold recognition, valid for unbounded side lengths. -/
theorem scaffold_ports {A B C Z : Port}
    (h1 : portCompatible A B C) (h2 : portCompatible A B Z)
    (h3 : portCompatible B Z A) (h4 : portCompatible A Z C)
    (h5 : portCompatible C Z A) (h6 : portCompatible B Z C)
    (h7 : portCompatible C Z B)
    (hs : ¬(A = B ∧ A = C ∧ A = Z)) :
    ∃ s t : Bool, ∃ i j k : ℕ,
      s ≠ t ∧ i < j ∧ A = some (s,i) ∧ B = some (s,j) ∧
      C = some (t,k) ∧ Z = none := by
  rcases scaffold_ports_distinct h1 h2 h3 h4 h5 h6 h7 hs with
    ⟨hab,hac,haz,hbc,hbz,hcz⟩
  have p2 := compatible_to_port h2 hab
  have p3 := compatible_to_port h3 hbz
  have p4 := compatible_to_port h4 haz
  have p5 := compatible_to_port h5 hcz
  have p6 := compatible_to_port h6 hbz
  have p7 := compatible_to_port h7 hcz
  have x := two_resolutions_have_bottom p2 p3
  have y := two_resolutions_have_bottom p4 ((port_pair_symm C Z A).1 p5)
  have w := two_resolutions_have_bottom p6 ((port_pair_symm C Z B).1 p7)
  have hz : Z = none := by
    by_contra hn
    rcases x with ha | hb | hz
    · rcases w with hb | hz | hc
      · exact hab (ha.trans hb.symm)
      · exact hn hz
      · exact hac (ha.trans hc.symm)
    · rcases y with ha | hz | hc
      · exact hab (ha.trans hb.symm)
      · exact hn hz
      · exact hbc (hb.trans hc.symm)
    · exact hn hz
  subst Z
  rcases A with _ | ⟨s,i⟩
  · exact False.elim (haz rfl)
  rcases B with _ | ⟨u,j⟩
  · exact False.elim (hbz rfl)
  rcases C with _ | ⟨t,k⟩
  · exact False.elim (hcz rfl)
  have hsu : s = u := by
    rcases p2 with hp | hp
    · exact congrArg Prod.fst (Option.some.inj hp.1)
    · exact hp.2.2.2
  subst u
  have hij : i < j := by
    simp [portTriplet, Prod.mk.injEq] at p3
    omega
  have hst : s ≠ t := by
    intro h
    subst t
    have hki : k < i := by
      simp [portTriplet, Prod.mk.injEq] at p4
      omega
    have hik : i < k := by
      simp [portTriplet, Prod.mk.injEq] at p5
      omega
    omega
  exact ⟨s,t,i,j,k,hst,hij,rfl,rfl,rfl,rfl⟩

/-- The two guards precisely select the open side interval. -/
theorem two_guard_interval (s : Bool) (i j : ℕ) (hij : i < j) (V : Port) :
    (portTriplet V (some (s,j)) (some (s,i)) ∧
      portTriplet (some (s,j)) none V) ↔
    ∃ k : ℕ, V = some (s,k) ∧ i < k ∧ k < j := by
  rcases V with _ | ⟨t,k⟩
  · simp [portTriplet]
  cases s <;> cases t <;> simp_all [portTriplet, Prod.mk.injEq] <;> omega

/-- Among ports in a single side, a bottom-anchored triplet is an order test. -/
theorem bottom_order (s : Bool) (i j : ℕ) :
    portTriplet none (some (s,j)) (some (s,i)) ↔ i < j := by
  simp [portTriplet, Prod.mk.injEq]
  omega

end TripletHardness
