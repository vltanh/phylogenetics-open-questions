module
public import TrinetBlocks.Defs

public noncomputable section
namespace TrinetBlocks

private def Connected {k : ℕ} (parent : Fin k → Fin k) (P : Fin k → Prop) : Prop :=
  ∀ i j, j.val < i.val → P i → P j → P (parent i)

private theorem cross {k : ℕ} {parent : Fin k → Fin k}
    (earlier : ∀ i, 0 < i.val → (parent i).val < i.val)
    {P Q : Fin k → Prop} (hp : Connected parent P) (hq : Connected parent Q)
    (i j t : Fin k) (hji : j.val < i.val) (hpi : P i) (hqj : Q j) (hit : P t ∧ Q t) :
    P (parent i) ∨ Q (parent i) := by
  have lower (w : Fin k) (hw : P w ∧ Q w) : ∃ u : Fin k, u.val ≤ i.val ∧ P u ∧ Q u := by
    revert hw
    induction w using Fin.strong_induction_on with
    | h n ih =>
      intro hw
      by_cases hni : n.val ≤ i.val
      · exact ⟨n,hni,hw⟩
      have hpar : (parent n).val < n.val := earlier n (by omega)
      exact ih (parent n) hpar
        ⟨hp n i (by omega) hw.1 hpi, hq n j (by omega) hw.2 hqj⟩
  obtain ⟨u, hu, hpu, hqu⟩ := lower t hit
  rcases lt_or_eq_of_le hu with hlt | heq
  · exact Or.inl (hp i u hlt hpi hpu)
  · have he : u = i := Fin.ext heq
    subst u
    exact Or.inr (hq i j hji hqu hqj)

private theorem connected_union {k : ℕ} {parent : Fin k → Fin k}
    (earlier : ∀ i, 0 < i.val → (parent i).val < i.val)
    {P Q : Fin k → Prop} (hp : Connected parent P) (hq : Connected parent Q)
    (hit : ∃ t, P t ∧ Q t) : Connected parent (fun i => P i ∨ Q i) := by
  obtain ⟨t, ht⟩ := hit
  intro i j h hi hj
  rcases hi with hi | hi <;> rcases hj with hj | hj
  · exact Or.inl (hp i j h hi hj)
  · exact cross earlier hp hq i j t h hi hj ht
  · exact (cross earlier hq hp i j t h hi hj ht.symm).symm
  · exact Or.inr (hq i j h hi hj)

private theorem connected_occurrence {α : Type} [DecidableEq α] {k : ℕ}
    {parent : Fin k → Fin k} {bag : Fin k → Finset α} (hr : Running parent bag) (x : α) :
    Connected parent (fun i => x ∈ bag i) := by
  intro i j h hi hj
  exact hr i j h (Finset.mem_inter.mpr ⟨hi, hj⟩)

theorem incidence_decomposition {k : Nat} (parent : Fin k → Fin k)
    (earlier : ∀ i, 0 < i.val → (parent i).val < i.val)
    (bag : Fin k → Finset (Nat ⊕ Nat)) (scopes : Nat → Finset Nat)
    (hr : Running parent bag)
    (edge : ∀ j i x, Sum.inr i ∈ bag j → x ∈ scopes i →
      ∃ t, Sum.inr i ∈ bag t ∧ Sum.inl x ∈ bag t) :
    Running parent (fun t => toPrimal scopes (bag t)) ∧
    ∀ j i, Sum.inr i ∈ bag j → scopes i ⊆ toPrimal scopes (bag j) := by
  have reduction (t : Fin k) (x : ℕ) :
      x ∈ toPrimal scopes (bag t) ↔
        ∃ v ∈ bag t, x ∈ Sum.elim (fun y => {y}) scopes v := by
    rw [toPrimal, Finset.mem_biUnion]
  constructor
  · intro i j h x hx
    obtain ⟨hi,hj⟩ := Finset.mem_inter.mp hx
    obtain ⟨u, hui, hux⟩ := (reduction i x).mp hi
    obtain ⟨v, hvj, hvx⟩ := (reduction j x).mp hj
    let X := fun t => Sum.inl x ∈ bag t
    have connectX : Connected parent X := connected_occurrence hr _
    have join (p : Fin k) (v : Nat ⊕ Nat) (hv : v ∈ bag p)
        (hx : x ∈ Sum.elim (fun y => {y}) scopes v) :
        (∃ t, X t ∧ v ∈ bag t) ∧
        (∀ t, v ∈ bag t → x ∈ toPrimal scopes (bag t)) := by
      refine ⟨?_, fun t ht => (reduction t x).mpr ⟨v,ht,hx⟩⟩
      cases v with
      | inl y =>
        have he : x = y := Finset.mem_singleton.mp hx
        subst y
        exact ⟨p,hv,hv⟩
      | inr c =>
        obtain ⟨t,ht,hx'⟩ := edge p c x hv hx
        exact ⟨t,hx',ht⟩
    obtain ⟨hu, hPu⟩ := join i u hui hux
    obtain ⟨hv, hPv⟩ := join j v hvj hvx
    have hXu := connected_union earlier connectX (connected_occurrence hr u) hu
    obtain ⟨t, hXt, hvt⟩ := hv
    have huvc := connected_union earlier hXu (connected_occurrence hr v)
      ⟨t, Or.inl hXt, hvt⟩
    rcases huvc i j h (Or.inl (Or.inr hui)) (Or.inr hvj) with (hX | hU) | hV
    · exact (reduction _ x).mpr ⟨Sum.inl x, hX, Finset.mem_singleton_self x⟩
    · exact hPu _ hU
    · exact hPv _ hV
  · intro j i hi x hx
    exact (reduction j x).mpr ⟨Sum.inr i, hi, hx⟩

end TrinetBlocks
