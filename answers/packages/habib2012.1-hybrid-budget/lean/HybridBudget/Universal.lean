module

public import HybridBudget.Spine
public import HybridBudget.Freeze

set_option autoImplicit false

@[expose] public section

namespace HybridBudget

open Finset Relation

variable {V : Type} {E F R S : V → V → Prop} {a b c x y z u v w ρ : V}
    {L : ℕ → V} {X Y : Finset ℕ} {T : Table} {k r : ℕ} {t : Triplet}

lemma enumerate_labels (X : Finset ℕ) (h : X.Nonempty) :
    ∃ f : ℕ → Fin X.card, ∀ ⦃i j⦄, i ∈ X → j ∈ X → f i = f j → i = j := by
  classical
  let e := Fintype.equivFinOfCardEq (Fintype.card_coe X)
  let f (i : ℕ) := if t : i ∈ X then e ⟨i,t⟩ else ⟨0,card_pos.mpr h⟩
  refine ⟨f,?_⟩
  intro i j hi hj t
  simp only [f,dite_eq_left hi,dite_eq_left hj] at t
  exact congrArg Subtype.val (e.injective t)

namespace Spine

open Cell

variable {n : ℕ} {P : Fin n → Bool → Prop} {v : Cell n} {a b c : Fin n}

lemma cost (h : 0 < n) : mass (@Wire n All) ≤ n - 1 := by
  let z : Fin n := ⟨0,h⟩
  have card : ((univ : Finset (Fin n)).erase z).card = n - 1 := by
    rw [card_erase_of_mem (mem_univ _)]
    simp
  refine le_trans (card_le_card ?_) (le_trans (card_image_le (f:=gate)) card.le)
  intro v hv
  obtain ⟨i,rfl,d,_⟩ := join_gate (mem_joins.mp hv)
  have nz := d.resolve_left (by decide)
  exact mem_image.mpr ⟨i,mem_erase.mpr ⟨fun e => nz (congrArg Fin.val e),mem_univ _⟩,rfl⟩

def Chosen (f : Fin n → Bool) (i : Fin n) (b : Bool) := b = f i

lemma picked (f : Fin n → Bool) (h : ∀ i, i.val = 0 → f i = true) :
    Sel (Wire All) (Wire (Chosen f)) := by
  have same {u v : Cell n} (e : Wire All u v) :
      Wire (Chosen f) u v ∨ ∃ i, v = gate i := by
    cases u <;> cases v <;> simp only [Wire] at *
    · exact .inl e
    · exact .inl e
    · exact .inr ⟨_,rfl⟩
    exact .inl e
  refine ⟨?_,?_,?_⟩
  · intro u v e
    cases u <;> cases v <;> simp only [Wire] at *
    · exact e
    · exact e
    · exact ⟨e.1,or_iff_not_imp_right.mpr (fun t => e.2.trans (h _ (not_not.mp t)))⟩
    exact e
  · intro u v e
    rcases same e with p|⟨i,rfl⟩
    · exact ⟨u,p⟩
    exact ⟨chain (f i) i,rfl,rfl⟩
  intro u v w a b
  by_contra ne
  obtain ⟨i,_,d,t⟩ := join_gate (P:=Chosen f) (v:=v) (fun one => ne (one a b))
  exact Bool.false_ne_true (d.trans t.symm)

lemma enter_tip {i : Fin n} {b : Bool} (h : P i b) (z : Fin n) (zero : z.val = 0) :
    Path (Wire P) (chain b z) (tip i) := by
  exact .tail (.tail (chain_reach (show z.val ≤ i.val by omega))
    (show Wire P (chain b i) (gate i) from ⟨rfl,h⟩)) rfl

def bank (f : Fin n → Bool) : Cell n → Bool
  | root => true
  | chain b _ => b
  | gate i => f i
  | tip i => f i

lemma only_bank {f : Fin n → Bool} {i : Fin n} {b : Bool}
    (p : Path (Wire (Chosen f)) (chain b i) v) : v ≠ root ∧ bank f v = b := by
  induction p with
  | refl => exact ⟨by simp,rfl⟩
  | @tail u v _ e ih =>
    cases u <;> cases v <;> simp [Wire,bank,Chosen] at *
    · exact e.1.symm.trans ih
    · rwa [← e.1,← e.2]
    · rwa [← e]

lemma separate (a b c : Fin n) (ac : a ≠ c) (bc : b ≠ c) :
    ∃ S, Sel (Wire All) S ∧ Close S (tip a) (tip b) (tip c) := by
  let side := decide (c.val ≠ 0)
  let f (j : Fin n) := if j = c then !side else side
  have h (i : Fin n) (hi : i.val = 0) : f i = true := by
    by_cases eq : i = c
    · subst i;simp [f,side,hi]
    have nz : c.val ≠ 0 := fun t => eq (Fin.ext (hi.trans t.symm))
    simp [f,side,eq,nz]
  let z : Fin n := ⟨0,Nat.zero_lt_of_lt a.isLt⟩
  refine ⟨_,picked f h,chain side z,enter_tip ?_ z rfl,enter_tip ?_ z rfl,?_⟩
  · simp [Chosen,f,ac]
  · simp [Chosen,f,bc]
  intro p
  have bad : f c = side := (only_bank p).2
  simp [f] at bad

end Spine

theorem universalLinear {X : Finset ℕ} {T : Table} (hT : TableOn T X) (hn : X.Nonempty) :
    Feasible X T (X.card - 1) (X.card - 1) := by
  obtain ⟨f,hf⟩ := enumerate_labels X hn
  let L (i : ℕ) := Spine.Cell.tip (f i)
  have g : Real (Spine.Wire Spine.All) Spine.Cell.root L X := by
    refine ⟨Spine.wire_frame _,fun _ _ => Spine.all_reach _,?_,fun _ _ => Spine.tip_pin _ _,?_⟩
    · intro i v _ e
      cases v <;> simp [L, Spine.Wire] at e
    intro i j p q e
    exact hf p q (Spine.Cell.tip.inj e)
  have cost := Spine.cost (card_pos.mpr hn)
  refine realize g hn hT ?_ (cap_of_mass cost) cost
  intro t ht
  obtain ⟨a,b,c,_,p,q⟩ := hT t ht
  exact Spine.separate _ _ _ (fun e => p (hf a c e)) (fun e => q (hf b c e))

theorem universalBudget {X : Finset ℕ} {T : Table}
    (hT : TableOn T X) (hne : X.Nonempty) :
    Feasible X T (X.card * (X.card - 1)) (X.card * (X.card - 1)) := by
  have le := Nat.le_mul_of_pos_left (X.card - 1) (card_pos.mpr hne)
  exact (universalLinear hT hne).mono le le

lemma vacuous (h : ∀ t, t ∉ T) (hn : X.Nonempty) : Feasible X T 0 0 := by
  have table : TableOn T X := fun t p => (h t p).elim
  obtain ⟨N,L,g,_,_,_,_⟩ := to_raw (universalLinear table hn)
  obtain ⟨R,s⟩ := exists_sel (Arc N)
  have z : mass (Fixed (Arc N) R (fun _ => False)) ≤ 0 := by
    rw [mass_fixed s]
    simp
  exact realize (g.fixed s _) hn table (fun t p => (h t p).elim) (cap_of_mass z) z

lemma valid_three (v : t.valid X) : 3 ≤ X.card := by
  obtain ⟨a,b,c,ab,ac,bc⟩ := v
  have sub : ({t.left,t.right,t.out} : Finset ℕ) ⊆ X := by
    simp [insert_subset_iff,a,b,c]
  simpa [ab,ac,bc] using card_le_card sub

end HybridBudget
