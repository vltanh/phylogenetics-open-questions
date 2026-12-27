module

public import ReflectiveLevel.Spine
public import ReflectiveLevel.Export

set_option autoImplicit false

@[expose] public section

namespace ReflectiveLevel

open Finset Relation

variable {V X Y : Type} {E F R S : V → V → Prop} {a b c x y z u v w ρ : V}
    {L : X → V} {T : Profile X} {k r s : ℕ} {N : Network X s}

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

lemma universal [Fintype X] [Nonempty X] :
    ∃ t, ∃ N : Network X t, Binary N ∧ LevelAtMost N (Fintype.card X - 1) ∧
      ReticulationCount N ≤ Fintype.card X - 1 ∧ Displays N = DistinctTriple := by
  let f := Fintype.equivFin X
  let L (i : X) := Spine.Cell.tip (f i)
  have g : Real (Spine.Wire Spine.All) Spine.Cell.root L := by
    refine ⟨Spine.wire_frame _,fun _ => Spine.all_reach _,?_,fun _ => Spine.tip_pin _ _,?_⟩
    · intro i v e
      cases v <;> simp [L,Spine.Wire] at e
    exact fun _ _ e => f.injective (Spine.Cell.tip.inj e)
  have cost := Spine.cost (Fintype.card_pos (α:=X))
  obtain ⟨n,N,b,c,r,h⟩ := realize g (cap_of_mass cost)
  refine ⟨n,N,b,c,r.trans cost,?_⟩
  rw [h]
  funext i j k
  exact propext ⟨fun p => p.1,fun p => ⟨p,Spine.separate _ _ _
    (fun e => p.2.1 (f.injective e)) (fun e => p.2.2 (f.injective e))⟩⟩

lemma subsingleton_reflect [Fintype X] [Nonempty X] (wf : WellFormed T)
    (sm : Fintype.card X ≤ 1) (k : ℕ) : ReflectCap T k := by
  obtain ⟨n,N,b,c,_,h⟩ := universal (X:=X)
  refine ⟨n,N,b,(cap_iff b).mp (((cap_iff b).mpr c).mono (by omega)),?_⟩
  rw [h]
  have : Subsingleton X := Fintype.card_le_one_iff_subsingleton.mp sm
  funext i j l
  exact propext ⟨fun p => (p.1 (Subsingleton.elim i j)).elim,wf.2 _ _ _⟩

end ReflectiveLevel
