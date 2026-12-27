module

public import HybridBudget.Paired

set_option autoImplicit false

@[expose] public section

namespace HybridBudget

open Finset Relation

variable {V : Type} {E F R S : V → V → Prop} {a b c x y z u v w ρ : V}
    {L : ℕ → V} {X Y : Finset ℕ} {T : Table} {k r : ℕ} {t : Triplet}
variable {m : ℕ} {A : Fin m → Group} {J I : Finset (Fin m)} {i j l : Fin m}
    {p q s : Fin 3} {M : Network}
variable {C : Fin m → V} {B : ℕ → Fin m}

open scoped Classical

lemma Hierarchy.bottom_pair [Fintype V] (h : Hierarchy E ρ C B A X T)
    (p : 1 < I.card) : ∃ z, (I.filter (fun i => Path E z (C i))).card = 2 := by
  let F (z : V) := I.filter (fun i => Path E z (C i))
  have root : F ρ = I := filter_true_of_mem (fun _ _ => h.route _)
  obtain ⟨z,v,high⟩ := exists_max_image (region fun z => 1 < (F z).card)
    (depth E) ⟨ρ,mem_region.mpr (by rwa [root])⟩
  obtain ⟨i,hi,j,hj,ij⟩ := one_lt_card.mp ((mem_region (P:=fun w => 1 < (F w).card)).mp v)
  have pin {u} (e : E z u) : One (fun l => l ∈ F u) := by
    intro a b ha hb
    by_contra ne
    have q : 1 < (F u).card := one_lt_card.mpr ⟨a,ha,b,hb,ne⟩
    exact (depth_inc h.frame.dag e).not_ge (high _ (mem_region.mpr q))
  have child (a) (x : a ∈ F z) : ∃ u, E z u ∧ a ∈ F u := by
    obtain ⟨q,d⟩ := mem_filter.mp x
    rcases d.cases_head with eq|⟨u,e,r⟩
    · have f : i = a := ((h.live a).mp (eq ▸ (mem_filter.mp hi).2)).symm
      have g : a = j := (h.live a).mp (eq ▸ (mem_filter.mp hj).2)
      exact (ij (f.trans g)).elim
    exact ⟨u,e,mem_filter.mpr ⟨q,r⟩⟩
  obtain ⟨a,ea,ha⟩ := child _ hi
  obtain ⟨b,eb,hb⟩ := child _ hj
  have ab : a ≠ b := by
    rintro rfl
    exact ij (pin ea ha hb)
  refine ⟨z,card_eq_two.mpr ⟨i,j,ij,?_⟩⟩
  change F z = {i,j}
  ext l
  simp only [mem_insert,mem_singleton]
  refine ⟨fun q => ?_,by rintro (rfl|rfl) <;> assumption⟩
  obtain ⟨c,ec,hc⟩ := child _ q
  rcases h.frame.pout z ea eb ec ab with rfl|rfl
  · exact .inl (pin ec hc ha)
  exact .inr (pin ec hc hb)

lemma Stage.pairs [Fintype V] (h : Hierarchy E ρ C B A X T) (g : Stage A B X Y I)
    (hn : Y.Nonempty) : Feasible Y (restrictTable T Y) 3 (I.card + ceilDiv I.card 2) := by
  induction eq : I.card using Nat.strong_induction_on generalizing Y I with
  | ind n ih =>
    by_cases large : 1 < I.card
    · obtain ⟨z,t⟩ := h.bottom_pair large
      let P (i) := Path E z (C i)
      obtain ⟨i,e⟩ := card_pos.mp (show 0 < (I.filter P).card from t.symm ▸ (by decide))
      obtain ⟨v,d⟩ := mem_filter.mp e
      have a := g.cut (J:=I.filter P) h (fun _ => mem_filter)
      have f := a.pair h t
      have b := g.reduce (J:=I.filter (fun i => ¬ P i)) h v d (fun _ => mem_filter)
      have count := card_filter_add_card_filter_not (s:=I) P
      have size : (I.filter P).card = 2 := t
      have rest := ih _ (show (I.filter (fun i => ¬ P i)).card < n by omega) b
        ⟨_,reduced_in _ _ _⟩ rfl
      refine (g.graft h v d f rest).mono le_rfl ?_
      unfold ceilDiv;omega
    exact (g.singles h hn).mono (by decide) (by unfold ceilDiv;omega)

theorem capThreeOptimal {m r : ℕ} {X : Finset ℕ} {T : Table} {A : Fin m → Group} {M : Network}
    (hA : MacroProfile X T A M) :
    Feasible X T 3 r ↔ m + ceilDiv m 2 ≤ r := by
  constructor
  · exact fun f => (moduleCapLower hA.1 f).2
  intro p
  obtain ⟨C,B,g⟩ := macro_hierarchy hA
  let i : Fin m := ⟨0,hA.1.2.1⟩
  have w := g.stage.pairs g ⟨A i 0,g.groups.leaf _ _⟩
  rw [restr_all hA.1.1.1,card_univ,Fintype.card_fin] at w
  exact w.mono le_rfl p

lemma Cherry.flip {x y} (h : Cherry M x y) : Cherry M y x := by
  obtain ⟨p,u,v,a,b,c,d⟩ := h
  exact ⟨p,v,u,b,a,d,c⟩

lemma sibling_unique (h : MacroProfile X T A M)
    (p : Cherry M (A i 0) (A j 0)) (q : Cherry M (A i 0) (A l 0))
    (ij : i ≠ j) (il : i ≠ l) : j = l := by
  obtain ⟨a,u,v,e,f,hu,hv⟩ := p
  obtain ⟨b,w,z,g,d,hw,hz⟩ := q
  have same := h.2.1.2.2.2.1 _ _ _ hu hw
  subst w
  have ab := (label_of_binary h.2.1 _ _ hu).1 e g
  subst b
  have uv : u ≠ v := by
    rintro rfl
    exact h.1.diff ij _ _ (Option.some.inj (hu.symm.trans hv))
  rcases (frame_of_binary h.2.1).pout _ e f d uv with rfl|rfl
  · exact (h.1.diff il _ _ (Option.some.inj (hu.symm.trans hz))).elim
  exact by_contra (fun jl => h.1.diff jl _ _ (Option.some.inj (hv.symm.trans hz)))

def endpoint (z : (Fin m × Fin m) × Bool) := if z.2 then z.1.2 else z.1.1

theorem cherryBound {m : ℕ} {X : Finset ℕ} {T : Table} {A : Fin m → Group} {M : Network}
    (hA : MacroProfile X T A M) : 2 * cherryCount A M ≤ m := by
  let S := (univ : Finset (Fin m × Fin m)).filter
    (fun e => e.1 < e.2 ∧ Cherry M (A e.1 0) (A e.2 0))
  have pin : Set.InjOn (endpoint (m:=m)) ↑(S ×ˢ (univ : Finset Bool)) := by
    rintro ⟨⟨i,j⟩,a⟩ u ⟨⟨k,l⟩,b⟩ v eq
    obtain ⟨lt,c⟩ := (mem_filter.mp (mem_product.mp u).1).2
    obtain ⟨low,d⟩ := (mem_filter.mp (mem_product.mp v).1).2
    dsimp only at c d
    change i < j at lt
    change k < l at low
    cases a <;> cases b <;> simp only [endpoint,ite_true,ite_false,Bool.false_eq_true] at eq
    · subst k
      rw [sibling_unique hA c d lt.ne low.ne]
    · subst l
      have e := sibling_unique hA c d.flip lt.ne low.ne.symm
      omega
    · subst k
      have e := sibling_unique hA c.flip d lt.ne.symm low.ne
      omega
    subst l
    rw [sibling_unique hA c.flip d.flip lt.ne.symm low.ne.symm]
  have c := card_le_univ ((S ×ˢ (univ : Finset Bool)).image endpoint)
  rw [card_image_of_injOn pin,card_product,card_univ,Fintype.card_bool,Fintype.card_fin] at c
  change 2 * S.card ≤ m
  rwa [Nat.mul_comm]

theorem capThreeUpper {m : ℕ} {X : Finset ℕ} {T : Table} {A : Fin m → Group} {M : Network}
    (hA : MacroProfile X T A M) :
    Feasible X T 3 (2 * m - cherryCount A M) := by
  apply (capThreeOptimal hA).mpr
  have bound := cherryBound hA
  unfold ceilDiv
  omega

theorem capThreeExact {m r : ℕ} {X : Finset ℕ} {T : Table} {A : Fin m → Group} {M : Network}
    (hA : MacroProfile X T A M) (hC : cherryCount A M = m / 2) :
    Feasible X T 3 r ↔ m + ceilDiv m 2 ≤ r := by
  constructor
  · exact (capThreeOptimal hA).mp
  intro d
  exact (capThreeUpper hA).mono le_rfl (by unfold ceilDiv at d;omega)

end HybridBudget
