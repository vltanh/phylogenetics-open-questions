module

public import HybridBudget.Normalize

set_option autoImplicit false

@[expose] public section

namespace HybridBudget

open Finset Relation

variable {V : Type} {E F R S : V → V → Prop} {a b c x y z u v w ρ : V}
    {L : ℕ → V} {X Y : Finset ℕ} {T : Table} {k r : ℕ} {t : Triplet}
variable {P Q R W U : Profile} {A B : Finset ℕ} {i j l : ℕ} {f g : Equiv.Perm ℕ}

noncomputable def shrink (P : Profile) (A : Finset ℕ) (i : ℕ) : Profile :=
  (reduced P.1 A i,restrictTable P.2 (reduced P.1 A i))

structure Eligible (P : Profile) (A : Finset ℕ) (i : ℕ) : Prop where
  sub : A ⊆ P.1
  size : 2 ≤ A.card
  sn : SNSet P.2 A
  dom : Dominates P.2 A i
  tree : Feasible A (restrictTable P.2 A) 0 0

lemma Eligible.step (a : Eligible P A i) (d : Dense P.2 P.1) : Reduces P (shrink P A i) :=
  ⟨d,A,i,a.sub,a.size,a.sn,a.dom,a.tree,rfl,rfl⟩

lemma Reduces.cut (r : Reduces P Q) : ∃ A i, Eligible P A i ∧ Q = shrink P A i := by
  obtain ⟨_,A,i,s,u,v,w,h,e,b⟩ := r
  exact ⟨A,i,⟨s,u,v,w,h⟩,Prod.ext e (by rw [b,e];rfl)⟩

lemma Reduces.dense (r : Reduces P Q) : Dense Q.2 Q.1 := by
  obtain ⟨A,i,w,rfl⟩ := r.cut
  exact r.1.restrict (reduced_sub w.sub w.dom.1)

lemma Reduces.decrease (r : Reduces P Q) : Q.1.card < P.1.card := by
  obtain ⟨A,i,w,rfl⟩ := r.cut
  change (reduced P.1 A i).card < P.1.card
  have t := reduced_card w.sub w.dom.1
  have q := w.size
  omega

lemma chain_dense (d : Dense P.2 P.1) (r : Path Reduces P Q) : Dense Q.2 Q.1 := by
  cases r with
  | refl => exact d
  | tail _ t => exact t.dense

lemma terminal (P : Profile) : ∃ Q, Path Reduces P Q ∧ Irreducible Q := by
  induction eq : P.1.card using Nat.strong_induction_on generalizing P with
  | ind n ih =>
    by_cases a : Irreducible P
    · exact ⟨P,.refl,a⟩
    unfold Irreducible at a
    push Not at a
    obtain ⟨Q,r⟩ := a
    obtain ⟨R,p,i⟩ := ih _ (r.decrease.trans_eq eq) Q rfl
    exact ⟨R,.head r p,i⟩

structure Match (f : Equiv.Perm ℕ) (P Q : Profile) : Prop where
  labels : ∀ x, x ∈ P.1 ↔ f x ∈ Q.1
  demands : ∀ t, t.valid P.1 → (Demands P.2 t ↔ Demands Q.2 (t.rename f))

def Similar (P Q : Profile) : Prop := ∃ f, Match f P Q

lemma valid_rename (d : ∀ x, x ∈ X ↔ f x ∈ Y) (t : Triplet) :
    (t.rename f).valid Y ↔ t.valid X := by
  simp [Triplet.valid,Triplet.rename,← d,f.injective.eq_iff]

lemma rename_back (f : Equiv.Perm ℕ) (t : Triplet) :
    (t.rename f.symm).rename f = t := by simp [Triplet.rename]

lemma Match.symm (h : Match f P Q) : Match f.symm Q P := by
  have l (y) : y ∈ Q.1 ↔ f.symm y ∈ P.1 := by simp [h.labels]
  refine ⟨l,?_⟩
  intro t v
  simpa [rename_back] using (h.demands _ ((valid_rename l _).mpr v)).symm

lemma Match.trans (h : Match f P Q) (k : Match g Q R) : Match (f.trans g) P R :=
  ⟨fun i => (h.labels i).trans (k.labels _),
   fun t v => (h.demands t v).trans (k.demands _ ((valid_rename h.labels _).mpr v))⟩

lemma Similar.refl (P : Profile) : Similar P P :=
  ⟨Equiv.refl ℕ,fun _ => Iff.rfl,fun _ _ => Iff.rfl⟩

lemma Similar.symm (h : Similar P Q) : Similar Q P := by
  obtain ⟨_,d⟩ := h
  exact ⟨_,d.symm⟩

lemma Similar.trans (h : Similar P Q) (k : Similar Q R) : Similar P R := by
  obtain ⟨_,d⟩ := h
  obtain ⟨_,e⟩ := k
  exact ⟨_,d.trans e⟩

lemma Similar.iso (h : Similar P Q) : ProfileIso P Q := by
  obtain ⟨f,m⟩ := h
  exact ⟨f,f.symm,fun x a => ⟨(m.labels x).mp a,f.symm_apply_apply x⟩,
    fun y b => ⟨(m.symm.labels y).mp b,f.apply_symm_apply y⟩,m.demands⟩

lemma Match.limit (h : Match f P Q) (sub : A ⊆ P.1) (l : ∀ x, x ∈ A ↔ f x ∈ B) :
    Match f (A,restrictTable P.2 A) (B,restrictTable Q.2 B) := by
  refine ⟨l,?_⟩
  intro t d
  exact (demand_restrict d).trans ((h.demands _ (d.subset sub)).trans
    (demand_restrict ((valid_rename l _).mpr d)).symm)

lemma Match.feasible (h : Match f P Q) (qt : TableOn Q.2 Q.1) (hn : Q.1.Nonempty)
    (w : Feasible P.1 P.2 k r) : Feasible Q.1 Q.2 k r := by
  obtain ⟨N,L,d,m,c,b,_⟩ := to_raw w
  have g : Real (Arc N) N.root (L ∘ f.symm) Q.1 := by
    have lab (x) := (h.symm.labels x).mp
    refine ⟨d.toFrame,fun _ p => d.route (lab _ p),fun _ _ p => d.leaf (lab _ p),
      fun _ p => d.tip (lab _ p),fun _ _ p q e => f.symm.injective (d.inj (lab _ p) (lab _ q) e)⟩
  refine realize g hn qt ?_ c b
  exact fun t e => m.demand ((h.symm.demands t (qt _ e)).mp (.inl e))

lemma Match.sn (h : Match f P Q) (qt : TableOn Q.2 Q.1)
    (l : ∀ y, y ∈ B ↔ f.symm y ∈ A) (a : SNSet P.2 A) : SNSet Q.2 B := by
  intro t e
  simp only [l]
  exact a _ ((h.symm.demands _ (e.valid qt)).mp e)

lemma Match.dom (h : Match f P Q) (qt : TableOn Q.2 Q.1)
    (l : ∀ y, y ∈ B ↔ f.symm y ∈ A) (a : Dominates P.2 A i) (b : SNSet Q.2 B)
    (sub : B ⊆ Q.1) : Dominates Q.2 B (f i) := by
  have member : f i ∈ B := by rw [l,f.symm_apply_apply];exact a.1
  refine ⟨member,?_⟩
  intro t e v
  have no : ¬ (t.left ∈ B ∧ t.right ∈ B) := by
    rintro ⟨p,q⟩
    rcases v with u|u|u
    · exact u.2.1 q
    · exact u.1 p
    exact u.1 p
  have valid := (b.distinct member e (e.valid qt) no).subset (reduced_sub sub member)
  apply (h.symm.demands _ valid).mpr
  simp only [l] at v
  have eq (x) : f.symm (retract B (f i) x) = retract A i (f.symm x) := by
    by_cases e : x ∈ B <;> simp [retract,← l,e]
  simp only [Triplet.rename,eq]
  exact a.2 _ ((h.symm.demands _ (e.valid qt)).mp e) v

lemma Match.step (h : Match f P Q) (dq : Dense Q.2 Q.1) (s : Reduces P R) :
    ∃ W, Reduces Q W ∧ Match f R W := by
  obtain ⟨A,i,w,rfl⟩ := s.cut
  let B := A.image f
  have lab (x) : x ∈ A ↔ f x ∈ B := by simp [B,f.injective.eq_iff]
  have rev (x) : x ∈ B ↔ f.symm x ∈ A := by simpa using (lab (f.symm x)).symm
  have sub : B ⊆ Q.1 := fun x hx => (h.symm.labels _).mpr (w.sub ((rev _).mp hx))
  have size : 2 ≤ B.card := by simpa [B,card_image_of_injective _ f.injective] using w.size
  have sn := h.sn dq.1 rev w.sn
  have dom := h.dom dq.1 rev w.dom sn sub
  have r : Eligible Q B (f i) :=
    ⟨sub,size,sn,dom,(h.limit w.sub lab).feasible (restricted _ _) ⟨_,dom.1⟩ w.tree⟩
  refine ⟨_,r.step dq,h.limit (reduced_sub w.sub w.dom.1) ?_⟩
  intro x
  simp [← lab,← h.labels,f.injective.eq_iff]

lemma Match.path (h : Match f P Q) (dq : Dense Q.2 Q.1) (s : Path Reduces P R) :
    ∃ W, Path Reduces Q W ∧ Match f R W := by
  induction s with
  | refl => exact ⟨_,.refl,h⟩
  | tail q e ih =>
    obtain ⟨Z,p,b⟩ := ih
    obtain ⟨W,t,d⟩ := b.step (chain_dense dq p) e
    exact ⟨W,.tail p t,d⟩

lemma Match.terminal (h : Match f P Q) (d : Dense P.2 P.1)
    (s : Irreducible P) : Irreducible Q := by
  intro Z e
  obtain ⟨_,r,_⟩ := h.symm.step d e
  exact s _ r

end HybridBudget
