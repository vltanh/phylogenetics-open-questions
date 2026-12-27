module

public import HybridBudget.Paint

set_option autoImplicit false

@[expose] public section

namespace HybridBudget

open Finset Relation

variable {V : Type} {E F R S : V → V → Prop} {a b c x y z u v w ρ : V}
    {L : ℕ → V} {X Y : Finset ℕ} {T : Table} {k r : ℕ} {t : Triplet}
variable {m : ℕ} {A : Fin m → Group} {J I : Finset (Fin m)} {i j l : Fin m}
    {p q s : Fin 3} {M : Network}
variable {C : Fin m → V} {B : ℕ → Fin m}

namespace Share
open Sum Cell

variable {f : Bool → Fin m} {Y : Finset ℕ}

structure Pairing (A : Fin m → Group) (B : ℕ → Fin m)
    (X Y : Finset ℕ) (I : Finset (Fin m)) (f : Bool → Fin m) (idx : ℕ → Fin 3)
    (slot : Fin m → Bool) : Prop extends Stage A B X Y I where
  inj : Function.Injective f
  ports : ∀ i, i ∈ I ↔ ∃ b, f b = i
  at_port : ∀ i ∈ I, f (slot i) = i
  decode : ∀ x ∈ Y, A (B x) (idx x) = x

lemma pairing (h : Hierarchy E ρ C B A X T) (g : Stage A B X Y I) (eq : I.card = 2) :
    ∃ f idx slot, Pairing A B X Y I f idx slot := by
  obtain ⟨i,j,ij,rfl⟩ := card_eq_two.mp eq
  let f (b : Bool) := if b then j else i
  let slot (l : Fin m) := decide (l ≠ i)
  have labels (x : ℕ) : ∃ p, x ∈ Y → A (B x) p = x := by
    by_cases v : x ∈ Y
    · obtain ⟨p,e⟩ := group_cases (h.group (g.sub v))
      exact ⟨p,fun _ => e⟩
    exact ⟨0,fun e => (v e).elim⟩
  choose idx hd using labels
  refine ⟨f,idx,slot,g,?_,?_,?_,hd⟩
  · intro a b
    cases a <;> cases b <;> simp [f,ij,Ne.symm ij]
  · intro l
    simp [Bool.exists_bool,f,eq_comm]
  intro l hl
  simp only [mem_insert,mem_singleton] at hl
  rcases hl with rfl|rfl <;> simp [f,slot,Ne.symm ij]

variable {idx : ℕ → Fin 3} {slot : Fin m → Bool}

def tags (C : Fin m → V) (B : ℕ → Fin m) (I : Finset (Fin m))
    (idx : ℕ → Fin 3) (slot : Fin m → Bool) (x : ℕ) : V ⊕ Cell :=
  if B x ∈ I then inr (tip (slot (B x)) (idx x)) else inl (C (B x))

lemma Pairing.injection (h : Hierarchy E ρ C B A X T) (g : Pairing A B X Y I f idx slot)
    {x y} (px : x ∈ Y) (py : y ∈ Y) (eq : tags C B I idx slot x = tags C B I idx slot y) : x = y := by
  unfold tags at eq
  split at eq <;> split at eq
  next a b =>
    obtain ⟨e,z⟩ := Cell.tip.inj (inr.inj eq)
    have v : B x = B y := (g.at_port _ a).symm.trans ((congrArg f e).trans (g.at_port _ b))
    exact (g.decode x px).symm.trans (by rw [v,z,g.decode y py])
  · contradiction
  · contradiction
  next a b =>
    have v := h.inj (inl.inj eq)
    exact (g.rest px a).trans (by rw [v];exact (g.rest py b).symm)

lemma Pairing.real [Fintype V] (h : Hierarchy E ρ C B A X T)
    (g : Pairing A B X Y I f idx slot) :
    Real (Patch E (C ∘ f)) (inl ρ) (tags C B I idx slot) Y := by
  have base := patch_frame h.frame h.pick (fun b => h.route (f b))
    (fun b => h.sink (f b)) (h.inj.comp g.inj)
  refine ⟨base,?_,?_,?_,fun _ _ p q e => g.injection h p q e⟩
  · intro x _
    unfold tags
    split
    · exact patch_routes (fun b => h.route (f b)) _
    exact path_map (fun _ _ a => .single a) (h.route _)
  · intro x v _
    unfold tags
    split
    · exact tip_sink
    next n =>
      intro e
      cases v with
      | inl v => exact h.sink _ _ e
      | inr v =>
        obtain ⟨i,_,r,_⟩ := base_edge e
        exact n ((g.ports _).mpr ⟨i,(h.inj r).symm⟩)
  intro x _
  unfold tags
  split
  · intro a b p q
    simp only [Inp,Patch] at p q
    exact p.trans q.symm
  exact pure_in h.pick _

lemma Pairing.standard_at (g : Pairing A B X Y I f idx slot) (u : V) (x : ℕ) :
    regular (C ∘ f) u E (tags C B I idx slot x) ↔ Path E u (C (B x)) := by
  unfold tags
  split
  next a =>
    rw [standard_tip,Function.comp_apply,g.at_port _ a]
  exact Iff.rfl

lemma Pairing.macro [Fintype V] (h : Hierarchy E ρ C B A X T)
    (g : Pairing A B X Y I f idx slot)
    (p : Close E (C (B t.left)) (C (B t.right)) (C (B t.out))) :
    Seen (Patch E (C ∘ f)) (tags C B I idx slot) t := by
  obtain ⟨u,a,b,c⟩ := p
  exact (standard _ u _).seen (g.real h).dag
    ((g.standard_at _ _).mpr a) ((g.standard_at _ _).mpr b) (mt (g.standard_at _ _).mp c)

lemma Pairing.meets [Fintype V] (h : Hierarchy E ρ C B A X T)
    (g : Pairing A B X Y I f idx slot) :
    Meets (Patch E (C ∘ f)) (tags C B I idx slot) (restrictTable T Y) := by
  intro t e
  obtain ⟨q,v⟩ := mem_restrict.mp e
  by_cases lr : B t.left = B t.right
  · by_cases lo : B t.left = B t.out
    · have active := g.toStage.index_unique v.1 v.2.1 lr v.2.2.2.1
      have separate (i j) : Path E ((C ∘ f) i) ((C ∘ f) j) ↔ i = j := by
        rw [Function.comp_apply,Function.comp_apply,h.live,g.inj.eq_iff]
      obtain ⟨u,P,mark,col⟩ := internal_cases E _ separate (slot (B t.left)) (idx t.out)
      have good (x) (px : x ∈ Y) (ex : B t.left = B x) (n : x ≠ t.out) :
          P (tags C B I idx slot x) := by
        have d : idx x ≠ idx t.out := by
          intro eq
          exact n ((g.decode x px).symm.trans (by rw [← ex,lo,eq,g.decode _ v.2.2.1]))
        rw [tags,← ex,ite_eq_left active]
        exact (col _).mpr d
      apply mark.seen (g.real h).dag (good _ v.1 rfl v.2.2.2.2.1)
        (good _ v.2.1 lr v.2.2.2.2.2)
      rw [tags,← lo,ite_eq_left active,col]
      exact fun p => p rfl
    apply g.macro h
    rw [← lr]
    exact ⟨_,.refl,.refl,mt (h.live _).mp lo⟩
  exact g.macro h ((h.read _ (v.subset g.sub) lr).mp (.inl q)).2.2

end Share

lemma Stage.pair [Fintype V] (h : Hierarchy E ρ C B A X T)
    (g : Stage A B X Y I) (eq : I.card = 2) : Feasible Y (restrictTable T Y) 3 3 := by
  obtain ⟨f,idx,slot,d⟩ := Share.pairing h g eq
  obtain ⟨i,p⟩ := card_pos.mp (show 0 < I.card by omega)
  have cost := Share.patch_mass h.pick (C ∘ f)
  exact realize (d.real h) ⟨A i 0,g.leaf p _⟩ (restricted _ _) (d.meets h) (cap_of_mass cost) cost

end HybridBudget
