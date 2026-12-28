module

public import HybridBudget.Stage

set_option autoImplicit false

@[expose] public section

namespace HybridBudget

open Finset Relation

variable {V : Type} {E F R S : V → V → Prop} {a b c x y z u v w ρ : V}
    {L : ℕ → V} {X Y : Finset ℕ} {T : Table} {k r : ℕ} {t : Triplet}

structure Marker (E : V → V → Prop) (u : V) (P : V → Prop) : Prop where
  root : P u
  step : ∀ v, v ≠ u → (P v ∨ ∃ a, E a v) → ∃ a, E a v ∧ (P a ↔ P v)

lemma clade_marker (E : V → V → Prop) (u : V) : Marker E u (Path E u) := by
  refine ⟨.refl,?_⟩
  intro v ne e
  by_cases p : Path E u v
  · rcases p.cases_tail with eq|⟨a,q,t⟩
    · exact (ne eq).elim
    exact ⟨a,t,fun _ => .tail q t,fun _ => q⟩
  obtain ⟨a,t⟩ := e.resolve_left p
  exact ⟨a,t,fun q => .tail q t,fun q => (p q).elim⟩

lemma Marker.seen [Fintype V] {P : V → Prop} (g : Free E) (h : Marker E u P)
    (a : P (L t.left)) (b : P (L t.right)) (c : ¬ P (L t.out)) : Seen E L t := by
  let D (x y : V) := E x y ∧ (y = u ∨ (P x ↔ P y))
  obtain ⟨S,s⟩ := exists_sel D
  have covers {v} (e : P v ∨ ∃ a, E a v) (ne : v ≠ u) : ∃ a, S a v := by
    obtain ⟨a,f,r⟩ := h.step v ne e
    exact s.enter (show D a v from ⟨f,.inr r⟩)
  have q : Sel E S := by
    refine ⟨fun _ _ e => (s.sub e).1,?_,s.one⟩
    intro v w e
    by_cases eq : w = u
    · exact s.enter (show D v w from ⟨e,.inl eq⟩)
    exact covers (.inr ⟨v,e⟩) eq
  have reach {v} (p : P v) : Path S u v := by
    induction eq : depth E v using Nat.strong_induction_on generalizing v with
    | ind n ih =>
      by_cases ne : v = u
      · rw [ne]
      obtain ⟨a,e⟩ := covers (.inl p) ne
      exact .tail (ih _ (eq ▸ depth_inc g (q.sub e))
        (((s.sub e).2.resolve_left ne).mpr p) rfl) e
  have marked {v} (p : Path S u v) : P v := by
    induction p with
    | refl => exact h.root
    | tail _ e ih =>
      exact (s.sub e).2.elim (fun z => z.symm ▸ h.root) (fun r => r.mp ih)
  exact ⟨S,q,u,reach a,reach b,fun p => c (marked p)⟩

namespace Share

open Sum

inductive Cell
  | fork (i k : Bool)
  | gate
  | hub
  | sel (i : Bool)
  | tip (i : Bool) (p : Fin 3)
  deriving Fintype, DecidableEq

open Cell

variable {D : Bool → V}

def branch (i : Bool) (p : Fin 3) : Cell :=
  if p = 0 then fork i false else if p = 1 then fork i true else sel i

def Patch (E : V → V → Prop) (D : Bool → V) :
    V ⊕ Cell → V ⊕ Cell → Prop
  | inl u, inl v => E u v
  | inr _, inl _ => False
  | a, inr (fork i _) => a = inl (D i)
  | a, inr gate => a = inr (fork false true) ∨ a = inr (fork true true)
  | a, inr hub => a = inr gate
  | a, inr (sel i) => a = inr (fork i false) ∨ a = inr hub
  | a, inr (tip i p) => a = inr (branch i p)

def age : Cell → ℕ
  | fork _ _ => 1
  | gate => 2
  | hub => 3
  | sel _ => 4
  | tip _ _ => 5

lemma pure_in (s : Sel E E) (v : V) : One (Inp (Patch E D) (inl v)) := by
  rintro (a|a) (b|b) p q <;> simp only [Inp,Patch] at *
  exact congrArg _ (s.one p q)

lemma patch_free [Fintype V] (g : Frame E ρ) (D : Bool → V) : Free (Patch E D) := by
  apply increasing_free (Sum.elim (depth E) (fun a => Fintype.card V + age a))
  rintro (u|u) (v|v) p
  · exact depth_inc g.dag p
  · have le : depth E u ≤ Fintype.card V := card_le_univ _
    have q : 0 < age v := by cases v <;> simp [age]
    simp only [Sum.elim_inl,Sum.elim_inr];omega
  · exact False.elim p
  simp only [Sum.elim_inr,Nat.add_lt_add_iff_left]
  cases v <;> simp only [Patch,Sum.inr.injEq,Sum.inr_ne_inl] at p
  · rcases p with rfl|rfl <;> decide
  · subst u;decide
  · rcases p with rfl|rfl <;> simp [age]
  next i q =>
    subst u
    unfold branch
    split <;> (try split) <;> simp [age]

lemma patch_routes (p : ∀ i, Path E ρ (D i)) (v : Cell) :
    Path (Patch E D) (inl ρ) (inr v) := by
  have forked (i k) : Path (Patch E D) (inl ρ) (inr (fork i k)) :=
    .tail (path_map (f:=inl) (fun _ _ e => .single e) (p i)) rfl
  have middle : Path (Patch E D) (inl ρ) (inr gate) := .tail (forked false true) (.inl rfl)
  have picked (i) : Path (Patch E D) (inl ρ) (inr (sel i)) := .tail (forked i false) (.inl rfl)
  cases v with
  | fork i k => exact forked i k
  | gate => exact middle
  | hub => exact .tail middle rfl
  | sel i => exact picked i
  | tip i q =>
    refine .tail (b:=inr (branch i q)) ?_ rfl
    unfold branch
    split
    · exact forked _ _
    split
    · exact forked _ _
    exact picked _

lemma patch_join (s : Sel E E) {v : V ⊕ Cell} (j : Join (Patch E D) v) :
    v = inr gate ∨ v = inr (sel false) ∨ v = inr (sel true) := by
  cases v with
  | inl v => exact (j (pure_in s v)).elim
  | inr v =>
    cases v with
    | gate => exact .inl rfl
    | sel i => cases i <;> simp
    | _ => exact (j (by intro a b p q;simp only [Inp,Patch] at p q;exact p.trans q.symm)).elim

lemma patch_pin (s : Sel E E) (v : V ⊕ Cell) : Two (Inp (Patch E D) v) := by
  by_cases j : Join (Patch E D) v
  · rcases patch_join s j with rfl|rfl|rfl
    · exact pair_two (inr (fork false true)) (inr (fork true true)) (fun _ p => by simpa only [Inp,Patch] using p)
    · exact pair_two (inr (fork false false)) (inr hub) (fun _ p => by simpa only [Inp,Patch] using p)
    exact pair_two (inr (fork true false)) (inr hub) (fun _ p => by simpa only [Inp,Patch] using p)
  exact one_two (not_not.mp j)

lemma patch_mass [Fintype V] (s : Sel E E) (D : Bool → V) : mass (Patch E D) ≤ 3 := by
  classical
  have sub : joins (Patch E D) ⊆ {inr gate,inr (sel false),inr (sel true)} := by
    intro v e
    simpa only [mem_insert,mem_singleton] using patch_join s (mem_joins.mp e)
  exact (card_le_card sub).trans (by simp)

lemma branch_class (i : Bool) (p : Fin 3) :
    (p = 0 ∧ branch i p = fork i false) ∨ (p = 1 ∧ branch i p = fork i true) ∨
    (p = 2 ∧ branch i p = sel i) := by
  by_cases a : p = 0
  · subst p;simp [branch]
  by_cases b : p = 1
  · subst p;simp [branch]
  have e : p = 2 := by omega
  exact .inr (.inr ⟨e,by simp [branch,a,b]⟩)

lemma fork_next {v : V ⊕ Cell} {i k : Bool} (e : Patch E D (inr (fork i k)) v) :
    v = inr (tip i (if k then 1 else 0)) ∨ v = inr (if k then gate else sel i) := by
  cases v with
  | inl v => exact False.elim e
  | inr v =>
    cases v <;> simp [Patch] at e
    · rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp
    · obtain ⟨rfl,rfl⟩ := e;simp
    next j p =>
      rcases branch_class j p with ⟨rfl,q⟩|⟨rfl,q⟩|⟨rfl,q⟩ <;> rw [q] at e <;> simp at e
      all_goals obtain ⟨rfl,rfl⟩ := e;simp

lemma gate_next {v : V ⊕ Cell} (e : Patch E D (inr gate) v) :
    v = inr hub := by
  cases v with
  | inl v => exact False.elim e
  | inr v =>
    cases v <;> simp [Patch] at e ⊢
    next j p =>
      rcases branch_class j p with ⟨rfl,q⟩|⟨rfl,q⟩|⟨rfl,q⟩ <;> rw [q] at e <;> contradiction

lemma hub_next {v : V ⊕ Cell} (e : Patch E D (inr hub) v) :
    v = inr (sel false) ∨ v = inr (sel true) := by
  cases v with
  | inl v => exact False.elim e
  | inr v =>
    cases v <;> simp [Patch] at e ⊢
    next j p =>
      rcases branch_class j p with ⟨rfl,q⟩|⟨rfl,q⟩|⟨rfl,q⟩ <;> rw [q] at e <;> contradiction

lemma sel_next {v : V ⊕ Cell} {i : Bool} (e : Patch E D (inr (sel i)) v) :
    v = inr (tip i 2) := by
  cases v with
  | inl v => exact False.elim e
  | inr v =>
    cases v <;> simp [Patch] at e
    next j p =>
      rcases branch_class j p with ⟨rfl,q⟩|⟨rfl,q⟩|⟨rfl,q⟩ <;> rw [q] at e <;> simp at e
      subst j;rfl

lemma tip_sink {v : V ⊕ Cell} {i : Bool} {p : Fin 3} : ¬ Patch E D (inr (tip i p)) v := by
  intro e
  cases v with
  | inl v => exact False.elim e
  | inr v =>
    cases v <;> simp [Patch] at e
    next j q =>
      rcases branch_class j q with ⟨rfl,z⟩|⟨rfl,z⟩|⟨rfl,z⟩ <;> rw [z] at e <;> contradiction

lemma base_edge {c : Cell} (e : Patch E D (inl u) (inr c)) :
    ∃ i k, u = D i ∧ c = fork i k := by
  cases c <;> simp [Patch] at e
  next i k => exact ⟨i,k,e,rfl⟩

lemma patch_frame [Fintype V] (g : Frame E ρ) (s : Sel E E)
    (p : ∀ i, Path E ρ (D i)) (sink : ∀ i u, ¬ E (D i) u) (d : Function.Injective D) :
    Frame (Patch E D) (inl ρ) := by
  refine ⟨patch_free g D,?_,patch_pin s,?_,?_⟩
  · rintro (u|u) (v|v) e
    · exact path_map (fun _ _ a => .single a) (g.start (show E u v from e))
    · obtain ⟨i,_,rfl,_⟩ := base_edge e
      exact path_map (fun _ _ a => .single a) (p i)
    all_goals exact patch_routes p _
  · rintro (u|u)
    · by_cases h : ∃ i, u = D i
      · obtain ⟨i,rfl⟩ := h
        apply pair_two (inr (fork i false)) (inr (fork i true))
        rintro (v|v) e
        · exact (sink i v e).elim
        obtain ⟨j,k,b,rfl⟩ := base_edge e
        obtain rfl := d b
        cases k <;> simp
      have only {v} (e : Patch E D (inl u) v) : ∃ w, v = inl w ∧ E u w := by
        cases v with
        | inl w => exact ⟨w,rfl,e⟩
        | inr w =>
          obtain ⟨i,_,b,_⟩ := base_edge e
          exact (h ⟨i,b⟩).elim
      intro a b c e f l ne
      obtain ⟨x,rfl,xp⟩ := only e
      obtain ⟨y,rfl,yp⟩ := only f
      obtain ⟨z,rfl,zp⟩ := only l
      exact (g.pout _ xp yp zp (fun q => ne (congrArg inl q))).imp
        (congrArg inl) (congrArg inl)
    cases u with
    | fork _ _ => exact pair_two _ _ (fun _ e => fork_next e)
    | gate => exact one_two (fun _ _ a b => (gate_next a).trans (gate_next b).symm)
    | hub => exact pair_two _ _ (fun _ e => hub_next e)
    | sel _ => exact one_two (fun _ _ a b => (sel_next a).trans (sel_next b).symm)
    | tip _ _ => exact one_two (fun _ _ a _ => (tip_sink a).elim)
  intro v j
  rcases patch_join s j with rfl|rfl|rfl
  · exact fun _ _ a b => (gate_next a).trans (gate_next b).symm
  all_goals exact fun _ _ a b => (sel_next a).trans (sel_next b).symm

end Share

end HybridBudget
