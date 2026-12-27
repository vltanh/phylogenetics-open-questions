module

public import CuttableEncoding.Cyclic

set_option autoImplicit false

@[expose] public section

namespace CuttableEncodingProof

open CuttableEncoding

variable {V : Type} {K J : Graph V} {P : V → Prop} {x y z : V}

def Within (K : Graph V) (P : V → Prop) (x y : V) : Prop :=
  ∃ p : (simple K).Walk x y, ∀ v ∈ p.support, P v

lemma Within.edge (h : K.Adj x y) (hx : P x) (hy : P y) : Within K P x y := by
  change (simple K).Adj x y at h
  exact ⟨.cons h .nil,by simp [hx,hy]⟩

lemma Within.trans (p : Within K P x y) (q : Within K P y z) : Within K P x z := by
  obtain ⟨p,h⟩ := p
  obtain ⟨q,k⟩ := q
  refine ⟨p.append q,fun v hv => ?_⟩
  rw [SimpleGraph.Walk.support_append,List.mem_append] at hv
  exact hv.elim (h v) (fun e => k v (List.tail_subset _ e))

lemma Within.symm (h : Within K P x y) : Within K P y x := by
  obtain ⟨p,h⟩ := h
  refine ⟨p.reverse,fun v hv => h v ?_⟩
  simpa using hv

lemma Within.toPath (h : Within K P x y) :
    ∃ w, SimplePath K.Adj x y w ∧ ∀ v ∈ w, P v := by
  classical
  obtain ⟨p,hp⟩ := h
  exact ⟨p.bypass.support,⟨list_walk _,p.bypass.isPath_def.mp p.bypass_isPath⟩,
    fun v hv => hp v (p.support_bypass_subset_support hv)⟩

lemma substitute (p : (simple K).Walk x y) (hp : ∀ v ∈ p.support, P v)
    (h : ∀ u v, P u → P v → K.Adj u v → Within J P u v) : Within J P x y := by
  induction p with
  | nil => exact ⟨.nil,hp⟩
  | @cons a b c e p ih =>
    have hq : ∀ v ∈ p.support, P v := fun _ hv => hp _ (List.mem_cons_of_mem _ hv)
    exact (h a b (hp _ (by simp)) (hq _ p.start_mem_support) e).trans (ih hq)

lemma avoid_substitute {w : List V} (p : Walk K.Adj x y w) (hp : ∀ v ∈ w, P v)
    (h : ∀ u v, P u → P v → K.Adj u v → Within J P u v) :
    ∃ t, SimplePath J.Adj x y t ∧ ∀ v ∈ t, P v := by
  obtain ⟨path,rfl⟩ := sg_walk (G := simple K) p
  clear p
  exact (substitute path hp h).toPath

lemma walk_constant {w : List V} (p : Walk K.Adj x y w) (prop : V → Prop)
    (constant : ∀ u ∈ w, ∀ v ∈ w, K.Adj u v → (prop u ↔ prop v)) :
    ∀ v ∈ w, prop v ↔ prop x := by
  obtain ⟨path,rfl⟩ := sg_walk (G := simple K) p
  clear p
  induction path with
  | nil => simp
  | @cons a b c e p ih =>
    have sub : p.support ⊆ a :: p.support := List.subset_cons_of_subset _ (List.Subset.refl _)
    have eq := constant a (by simp) b (sub p.start_mem_support) e
    intro v hv
    rcases List.mem_cons.mp hv with rfl|h
    · exact Iff.rfl
    exact (ih (fun u hu t ht => constant u (sub hu) t (sub ht)) v h).trans eq.symm

namespace Wheel

variable {s : ℕ} {choice : Bool} {a : Fin 4}

def onSide (a : Fin 4) : Wheel s → Prop
  | .port b _ | .leaf b _ => a = b
  | .hub _ => False

lemma side_constant {x y : Wheel s} (hx : x ≠ hub a) (hx' : x ≠ hub (a+1))
    (hy : y ≠ hub a) (hy' : y ≠ hub (a+1)) (e : (wheel s choice).Adj x y) :
    onSide a x ↔ onSide a y := by
  cases x <;> cases y <;> simp [wheel,ring,chord,onSide] at * <;> grind

lemma side_prefix {Q : Wheel s → Prop} (i : Fin (s+2)) (h0 : Q (hub a))
    (ok : ∀ j, Q (port a j)) : Within (base s) Q (hub a) (port a i) := by
  obtain ⟨n,hn⟩ := i
  induction n with
  | zero => exact Within.edge (Or.inl ⟨rfl,rfl⟩) h0 (ok _)
  | succ n ih =>
    have hi : n < s+2 := by omega
    exact (ih hi).trans (Within.edge ⟨rfl,Or.inl rfl⟩ (ok _) (ok _))

lemma along {Q : Wheel s → Prop} (h0 : Q (hub a)) (h1 : Q (hub (a+1)))
    (ok : ∀ j, Q (port a j)) : Within (base s) Q (hub a) (hub (a+1)) := by
  exact (side_prefix (Fin.last _) h0 ok).trans
    (Within.edge (Or.inr ⟨rfl,rfl⟩) (ok _) h1)

lemma loop_four : ∀ a : Fin 4, a+1+1+1+1 = a := by decide

lemma hub_route (s : ℕ) (a b : Fin 4) :
    (simple (base s)).Reachable (hub a) (hub b) := by
  have step (i : Fin 4) : (simple (base s)).Reachable (hub i) (hub (i+1)) := by
    obtain ⟨p,_⟩ := along (s := s) (a := i) (Q := fun _ => True) trivial trivial (fun _ => trivial)
    exact p.reachable
  have forms : ∀ i j : Fin 4, j = i ∨ j = i+1 ∨ j = i+1+1 ∨ j = i+1+1+1 := by decide
  rcases forms a b with rfl|rfl|rfl|rfl
  · exact .refl _
  · exact step _
  · exact (step _).trans (step _)
  exact ((step _).trans (step _)).trans (step _)

lemma ring_connected (s : ℕ) : Connected (base s).Adj := by
  have fromPort (a : Fin 4) (i : Fin (s+2)) :
      (simple (base s)).Reachable (hub 0) (port a i) := by
    obtain ⟨p,_⟩ := side_prefix (a := a) (Q := fun _ => True) i trivial (fun _ => trivial)
    exact (hub_route s 0 a).trans p.reachable
  have reach (v : Wheel s) : (simple (base s)).Reachable (hub 0) v := by
    cases v with
    | hub a => exact hub_route _ _ _
    | port a i => exact fromPort _ _
    | leaf a i =>
      have adj : (simple (base s)).Adj (port a i) (leaf a i) := ⟨rfl,rfl⟩
      exact (fromPort a i).trans adj.reachable
  exact fun u v => (reach_iff (G := simple (base s))).mpr ((reach u).symm.trans (reach v))

lemma wheel_binary (s : ℕ) (choice : Bool) : Binary (wheel s choice).Adj (label s) := by
  refine ⟨?_,?_,?_⟩
  · intro x y
    obtain ⟨w,wx,wy,p⟩ := ring_connected s x y
    exact ⟨w,wx,wy,p.imp (fun _ _ h => Or.inl h)⟩
  · rintro _ ⟨⟨a,i⟩,rfl⟩
    exact ⟨{port a i},fun b => Finset.mem_singleton.trans (leaf_adj choice a i b).symm,
      Finset.card_singleton _⟩
  · intro v hn
    cases v with
    | hub a => exact hub_degree choice a
    | port a i => exact port_degree choice a i
    | leaf a i => exact (hn ⟨(a,i),rfl⟩).elim

lemma reroute {x y : Wheel s} {w : List (Wheel s)} (h : Walk (wheel s choice).Adj x y w)
    (ha : hub a ∉ w) (hb : hub (a+1) ∉ w) :
    Within (base s) (fun u => u ∉ w) (hub a) (hub (a+1)) := by
  have side := walk_constant h (onSide a) (fun u hu v hv => side_constant
    (fun e => ha (e ▸ hu)) (fun e => hb (e ▸ hu)) (fun e => ha (e ▸ hv))
    (fun e => hb (e ▸ hv)))
  by_cases hx : onSide a x
  · have off (u : Wheel s) (hu : ¬onSide a u) : u ∉ w :=
      fun e => hu ((side u e).mpr hx)
    have run (i : Fin 4) (hi : a ≠ i) :
        Within (base s) (fun u => u ∉ w) (hub i) (hub (i+1)) :=
      along (off _ id) (off _ id) (fun _ => off _ hi)
    have neq : ∀ i : Fin 4, i ≠ i+1 ∧ i ≠ i+1+1 ∧ i ≠ i+1+1+1 := by decide
    obtain ⟨h1,h2,h3⟩ := neq a
    have p := ((run _ h1).trans (run _ h2)).trans (run _ h3)
    rw [loop_four] at p
    exact p.symm
  exact along ha hb (fun _ he => hx ((side _ he).mp rfl))

lemma detours {x y : Wheel s} {w : List (Wheel s)} (h : Walk (wheel s choice).Adj x y w)
    (u v : Wheel s) (hu : u ∉ w) (hv : v ∉ w) (adj : (wheel s choice).Adj u v) :
    Within (base s) (fun z => z ∉ w) u v := by
  rcases adj with e|e
  · exact Within.edge e hu hv
  cases u <;> cases v <;> simp [chord] at e
  subst_vars
  rename_i a
  rcases mate_side choice a with ha|ha
  · rw [ha] at hv ⊢
    exact reroute h hu hv
  · have p := reroute h hv (show hub (mate choice a+1) ∉ w from ha ▸ hu)
    rw [← ha] at p
    exact p.symm

lemma ring_displays (s : ℕ) (choice : Bool) (t : Fin 4 ↪ Taxa s) :
    DisplaysSplit (wheel s choice).Adj (label s) t ↔
      DisplaysSplit (base s).Adj (label s) t := by
  constructor
  · rintro ⟨p,q,hp,hq,apart⟩
    obtain ⟨p',hp',ha⟩ := avoid_substitute hp.1 apart (detours hq.1)
    have h0 : Walk (wheel s choice).Adj ((label s) (t 0)) ((label s) (t 1)) p' :=
      ⟨hp'.1.1,hp'.1.2.1,hp'.1.2.2.imp (fun _ _ h => Or.inl h)⟩
    obtain ⟨q',hq',hb⟩ := avoid_substitute hq.1
      (fun v (hv : v ∈ q) he => ha v he hv) (detours h0)
    exact ⟨p',q',hp',hq',fun v hv he => hb v he hv⟩
  · rintro ⟨p,q,hp,hq,apart⟩
    exact ⟨p,q,⟨⟨hp.1.1,hp.1.2.1,hp.1.2.2.imp (fun _ _ h => Or.inl h)⟩,hp.2⟩,
      ⟨⟨hq.1.1,hq.1.2.1,hq.1.2.2.imp (fun _ _ h => Or.inl h)⟩,hq.2⟩,apart⟩

end Wheel

end CuttableEncodingProof
