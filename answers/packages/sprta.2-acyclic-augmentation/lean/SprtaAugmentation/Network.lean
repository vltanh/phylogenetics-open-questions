module

public import SprtaAugmentation.NetworkDefs
public import SprtaAugmentation.Main

@[expose] public section

namespace SprtaAugmentation

variable {N A E : Type*}

theorem Ready.enlarge {P Q : N → Prop} {g : List (Gate N)}
    (h : Ready P g) (sub : ∀ i, P i → Q i) : Ready Q g := by
  induction g generalizing P Q with
  | nil => trivial
  | cons a g ih => exact ⟨fun i hi => sub i (h.1 i hi),
      ih h.2 (fun i hx => hx.imp (sub i) id)⟩

theorem Ready.concat {P : N → Prop} {g h : List (Gate N)}
    (hg : Ready P g) (hh : Ready (grow P g) h) : Ready P (g ++ h) := by
  induction g generalizing P with
  | nil => exact hh.enlarge fun i hi => by simpa [grow] using hi
  | cons a g ih =>
    refine ⟨hg.1, ih hg.2 (hh.enlarge fun i hi => ?_)⟩
    simpa [grow, or_assoc] using hi

theorem Ready.seq {P : N → Prop} {g h : List (Gate N)}
    (hg : Ready P g) (hh : Ready P h) : Ready P (g ++ h) := by
  exact hg.concat (hh.enlarge fun _ h => .inl h)

theorem Arc.target {g : List (Gate N)} {x y : N} (a : Arc g x y) :
    y ∈ g.map Gate.key := by
  obtain ⟨u, hu, rfl, _⟩ := a
  exact List.mem_map_of_mem hu

theorem free_walk {g : List (Gate N)} {a : Gate N} {P : N → Prop}
    (ha : ∀ i, a.fromNode i → P i) (fresh : ∀ i ∈ (a :: g).map Gate.key, ¬P i)
    {x y : N} (w : Walk (Arc (a :: g)) x y) (hx : ¬P x) :
    Walk (Arc g) x y := by
  induction w with
  | nil => exact .nil _
  | @cons x y z r _ ih =>
    apply Walk.cons (y := y) _ (ih (fresh _ r.target))
    obtain ⟨b, hb, rfl, hin⟩ := r
    rcases List.mem_cons.mp hb with rfl | hb
    · exact False.elim (hx (ha x hin))
    · exact ⟨_, hb, rfl, hin⟩

theorem ready_acyclic {P : N → Prop} (g : List (Gate N))
    (ready : Ready P g) (fresh : ∀ i ∈ g.map Gate.key, ¬P i)
    (unique : (g.map Gate.key).Nodup) : Acyclic (Arc g) := by
  induction g generalizing P with
  | nil =>
    intro x y h
    obtain ⟨_, h, _⟩ := h
    contradiction
  | cons a g ih =>
    obtain ⟨ha, hr⟩ := ready
    obtain ⟨hna, un⟩ := List.nodup_cons.mp unique
    have ac := ih hr (fun i hi b => b.elim (fresh i (List.mem_cons_of_mem _ hi))
      (fun e => hna (e ▸ hi))) un
    intro x y h w
    have k := free_walk ha fresh w (fresh y h.target)
    have nx : ¬P x := by
      cases w with
      | nil => exact fresh _ h.target
      | cons hxy r =>
        have ending : ∀ {u v}, Walk (Arc (a :: g)) u v →
            u ∈ (a :: g).map Gate.key → v ∈ (a :: g).map Gate.key := by
          intro u v s
          induction s with
          | nil => exact id
          | cons b _ j => exact fun _ => j b.target
        exact fresh _ (ending r hxy.target)
    obtain ⟨b, hb, rfl, hin⟩ := h
    rcases List.mem_cons.mp hb with rfl | hb
    · exact nx (ha _ hin)
    · exact ac ⟨b, hb, rfl, hin⟩ k

open Node

theorem chain_keys (f : E → N) (g : E → Option N) (p : N) (s : List E) :
    (cascade f g p s).map Gate.key = s.map f := by
  induction s generalizing p with
  | nil => rfl
  | cons e s ih => simp [cascade, ih]

theorem chain_ready (P : N → Prop) (f : E → N) (g : E → Option N)
    (p z : N) (s : List E) (hp : P p)
    (hg : ∀ e ∈ s, ∀ i, g e = some i → P i) :
    Ready P (cascade f g p s ++ [⟨z, endAt f p s, none⟩]) := by
  induction s generalizing P p with
  | nil =>
    exact ⟨fun i hi => hi.elim (fun h => h.symm ▸ hp) (fun h => by cases h), trivial⟩
  | cons e es ih =>
    exact ⟨fun i hi => hi.elim (fun h => h.symm ▸ hp) (hg e (by simp) i),
      ih _ _ (.inr rfl) (fun j hj i b => .inl (hg j (by simp [hj]) i b))⟩

theorem first_leaf (t : Tree A E) : t.first ∈ t.leaves := by
  induction t with
  | tip => simp [Tree.first, Tree.leaves]
  | fork x h s l r il ir => exact List.mem_append.mpr (.inl il)

theorem upper_ready (P : Node A E → Prop) (p : Node A E) (t : Tree A E) (hp : P p) :
    Ready P (t.upper p) ∧
    (∀ z ∈ t.leaves, up z ∈ (t.upper p).map Gate.key) ∧
    (∀ e ∈ t.outputs, tail e ∈ (t.upper p).map Gate.key) := by
  have hready : ∀ s x, Ready P (high p s x) :=
    fun s x => chain_ready _ _ _ _ _ _ hp (by simp)
  induction t generalizing p P with
  | tip x h s =>
    exact ⟨hready s x, by simp [Tree.leaves, Tree.upper, high],
      fun e he => by simp [Tree.upper, high, chain_keys, Tree.outputs] at *; exact he⟩
  | fork x h s l r il ir =>
    have hmem : grow P (high p s x) (up x) := by simp [grow, high]
    obtain ⟨al, bl, cl⟩ := il _ _ hmem (fun s x =>
      chain_ready _ _ _ _ _ _ hmem (by simp))
    obtain ⟨ar, br, cr⟩ := ir _ _ hmem (fun s x =>
      chain_ready _ _ _ _ _ _ hmem (by simp))
    rw [Tree.upper, List.append_assoc]
    refine ⟨(hready s x).concat (al.seq ar), ?_, ?_⟩
    · intro z hz
      simp only [List.map_append, List.mem_append]
      exact .inr ((List.mem_append.mp hz).imp (bl z) (br z))
    · intro e he
      simp only [List.map_append, List.mem_append]
      simp only [Tree.outputs, List.mem_append] at he
      rcases he with (b|b)|b
      · left
        simp [high, chain_keys, b]
      · exact .inr (.inl (cl _ b))
      · exact .inr (.inr (cr _ b))

theorem lower_ready (P : Node A E → Prop) (p : Node A E) (t : Tree A E) (hp : P p)
    (leaves : ∀ z ∈ t.leaves, P (up z)) (inputs : ∀ e ∈ t.inputs, P (tail e)) :
    Ready P (t.lower p) := by
  induction t generalizing P p with
  | tip x h s =>
    refine chain_ready _ _ _ _ _ _ hp ?_
    intro e he i hi
    cases hi
    exact inputs _ he
  | fork x h s l r il ir =>
    simp only [Tree.inputs, List.mem_append] at inputs
    simp only [Tree.leaves, List.mem_append] at leaves
    have hr : Ready P (deep p h x) := by
      refine chain_ready _ _ _ _ _ _ hp ?_
      intro e he i hi
      cases hi
      exact inputs _ (.inl (.inl he))
    have ha : grow P (deep p h x) (low x) := by simp [grow, deep]
    have left := il _ _ ha (fun z hz => .inl (leaves _ (.inl hz)))
      (fun e he => .inl (inputs _ (.inl (.inr he))))
    have hmid : Ready (grow P (deep p h x)) [⟨mid x, up r.first, some (low x)⟩] := by
      refine ⟨fun i hi => ?_, trivial⟩
      rcases hi with h|h
      · rw [h]
        exact .inl (leaves _ (.inr (first_leaf _)))
      · cases h
        exact ha
    rw [Tree.lower, List.append_assoc, List.append_assoc]
    apply hr.concat
    apply left.seq
    apply hmid.concat
    exact ir _ _ (.inr (List.mem_cons_self ..))
      (fun z hz => .inl (.inl (leaves _ (.inr hz))))
      (fun e he => .inl (.inl (inputs _ (.inr he))))

theorem keys_no_stem (p : Node A E) (t : Tree A E) :
    stem ∉ (t.upper p).map Gate.key ∧ stem ∉ (t.lower p).map Gate.key := by
  induction t generalizing p with
  | tip =>
    simp [Tree.upper, Tree.lower, high, deep, chain_keys]
  | fork x h s l r il ir =>
    simp [Tree.upper, Tree.lower, high, deep, chain_keys, (il _).1, (il _).2,
      (ir _).1, (ir _).2]

/-- `thm:network` The planted network has no directed cycle. -/
theorem network_acyclic (t : Tree A E) (ok : t.indexed) : Acyclic (Arc t.script) := by
  obtain ⟨h, leaves, tails⟩ := upper_ready (fun i => i = stem) stem t rfl
  have ready : Ready (fun i => i = stem) t.script :=
    h.concat (lower_ready _ _ _ (.inr (leaves _ (first_leaf _)))
      (fun z hz => .inr (leaves _ hz)) (fun e he => .inr (tails _ (ok.2.mem_iff.mp he))))
  apply ready_acyclic _ ready _ ok.1
  rintro _ hi rfl
  simp [Tree.script, (keys_no_stem stem t).1, (keys_no_stem (up t.first) t).2] at hi

end SprtaAugmentation
