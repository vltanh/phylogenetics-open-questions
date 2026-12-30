module

public import SprtaAugmentation.NetworkDefs

@[expose] public section

namespace SprtaAugmentation

variable {N A E : Type*}

theorem bag_append (f : A → N) (s t : List A) : bag f (s ++ t) = bag f s + bag f t := by
  simp [bag]

theorem bag_cons (f : A → N) (x : A) (s : List A) : bag f (x :: s) = {f x} + bag f s := by
  simp [bag]

theorem bag_nil (f : A → N) : bag f [] = 0 := by rfl

theorem sources_append (s t : List (Gate N)) :
    sources (s ++ t) = sources s + sources t := by simp [sources]

theorem merges_append (s t : List (Gate N)) :
    mergesAt (s ++ t) = mergesAt s + mergesAt t := by simp [mergesAt]

theorem sources_one (i j : N) :
    sources [⟨i,j,none⟩] = 0 ∧ mergesAt [⟨i,j,none⟩] = 0 := by exact ⟨rfl, rfl⟩

theorem sources_pair (i j k : N) :
    sources [⟨i,j,some k⟩] = ({k} : Multiset N) ∧
    mergesAt [⟨i,j,some k⟩] = ({i} : Multiset N) := by exact ⟨rfl, rfl⟩

open Node

theorem high_arity (p : Node A E) (x : A) (s : List E) :
    bag Gate.key (high p s x) = {up x} + bag tail s ∧
    parents (high p s x) = {p} + bag tail s ∧
    sources (high p s x) = 0 ∧ mergesAt (high p s x) = 0 := by
  induction s generalizing p with
  | nil => exact ⟨rfl, rfl, rfl, rfl⟩
  | cons e s ih =>
    obtain ⟨a, b, c, d⟩ := ih (tail e)
    rw [show high p (e :: s) x = [⟨tail e, p, none⟩] ++ high (tail e) s x from rfl]
    unfold parents at b ⊢
    simp only [bag_append, bag_cons, bag_nil, add_zero, a, b, sources_append,
      merges_append, c, d, (sources_one _ _).1, (sources_one _ _).2, and_true]
    ac_rfl

theorem deep_arity (p : Node A E) (x : A) (h : List E) :
    bag Gate.key (deep p h x) = {low x} + bag head h ∧
    parents (deep p h x) = {p} + bag head h ∧
    sources (deep p h x) = bag tail h ∧ mergesAt (deep p h x) = bag head h := by
  induction h generalizing p with
  | nil => exact ⟨rfl, rfl, rfl, rfl⟩
  | cons e s ih =>
    obtain ⟨a, b, c, d⟩ := ih (head e)
    rw [show deep p (e :: s) x =
      [⟨head e, p, some (tail e)⟩] ++ deep (head e) s x from rfl]
    unfold parents at b ⊢
    simp only [bag_append, bag_cons, bag_nil, add_zero, a, b, sources_append,
      merges_append, c, d, (sources_pair _ _ _).1, (sources_pair _ _ _).2, and_true]
    ac_rfl

theorem upper_arity (p : Node A E) (t : Tree A E) :
    bag Gate.key (t.upper p) = bag up t.forks + bag up t.leaves + bag tail t.outputs ∧
    parents (t.upper p) = {p} + bag up t.forks + bag up t.forks + bag tail t.outputs ∧
    sources (t.upper p) = 0 ∧ mergesAt (t.upper p) = 0 := by
  induction t generalizing p with
  | tip x h s =>
    simpa only [Tree.upper, Tree.forks, Tree.leaves, Tree.outputs, bag_cons, bag_nil,
      add_zero, zero_add] using high_arity p x s
  | fork x h s l r il ir =>
    obtain ⟨kl, pl, sl, ml⟩ := il (up x)
    obtain ⟨kr, pr, sr, mr⟩ := ir (up x)
    obtain ⟨kh, ph, sh, mh⟩ := high_arity p x s
    unfold parents at pl pr ph ⊢
    simp only [Tree.upper, Tree.forks, Tree.leaves, Tree.outputs, bag_append, bag_cons,
      sources_append, merges_append, kl, pl, sl, ml, kr, pr, sr, mr, kh, ph, sh, mh, add_zero,
      and_true]
    constructor <;> ac_rfl

theorem lower_arity (p : Node A E) (t : Tree A E) :
    bag Gate.key (t.lower p) =
      bag low t.forks + bag low t.leaves + bag head t.inputs + bag mid t.forks ∧
    parents (t.lower p) + {up t.first} =
      {p} + bag low t.forks + bag up t.leaves + bag head t.inputs + bag mid t.forks ∧
    sources (t.lower p) = bag tail t.inputs + bag low t.forks ∧
    mergesAt (t.lower p) = bag head t.inputs + bag mid t.forks := by
  induction t generalizing p with
  | tip x h s =>
    obtain ⟨k, b, a, c⟩ := deep_arity p x h
    simp only [Tree.lower, Tree.forks, Tree.leaves, Tree.inputs, Tree.first,
      bag_cons, bag_nil, add_zero, zero_add, k, b, a, c, true_and, and_true]
    simp only [add_assoc, add_left_comm, add_comm]
  | fork x h s l r il ir =>
    obtain ⟨kl, pl, sl, ml⟩ := il (low x)
    obtain ⟨kr, pr, sr, mr⟩ := ir (mid x)
    obtain ⟨kh, ph, sh, mh⟩ := deep_arity p x h
    unfold parents at pl pr ph ⊢
    simp only [Tree.lower, Tree.forks, Tree.leaves, Tree.inputs, Tree.first,
      bag_append, bag_cons, bag_nil, add_zero, sources_append, merges_append,
      (sources_pair _ _ _).1, (sources_pair _ _ _).2,
      kl, sl, ml, kr, sr, mr, kh, ph, sh, mh]
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals try solve | simp only [add_assoc, add_left_comm, add_comm]
    rw [← show _ + _ =
      {p} + bag head h + bag Gate.parent (l.lower (low x)) +
      ({up r.first} : Multiset (Node A E)) + bag Gate.parent (r.lower (mid x)) +
      {up l.first} from
      (show {p} + bag head h + (bag Gate.parent (l.lower (low x)) + {up l.first}) +
        (bag Gate.parent (r.lower (mid x)) + {up r.first}) = _ from by simp only [add_assoc, add_left_comm, add_comm])]
    rw [pl, pr]
    ac_rfl

/-- `thm:network` Branch, merge and terminal incidences. -/
theorem network_arities (t : Tree A E) (pairing : t.inputs.Perm t.outputs) :
    t.arities := by
  obtain ⟨kl, pl, sl, ml⟩ := lower_arity (up t.first) t
  obtain ⟨ku, pu, su, mu⟩ := upper_arity stem t
  have lo : parents (t.lower (up t.first)) =
      bag low t.forks + bag up t.leaves + bag head t.inputs + bag mid t.forks := by
    apply add_right_cancel (b := ({up t.first} : Multiset (Node A E)))
    rw [pl]
    ac_rfl
  have pin : bag (tail (A := A)) t.inputs = bag tail t.outputs :=
    Quot.sound (pairing.map _)
  unfold parents at pu lo
  simp only [Tree.arities, Tree.script, parents, bag_append, sources_append, merges_append,
    ku, pu, su, mu, kl, lo, sl, ml, pin, zero_add, and_true]
  constructor <;> ac_rfl

theorem full_binary_size (t : Tree A E) :
    t.forks.length + 1 = t.leaves.length := by
  induction t with
  | tip => rfl
  | fork x h s l r il ir =>
    simp only [Tree.forks, Tree.leaves, List.length_cons, List.length_append]
    omega

/-- `thm:network` Gate and reticulation counts for the marked network. -/
theorem network_size (t : Tree A E) (pairing : t.inputs.Perm t.outputs) :
    t.script.length + 3 = 5 * t.leaves.length + 2 * t.inputs.length ∧
      (mergesAt t.script).card + 1 = t.leaves.length + t.inputs.length := by
  obtain ⟨keys, _, _, ret⟩ := network_arities t pairing
  have total := congrArg Multiset.card keys
  rw [ret]
  simp only [bag, Multiset.card_add, Multiset.coe_card, List.length_map] at total ⊢
  have := full_binary_size t
  have := pairing.length_eq
  omega

end SprtaAugmentation
