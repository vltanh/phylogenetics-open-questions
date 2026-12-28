module

public import LinkedPattern.Defs

set_option autoImplicit false

@[expose] public section

namespace LinkedPattern

open Finset
open scoped BigOperators

noncomputable section

open scoped Classical

variable {X Y A : Type*} {t l r : Tree X} {q : Tree Y} {x : X}

variable [Fintype A] [Nonempty A] [DecidableEq A] {f g : X → Finset A} {u v p : A}


theorem edge_choice (f : X → Finset A) (l r : Tree X) (p : A) :
    ∃ a, edgeValue f (.fork l r) p = costChange p a + edgeValue f l a + edgeValue f r a := by
  rw [edgeValue]
  refine Nat.sInf_mem (s := {v | ∃ a : A, v = costChange p a + edgeValue f l a + edgeValue f r a}) ?_
  obtain ⟨z⟩ := ‹Nonempty A›
  exact ⟨_,z,rfl⟩

theorem root_choice (f : X → Finset A) (l r : Tree X) :
    ∃ a, rootValue f (.fork l r) = edgeValue f l a + edgeValue f r a := by
  rw [rootValue]
  refine Nat.sInf_mem (s := {v | ∃ a : A, v = edgeValue f l a + edgeValue f r a}) ?_
  obtain ⟨z⟩ := ‹Nonempty A›
  exact ⟨_,z,rfl⟩

omit [Nonempty A] in
theorem edge_at (f : X → Finset A) (l r : Tree X) (p a : A) :
    edgeValue f (.fork l r) p ≤ costChange p a + edgeValue f l a + edgeValue f r a := by
  rw [edgeValue]
  exact Nat.sInf_le ⟨a,rfl⟩

omit [Nonempty A] in
theorem root_at (f : X → Finset A) (l r : Tree X) (a : A) :
    rootValue f (.fork l r) ≤ edgeValue f l a + edgeValue f r a := by
  rw [rootValue]
  exact Nat.sInf_le ⟨a,rfl⟩

def Allowed (f : X → Finset A) (t : Tree X) := ∀ x ∈ tips t, (f x).Nonempty

omit [Fintype A] [Nonempty A] [DecidableEq A] in
theorem Allowed.split (h : Allowed f (.fork l r)) : Allowed f l ∧ Allowed f r := by
  unfold Allowed at *
  simp only [tips,List.mem_append] at h
  exact ⟨fun x hx => h x (.inl hx), fun x hx => h x (.inr hx)⟩

omit [Fintype A] [Nonempty A] in
theorem masks (ok : Allowed f t) : (fitch f t).1.Nonempty := by
  induction t with
  | tip x => exact ok x (by simp [tips])
  | fork l r ih jh =>
    have lt := ih ok.split.1
    rw [fitch]
    dsimp
    split
    · assumption
    exact lt.mono subset_union_left

def Message (f : X → Finset A) (t : Tree X) : Prop :=
  ∀ p, edgeValue f t p = (fitch f t).2 + if p ∈ (fitch f t).1 then 0 else 1

omit [Nonempty A] in
theorem fork_info (u : Message f l) (v : Message f r) (p : A) :
    let pair := fitch f (.fork l r)
    pair.2 ≤ edgeValue f l p + edgeValue f r p ∧
      (pair.2 = edgeValue f l p + edgeValue f r p ↔ p ∈ pair.1) := by
  rw [u p,v p,fitch]
  dsimp
  split
  · simp only [mem_inter]
    split_ifs <;> grind
  rename_i bad
  have : ¬(p ∈ (fitch f l).1 ∧ p ∈ (fitch f r).1) :=
    fun h => bad ⟨p,mem_inter.mpr h⟩
  simp only [mem_union]
  split_ifs <;> grind

theorem message (ok : Allowed f t) : Message f t := by
  induction t with
  | tip x => intro p; simp [edgeValue,fitch];split <;> simp_all
  | fork l r ih jh =>
    intro p
    have info := fork_info (ih ok.split.1) (jh ok.split.2)
    obtain ⟨a,e⟩ := edge_choice f l r p
    apply le_antisymm
    · by_cases hp : p ∈ (fitch f (.fork l r)).1
      · have z := edge_at f l r p p
        rw [costChange,ite_eq_left rfl] at z
        rw [ite_eq_left hp, (info p).2.mpr hp]
        omega
      obtain ⟨b,hb⟩ := masks ok
      have z := edge_at f l r p b
      have m := (info b).2.mpr hb
      rw [ite_eq_right hp]
      unfold costChange at z
      split at z <;> omega
    · have i := (info a).1
      have j := (info a).2
      unfold costChange at e
      by_cases pa : p = a
      · subst a
        rw [ite_eq_left rfl] at e
        split <;> grind
      rw [ite_eq_right pa] at e
      split <;> omega

theorem root_minimum (ok : Allowed f t) : rootValue f t = (fitch f t).2 := by
  cases t with
  | tip x => rfl
  | fork l r =>
    have info := fork_info (message ok.split.1) (message ok.split.2)
    obtain ⟨a,e⟩ := root_choice f l r
    obtain ⟨b,hb⟩ := masks ok
    exact le_antisymm ((root_at f l r b).trans_eq ((info b).2.mpr hb).symm)
      ((info a).1.trans_eq e.symm)

theorem attached (ok : Allowed f t) (p : A) :
    edgeValue f t p = rootValue f t + if p ∈ (fitch f t).1 then 0 else 1 := by
  rw [message ok,root_minimum ok]

theorem free_root (ok : Allowed f t) : ∃ a, rootValue f t = edgeValue f t a := by
  obtain ⟨a,ha⟩ := masks ok
  exact ⟨a, by simp [attached ok a,ha]⟩

theorem root_le_edge (ok : Allowed f t) (p : A) : rootValue f t ≤ edgeValue f t p := by
  rw [attached ok];omega

theorem triangle (ok : Allowed f t) (u v : A) :
    edgeValue f t u ≤ costChange u v + edgeValue f t v := by
  by_cases eq : u = v
  · subst u; omega
  rw [attached ok, attached ok, costChange, ite_eq_right eq]
  split_ifs <;> omega

omit [Fintype A] [Nonempty A] in
theorem fitch_swap (f : X → Finset A) (l r : Tree X) :
    fitch f (.fork l r) = fitch f (.fork r l) := by
  simp [fitch,inter_comm,union_comm,add_comm]

theorem root_swap (f : X → Finset A) (l r : Tree X) :
    rootValue f (.fork l r) = rootValue f (.fork r l) := by
  obtain ⟨x,hx⟩ := root_choice f l r
  obtain ⟨y,hy⟩ := root_choice f r l
  have a := root_at f l r y
  have b := root_at f r l x
  omega

theorem root_shift (ok : Allowed f t) (ok' : Allowed f l) (r : Tree X) :
    rootValue f (.fork (.fork l r) t) = rootValue f (.fork l (.fork r t)) := by
  apply le_antisymm
  · obtain ⟨a,ha⟩ := root_choice f l (.fork r t)
    obtain ⟨b,hb⟩ := edge_choice f r t a
    have h := root_at f (.fork l r) t b
    have h' := edge_at f l r b b
    rw [costChange,ite_eq_left rfl] at h'
    have he := triangle ok' b a
    rw [show costChange b a = costChange a b by simp [costChange,eq_comm]] at he
    omega
  obtain ⟨a,ha⟩ := root_choice f (.fork l r) t
  obtain ⟨b,hb⟩ := edge_choice f l r a
  have h := root_at f l (.fork r t) b
  have h' := edge_at f r t b b
  rw [costChange,ite_eq_left rfl] at h'
  have he := triangle ok b a
  rw [show costChange b a = costChange a b by simp [costChange,eq_comm]] at he
  omega

omit [Fintype A] [Nonempty A] [DecidableEq A] in
theorem singleton_ok (column : X → A) (t : Tree X) :
    Allowed (fun x => {column x}) t :=
  fun _ _ => singleton_nonempty _

end
end LinkedPattern
