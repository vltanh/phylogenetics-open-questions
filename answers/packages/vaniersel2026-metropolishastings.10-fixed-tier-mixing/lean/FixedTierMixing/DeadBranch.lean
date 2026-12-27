module

public import FixedTierMixing.MarkerDefs
public import FixedTierMixing.Rooted

set_option autoImplicit false

@[expose] public section

namespace FixedTierMixing.Proof

open Finset
open scoped Classical

variable {A : ArcBag} {a b c d p q m : ℕ} {L : Finset ℕ}

lemma comparable (h : (A.map Prod.snd).Nodup) (left : Directed A c m)
    (right : Directed A d m) : Directed A c d ∨ Directed A d c := by
  induction left with
  | refl => exact .inr right
  | next pre e ih =>
    cases right with
    | refl => exact .inl (.next pre e)
    | next path e' =>
      have eq := unique_incoming h e' e
      exact ih (eq ▸ path)

lemma dead_end (h : (A.map Prod.snd).Nodup) (left : Directed A c d)
    (db : (q,b) ∈ A) (qd : (q,d) ∈ A) (hb : b ∈ L) (dead : ¬ Live A L c) :
    c = d := by
  cases left with
  | refl => rfl
  | next pre e =>
    have eq := unique_incoming h e qd
    exact False.elim (dead ⟨b,hb,.next (eq ▸ pre) db⟩)

lemma binary_child (count : (A.map Prod.fst).count p ≤ 2)
    (pa : (p,a) ∈ A) (pb : (p,b) ∈ A) (pc : (p,c) ∈ A)
    (ac : a ≠ c) (bc : b ≠ c) : a = b := by
  obtain ⟨B,rfl⟩ := Multiset.exists_cons_of_mem pc
  have ha : (p,a) ∈ B := (Multiset.mem_cons.mp pa).resolve_left (by simp [ac])
  have hb : (p,b) ∈ B := (Multiset.mem_cons.mp pb).resolve_left (by simp [bc])
  obtain ⟨C,rfl⟩ := Multiset.exists_cons_of_mem ha
  rcases Multiset.mem_cons.mp hb with h | h
  · exact (congrArg Prod.snd h).symm
  obtain ⟨D,rfl⟩ := Multiset.exists_cons_of_mem h
  simp at count

def charged (A : ArcBag) (L : Finset ℕ) (a m : ℕ) :=
  ∃ p c, (p,a) ∈ A ∧ (p,c) ∈ A ∧ ¬ Live A L c ∧ Directed A c m

lemma only_charge (nd : (A.map Prod.snd).Nodup) (count : ∀ u, (A.map Prod.fst).count u ≤ 2)
    (ha : a ∈ L) (hb : b ∈ L) (left : charged A L a m) (right : charged A L b m) :
    a = b := by
  obtain ⟨p,c,pa,pc,hc,l⟩ := left
  obtain ⟨q,d,qb,qd,hd,r⟩ := right
  have eq : c = d := by
    rcases comparable nd l r with w|w
    · exact dead_end nd w qb qd hb hc
    exact (dead_end nd w pa pc ha hd).symm
  subst d
  have same := unique_incoming nd qd pc
  subst q
  exact binary_child (count p) pa qb pc
    (fun e => hc ⟨_,ha,e ▸ Directed.refl _⟩) (fun e => hc ⟨_,hb,e ▸ Directed.refl _⟩)

/-- `lem:hazards` -/
theorem hazard_bound (A : ArcBag) (L M : Finset ℕ)
    (nd : (A.map Prod.snd).Nodup) (count : ∀ u, (A.map Prod.fst).count u ≤ 2)
    (terminal : ∀ u v, (u,v) ∈ A → Live A (L ∪ M) v) :
    (hazards A L).card ≤ M.card := by
  let charge := fun m => L.filter (fun a => charged A L a m)
  have sub : hazards A L ⊆ M.biUnion charge := by
    intro a h
    obtain ⟨ha,p,c,pa,pc,dead⟩ := mem_filter.mp h
    obtain ⟨v,hv,path⟩ := terminal _ _ pc
    have hm := (mem_union.mp hv).resolve_left (fun e => dead ⟨_,e,path⟩)
    exact mem_biUnion.mpr ⟨v,hm,mem_filter.mpr ⟨ha,p,c,pa,pc,dead,path⟩⟩
  have one (m) : (charge m).card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro a ha b hb
    exact only_charge nd count (mem_filter.mp ha).1 (mem_filter.mp hb).1
      (mem_filter.mp ha).2 (mem_filter.mp hb).2
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  simpa using sum_le_sum (s:=M) (fun m _ => one m)

end FixedTierMixing.Proof
