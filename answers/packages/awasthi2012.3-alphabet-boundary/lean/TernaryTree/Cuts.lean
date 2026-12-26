module
public import TernaryTree.Sep
@[expose] public noncomputable section
namespace TernaryTree
open Finset
variable {P B : Type} [DecidableEq P]

private theorem sub (a b t : Finset P) :
    mixed t (a ∩ b) + mixed t (a ∪ b) ≤ mixed t a + mixed t b := by
  simp only [mixed,Finset.Nonempty,mem_inter,mem_union,mem_sdiff]
  split_ifs <;> first | omega | grind

private theorem diff (a b t : Finset P) :
    mixed t (a \ b) + mixed t (b \ a) ≤ mixed t a + mixed t b := by
  simp only [mixed,Finset.Nonempty,mem_inter,mem_sdiff]
  split_ifs <;> first | omega | grind

theorem nested {P B : Type} [DecidableEq P] [Fintype B] (bags : B → Finset P)
    (t c d a b : Finset P) (ha : Least bags t c a) (hb : Least bags t d b)
    (i : c ⊆ d) : a ⊆ b := by
  have ca := ha.agrees
  have cb := hb.agrees
  have e : (a ∩ b) ∩ t = c := by ext x; grind
  have f : (a ∪ b) ∩ t = d := by ext x; grind
  have g := sum_le_sum (s := univ) (fun j _ => sub a b (bags j))
  rw [sum_add_distrib,sum_add_distrib] at g
  change cost bags (a ∩ b) + cost bags (a ∪ b) ≤ cost bags a + cost bags b at g
  have p := hb.optimal _ f
  exact Subset.trans (ha.minimal _ e (by omega)) inter_subset_right

theorem separate {P B : Type} [DecidableEq P] [Fintype B] (bags : B → Finset P)
    (t c d a b : Finset P) (ha : Least bags t c a) (hb : Least bags t d b)
    (i : c ∩ d = ∅) : a ∩ b = ∅ := by
  have ca := ha.agrees
  have cb := hb.agrees
  have no (x : P) (u : x ∈ c) (v : x ∈ d) : False :=
    notMem_empty x (i ▸ (mem_inter.mpr ⟨u,v⟩ : x ∈ c ∩ d))
  have e : (a \ b) ∩ t = c := by ext x; grind
  have f : (b \ a) ∩ t = d := by ext x; grind
  have g := sum_le_sum (s := univ) (fun j _ => diff a b (bags j))
  rw [sum_add_distrib,sum_add_distrib] at g
  change cost bags (a \ b) + cost bags (b \ a) ≤ cost bags a + cost bags b at g
  have p := hb.optimal _ f
  have h := ha.minimal _ e (by omega)
  grind

theorem least_exists {P B : Type} [DecidableEq P] [Fintype P] [Fintype B]
    (bags : B → Finset P) (t c : Finset P) (i : c ⊆ t) :
    ∃ s, Least bags t c s := by
  let pool := (univ : Finset P).powerset.filter fun a => a ∩ t = c
  have ok (a : Finset P) : a ∈ pool ↔ a ∩ t = c := by simp [pool]
  have nc : c ∈ pool := (ok _).mpr (inter_eq_left.mpr i)
  obtain ⟨a,ha,ma⟩ := exists_min_image pool (cost bags) ⟨c,nc⟩
  let good := pool.filter fun b => cost bags b = cost bags a
  have ng : a ∈ good := mem_filter.mpr ⟨ha,rfl⟩
  obtain ⟨s,hs,ms⟩ := exists_min_image good card ⟨a,ng⟩
  obtain ⟨u,v⟩ := mem_filter.mp hs
  have eq := (ok s).mp u
  have opt (b : Finset P) (h : b ∩ t = c) : cost bags s ≤ cost bags b :=
    v.le.trans (ma _ ((ok _).mpr h))
  refine ⟨s,eq,opt,?_⟩
  intro b h l
  have e : (s ∩ b) ∩ t = c := by grind
  have f : (s ∪ b) ∩ t = c := by grind
  have g := sum_le_sum (s := univ) (fun j _ => sub s b (bags j))
  rw [sum_add_distrib,sum_add_distrib] at g
  change cost bags (s ∩ b) + cost bags (s ∪ b) ≤ cost bags s + cost bags b at g
  have p := opt _ f
  have q := opt _ e
  have w : s ∩ b ∈ good := mem_filter.mpr ⟨(ok _).mpr e,by omega⟩
  exact inter_eq_left.mp (eq_of_subset_of_card_le inter_subset_left (ms _ w))

end TernaryTree
