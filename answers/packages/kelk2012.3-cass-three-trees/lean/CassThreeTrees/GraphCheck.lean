module

public import CassThreeTrees.Level
public import CassThreeTrees.Defs

@[expose] public section
namespace CassThreeTrees

section

open Finset

variable {G : Digraph} {V S : Finset Nat}

/-- The total indegree excess bounds each induced subgraph's cycle rank. -/
theorem level_of_total (G : Digraph) (V : Finset Nat) (k : Nat)
    (total : (∑ v ∈ V, ((incoming G V v).card - 1)) ≤ k) : LevelAtMost G V k := by
  intro S sub r hr _
  let v := S.min' ⟨r,hr⟩
  have hv : v ∈ S := min'_mem _ _
  have h0 : incoming G S v = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro u hu
    obtain ⟨_,hu,lt⟩ := mem_filter.mp hu
    exact lt.not_ge (min'_le S u hu)
  rw [← sum_erase_add _ _ hv,h0,card_empty,add_zero]
  calc
    _ ≤ ∑ u ∈ S.erase v, (1 + ((incoming G V u).card - 1)) := by
      apply sum_le_sum
      intro u _
      have le : (incoming G S u).card ≤ (incoming G V u).card := by
        apply card_le_card
        intro t ht
        obtain ⟨ha,hb,lt⟩ := mem_filter.mp ht
        exact mem_filter.mpr ⟨ha,sub hb,lt⟩
      omega
    _ = S.card - 1 + ∑ u ∈ S.erase v, ((incoming G V u).card - 1) := by
      rw [sum_add_distrib,sum_const,card_erase_of_mem hv]
      simp
    _ ≤ _ := Nat.add_le_add_left
      ((sum_le_sum_of_subset ((erase_subset v S).trans sub)).trans total) _

def flood (G : Digraph) (S : Finset Nat) (z start : Nat) : Nat → Finset Nat
  | 0 => {start}
  | n+1 =>
    let seen := flood G S z start n
    (S.erase z).filter fun v => v ∈ seen ∨
      ∃ u ∈ seen, u ∈ incoming G S v ∨ v ∈ incoming G S u

theorem flood_side {r z start : Nat} {B : Finset Nat} (c : Cut G S r z B)
    (h : start ∈ S.erase z) (n : Nat) :
    ∀ v ∈ flood G S z start n, v ∈ S.erase z ∧ (v ∈ B ↔ start ∈ B) := by
  induction n with
  | zero =>
    intro v hv
    have e : v = start := mem_singleton.mp hv
    subst v
    exact ⟨h,Iff.rfl⟩
  | succ n ih =>
    intro v hv
    obtain ⟨vm,adj⟩ := mem_filter.mp hv
    rcases adj with seen | ⟨u,hu,huv⟩
    · exact ih _ seen
    obtain ⟨um,eq⟩ := ih _ hu
    refine ⟨vm,Iff.trans ?_ eq⟩
    obtain ⟨un,us⟩ := mem_erase.mp um
    obtain ⟨vn,vs⟩ := mem_erase.mp vm
    constructor
    · intro inside
      by_contra h
      obtain ⟨no1,no2⟩ := c.separated v inside u us h un
      exact huv.elim no1 no2
    · intro inside
      by_contra h
      obtain ⟨no1,no2⟩ := c.separated u inside v vs h vn
      exact huv.elim no2 no1

def blockCheck (G : Digraph) (S : Finset Nat) (n : Nat) : Bool :=
  decide (∀ z ∈ S,
    let rest := S.erase z
    let s := if z == 0 then 1 else 0
    s ∈ rest ∧ rest ⊆ flood G S z s n)

theorem block_of_check {n : Nat} (h : blockCheck G S n = true) (r : Nat) : Block G S r := by
  rintro ⟨z,B,c⟩
  unfold blockCheck at h
  obtain ⟨hm,reach⟩ := of_decide_eq_true h z c.hinge
  obtain ⟨v,hv⟩ := c.side
  obtain ⟨u,hu,hb,hne⟩ := c.other
  have a := flood_side c hm n
  have nv : v ≠ z := by rintro rfl; exact c.out hv
  exact hb ((a u (reach (mem_erase.mpr ⟨hne,hu⟩))).2.mpr
    ((a v (reach (mem_erase.mpr ⟨nv,c.sub hv⟩))).2.mp hv))

def hop (ps : List Nat) (v : Nat) := min v (ps[v]?.getD 0)

def reaches (f : Nat → Nat) (u : Nat) : Nat → Nat → Bool
  | 0, v => v == u
  | k+1, v => v == u || reaches f u k (f v)

theorem reaches_iff {f : Nat → Nat} {u v n : Nat} (hf : Switching G S 0 f)
    (hv : v ∈ S) (hn : v ≤ n) : reaches f u n v = true ↔ Anc f u v := by
  induction n generalizing v with
  | zero =>
    simp only [reaches,beq_iff_eq]
    exact ⟨fun e => e ▸ Anc.self _ _,fun h => le_antisymm (by omega) (h.le hf)⟩
  | succ n ih =>
    rw [reaches,Bool.or_eq_true,beq_iff_eq]
    by_cases h : v = u
    · subst v
      exact iff_of_true (.inl rfl) (Anc.self _ _)
    rw [or_iff_right h]
    by_cases hz : v = 0
    · subst v
      have : f 0 = 0 := Nat.eq_zero_of_le_zero (hf.down 0)
      rw [this]
      exact ih hv (Nat.zero_le _)
    obtain ⟨hm,lt⟩ := hf.parent hv hz
    rw [ih hm (by omega)]
    exact ⟨fun t => t.trans ⟨1,rfl⟩,fun t => t.prev (Ne.symm h)⟩

def representsCheck (G : Digraph) (S : Finset Nat) (L : Taxon → Nat)
    (rows : List (Cluster × Nat × List Nat)) : Bool :=
  decide (0 ∈ S ∧ ∀ i, L i ∈ S) && wanted.all fun c =>
    match rows.lookup c with
    | none => false
    | some (u,ps) => decide (u ∈ S ∧
      (∀ v ∈ S, v ≠ 0 → hop ps v ∈ incoming G S v) ∧
      ∀ i, c.testBit (i : Taxon).val = reaches (hop ps) u (L i) (L i))

theorem represents_of_check {L : Taxon → Nat} {rows : List (Cluster × Nat × List Nat)}
    (h : representsCheck G S L rows = true) : Represents G S 0 L := by
  obtain ⟨hm,hl⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hr,labels⟩ := of_decide_eq_true hm
  refine ⟨hr, fun v _ => Nat.zero_le v,labels,?_⟩
  intro c hc
  have t := List.all_eq_true.mp hl c hc
  split at t
  · contradiction
  rename_i u ps _
  obtain ⟨hu,hs,ht⟩ := of_decide_eq_true t
  have hf : Switching G S 0 (hop ps) := ⟨fun v => min_le_left _ _,hs⟩
  refine ⟨_,_,hf,hu,?_⟩
  intro i
  rw [holds,ht]
  exact reaches_iff hf (labels i) le_rfl

end

end CassThreeTrees
