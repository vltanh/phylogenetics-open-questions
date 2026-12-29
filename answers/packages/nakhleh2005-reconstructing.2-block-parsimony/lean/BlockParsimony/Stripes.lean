module

public import BlockParsimony.Breadth

set_option autoImplicit false

@[expose] public section

namespace BlockParsimony

open Finset
open scoped BigOperators

noncomputable section

open scoped Classical

variable {V B : Type} {g : Net V} {vs : List V} {P : Partition V B}
variable {k h : ℕ} {q : Survey P g vs}

theorem period (r : Fin h) : 0 < h := lt_of_le_of_lt (Nat.zero_le _) r.isLt

theorem residue (r : Fin h) (n : ℕ) :
    n + r.val = slab r n * h + (n + r.val) % h := by
  rw [slab,mul_comm,Nat.div_add_mod]

theorem bounds (r : Fin h) (n : ℕ) :
    floorAt r (slab r n) ≤ n ∧ n < floorAt r (slab r n) + h := by
  unfold floorAt
  have := residue r n
  have hm := Nat.mod_lt (n + r.val) (period r)
  omega

theorem same_stripe (r : Fin h) {u v : ℕ}
    (e : u ≤ v+1) (f : v ≤ u+1) (hn : ¬boundary r u) : slab r v = slab r u := by
  have := residue r u
  have hm := Nat.mod_lt (u + r.val) (period r)
  unfold boundary at hn
  apply Nat.div_eq_of_lt_le
  · omega
  · rw [add_mul,one_mul]
    omega

theorem lower_stripe (r : Fin h) {u v : ℕ} (he : v+1 = u)
    (hh : floorAt r (slab r u) < u) : slab r v = slab r u := by
  have := residue r u
  have hm := Nat.mod_lt (u + r.val) (period r)
  unfold floorAt at hh
  apply Nat.div_eq_of_lt_le
  · omega
  · rw [add_mul,one_mul]
    omega

theorem boundary_count (h n : ℕ) : ∑ r : Fin h, bit (boundary r n) ≤ 2 := by
  have cap (i : ℕ) :
      (univ.filter fun r : Fin h => (n+r.val)%h = i).card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro u hu v hv
    have he := (mem_filter.mp hu).2
    have hf := (mem_filter.mp hv).2
    have ha := residue u n
    have hb := residue v n
    apply Fin.ext
    rcases lt_trichotomy (slab u n) (slab v n) with hd|hd|hd
    · have hh := Nat.mul_le_mul_right h (Nat.succ_le_of_lt hd)
      rw [Nat.succ_mul] at hh
      omega
    · rw [hd] at ha;omega
    · have hh := Nat.mul_le_mul_right h (Nat.succ_le_of_lt hd)
      rw [Nat.succ_mul] at hh
      omega
  rw [sum_bit]
  let U (i) := univ.filter fun r : Fin h => (n+r.val)%h = i
  have he : univ.filter (fun r : Fin h => boundary r n) = U 0 ∪ U (h-1) := by
    ext;rw [mem_filter];simp [U,boundary]
  rw [he]
  exact (card_union_le _ _).trans (Nat.add_le_add (cap _) (cap _))

def consistent (P : Partition V B) (g : Net V) (vs : List V)
    (q : Survey P g vs) {h : ℕ} (r : Fin h) (t : V → B) : Prop :=
  (∀ v ∈ vs, t v = t (P.entry (P.tag v))) ∧ colours P g vs q r t

theorem colouring (H : Split P g vs k) (q : Survey P g vs) (r : Fin h) :
    ∃ t, consistent P g vs q r t := by
  let F (b : B) (a : B) :=
    let u := P.before g b
    if u = g.sink ∨ slab r (q.depth u) ≠ slab r (q.depth (P.entry b)) then b
    else if slab r (q.depth u) = slab r (q.depth (P.entry (P.tag u))) then a else P.tag u
  let : Nonempty B := ⟨P.tag g.sink⟩
  obtain ⟨t,he,hh⟩ := H.propagate F
  exact ⟨t,he,hh⟩

theorem common_key {r : Fin h} {t : V → B}
    (hc : consistent P g vs q r t)
    {v u : V} (hu : u ∈ vs) (hv : v ∈ vs)
    (he : slab r (q.depth u) = slab r (q.depth v)) (ht : P.tag u = P.tag v) :
    shiftKey P g vs q r t u = shiftKey P g vs q r t v := by
  simp only [shiftKey,he,ht,hc.1 _ hu,hc.1 _ hv]

theorem ancestor_key (H : Split P g vs k) {r : Fin h} {t : V → B}
    (hc : consistent P g vs q r t) {u v : V} (hv : v ∈ vs) {i : Bool}
    (hp : u = g.parent v i) (hu : u ≠ g.sink)
    (he : slab r (q.depth u) = slab r (q.depth v)) :
    shiftKey P g vs q r t u = shiftKey P g vs q r t v := by
  by_cases hn : v = P.entry (P.tag v)
  · have hs : ¬g.retic v := fun h' =>
      H.single (P.tag v) (by rw [←hn];exact h')
    have hf : P.before g (P.tag v) = u := by
      unfold Partition.before
      rw [←hn,←parent_eq hs i,←hp]
    have h₁ := hc.2 (P.tag v)
    rw [hf,←hn,ite_eq_right (by simp [hu,he])] at h₁
    conv_rhs => unfold shiftKey; rw [ite_eq_left (by rw [←hn])]
    exact h₁.symm
  · obtain ⟨hv',ht⟩ := mem_body.mp (H.inside _ hv hn i)
    rw [←hp] at hv' ht
    exact common_key hc hv' hv he ht

theorem stripe_eq {r : Fin h} {t : Fin h → V → B}
    (H : Split P g vs k) (hc : consistent P g vs q r (t r)) {u v : V}
    (hu : u ∈ vs) (hv : v ∈ vs) (hn : u ∈ g.near vs.toFinset v)
    (he : slab r (q.depth u) = slab r (q.depth v)) :
    (spaced P g vs q h t).zone r u = (spaced P g vs q h t).zone r v := by
  have ha {x y : V} (hy : y ∈ vs) (hx : x ∈ vs)
      (hp : x ∈ g.parents y) (hd : slab r (q.depth x) = slab r (q.depth y)) :
      shiftKey P g vs q r (t r) x = shiftKey P g vs q r (t r) y := by
    have he' : x ≠ g.sink := fun e => H.ordered.free (e ▸ hx)
    simp only [Net.parents,mem_insert,mem_singleton] at hp
    rcases hp with hh|hh
    · exact ancestor_key H hc hy hh he' hd
    · exact ancestor_key H hc hy hh he' hd
  have hz : shiftKey P g vs q r (t r) u = shiftKey P g vs q r (t r) v := by
    rcases mem_union.mp hn with h₁|h₂
    · exact ha hv hu (mem_inter.mp h₁).1 he
    · exact (ha hu hv (mem_filter.mp h₂).2 he.symm).symm
  simp [spaced,hz,he]

theorem secure (H : Split P g vs k) {t : Fin h → V → B}
    (hc : ∀ r, consistent P g vs q r (t r)) :
    (spaced P g vs q h t).sealed g vs.toFinset := by
  intro r v hv i hi
  by_cases hf : boundary r (q.depth (g.parent v i))
  · exact Or.inr hf
  replace hv := List.mem_toFinset.mp hv
  have hu := pinned_parent H.ordered hv hi
  have en := parent_near i (List.mem_toFinset.mpr hu)
  have hh := q.near _ hv i hi
  exact Or.inl (stripe_eq H (hc _) hu hv en (same_stripe r hh.1 hh.2 hf).symm)

end
end BlockParsimony
