module

public import Bicomb.Branching

@[expose] public noncomputable section

namespace Bicomb

open scoped Classical

variable {p : Law} {x c : Labels}

private theorem extend_comb {y : Labels} {h g : Hierarchy} {n : ℕ}
    (hh : Binary x h) (hg : Binary y g) (hd : Disjoint x y)
    (hu : ∃ u : List ℕ, u.Nodup ∧ u.length = n+1 ∧ u.toFinset ⊆ x ∧
      restrictTree h u.toFinset = comb u) :
    ∃ v : List ℕ, v.Nodup ∧ v.length = n+1+1 ∧ v.toFinset ⊆ x ∪ y ∧
      restrictTree (fork x y h g) v.toFinset = comb v := by
  obtain ⟨u, hn, hl, hux, he⟩ := hu
  obtain ⟨i, hi⟩ := Shape.tips hg
  have hni : i ∉ u := fun h => Finset.disjoint_left.mp hd (hux (List.mem_toFinset.mpr h)) hi
  have hne : u ≠ [] := List.length_pos_iff.mp (by omega)
  have hsub := Finset.singleton_subset_iff.mpr hi
  have hu' : (u ++ [i]).toFinset = u.toFinset ∪ {i} := by simp
  refine ⟨u ++ [i], ?_, by simp [hl], ?_, ?_⟩
  · refine List.nodup_append.mpr ⟨hn, by simp, ?_⟩
    rintro j hj k hk rfl
    exact hni ((List.mem_singleton.mp hk) ▸ hj)
  · rw [hu']
    exact Finset.union_subset_union hux hsub
  · rw [hu', Shape.restrict_fork hh hg hd hux hsub (by simp), he, Shape.restrict_tip hg hi,
      comb_append_leaf hne]

/-- Following a larger child and retaining one tip from the other child
produces a comb restriction. -/
theorem binary_large_comb (n : ℕ) {x : Labels} {h : Hierarchy} (hb : Binary x h)
    (hx : 2^n ≤ x.card) :
    ∃ u : List ℕ, u.Nodup ∧ u.length = n+1 ∧ u.toFinset ⊆ x ∧
      restrictTree h u.toFinset = comb u := by
  induction n generalizing x h with
  | zero =>
    obtain ⟨i, hi⟩ := Shape.tips hb
    exact ⟨[i], by simp, rfl, by simpa, by simp [Shape.restrict_tip hb hi, comb]⟩
  | succ n ih =>
    rw [pow_succ] at hx
    cases hb with
    | leaf i =>
      rw [Finset.card_singleton] at hx
      have hpos : 0 < (2:ℕ)^n := by positivity
      omega
    | @node x y h g hh hg hd =>
      rw [Finset.card_union_of_disjoint hd] at hx
      by_cases hl : 2^n ≤ x.card
      · exact extend_comb hh hg hd (ih hh hl)
      · rw [Finset.union_comm, Shape.fork_comm]
        exact extend_comb hg hh hd.symm (ih hg (by omega))

/-- Every labelled comb has positive mass under any exchangeable,
sampling-consistent family of binary cladograms. -/
theorem comb_positive (hp : ProbabilityLaw p) (he : Exchangeable p)
    (hs : SamplingConsistent p) (hx : x.Nonempty) {v : List ℕ} (hv : v ∈ orders x) :
    0 < p x (comb v) := by
  let n := x.card - 1
  let y := Finset.range (2^n)
  have hy : y.Nonempty := Finset.card_pos.mp (by rw [Finset.card_range]; positivity)
  obtain ⟨h, hh, _⟩ := (mass_pos_iff hp hy (fun _ => True)).mp (by rw [(hp y hy).2.2]; norm_num)
  have hb : Binary y h := by_contra fun h' => hh.ne' ((hp _ hy).2.1 h h')
  obtain ⟨u, hu, hl, hsub, ht⟩ := binary_large_comb n hb (by rw [Finset.card_range])
  have hlen : u.length = v.length := by
    have hpos := Finset.card_pos.mpr hx
    rw [hl, order_length hv]
    unfold n
    omega
  have hne : u.toFinset.Nonempty := Finset.card_pos.mp (by
    rw [List.toFinset_card_of_nodup hu, hl]
    omega)
  have hpos := hh.trans_le (mass_le_restriction hp hs hne hsub h)
  obtain ⟨σ, hσ⟩ := Represents.map_lists hu (mem_orders.mp hv).1 hlen
  have eq := he u.toFinset hne (comb u) σ
  rw [← List.toFinset_map, ← comb_map, hσ, (mem_orders.mp hv).2] at eq
  rw [eq, ← ht]
  exact hpos

theorem clade_positive (hp : ProbabilityLaw p) (he : Exchangeable p)
    (hs : SamplingConsistent p) (hc : c.Nonempty) (hsub : c ⊆ x) :
    0 < mass p x (fun h => c ∈ h) := by
  have hx := hc.mono hsub
  have hu : c.sort (· ≤ ·) ∈ orders c := mem_orders.mpr ⟨c.sort_nodup _, c.sort_toFinset _⟩
  have hv : (x \ c).sort (· ≤ ·) ∈ orders (x \ c) :=
    mem_orders.mpr ⟨Finset.sort_nodup _ _, Finset.sort_toFinset _ _⟩
  have hl := (append_order_iff hu hsub).mpr hv
  refine (mass_pos_iff hp hx _).mpr ⟨_, comb_positive hp he hs hx hl, ?_⟩
  by_cases hk : 2 ≤ c.card
  · exact comb_block hu hk
  · have hp' := Finset.card_pos.mpr hc
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp (by omega : c.card = 1)
    subst c
    exact binary_singleton (binary_order hx hl) (Finset.singleton_subset_iff.mp hsub)

end Bicomb
