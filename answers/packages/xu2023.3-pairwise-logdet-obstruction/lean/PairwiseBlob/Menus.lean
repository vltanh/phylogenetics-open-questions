module

public import PairwiseBlob.ExampleDefs
public import PairwiseBlob.Leg

@[expose] public section

namespace PairwiseBlob.Example

open Network Finset

variable {M : Menu} {x y : Node}

theorem Good.edge (h : Good M) (hxy : x ∈ parents M y) : x.val < y.val := by
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hxy
  exact ((h y).2.1 _ hr).1

theorem Good.degree (h : Good M) (v : Node) (hv : v ≠ 0) :
    (parents M v).length = 1 ∧ (children M v).card ≤ 2 ∨
      (parents M v).length = 2 ∧ (children M v).card = 1 := by
  have hs := (h v).2.2
  rw [ite_eq_right hv] at hs
  split at hs <;> omega

theorem Good.leaf (h : Good M) (a : Taxon) :
    (parents M (Example.leaf a)).length = 1 ∧ (children M (Example.leaf a)).card = 0 := by
  have hs := (h (Example.leaf a)).2.2
  have hn : Example.leaf a ≠ 0 := by intro e; have hh := congrArg Fin.val e; simp [Example.leaf] at hh
  rw [ite_eq_right hn, ite_eq_left (by simp [Example.leaf])] at hs
  exact hs.2

theorem Good.model (h : Good M) : ∃ N, Represents N M := by
  have hz (u : Node) (hu : u ∈ parents M 0) : False := by
    have hh := h.edge hu
    omega
  have hc {u v} (he : u ∈ parents M v) : v ∈ children M u :=
    mem_filter.mpr ⟨mem_univ _, he⟩
  have hb (u : Node) : (children M u).card ≤ 2 := by
    by_cases hu : u = 0
    · have hs := (h u).2.2
      rw [ite_eq_left hu] at hs
      omega
    have hs := h.degree _ hu
    omega
  let N : Model Taxon Node :=
    { edge := fun u v => u ∈ parents M v
      rank := Fin.val
      rises := h.edge
      root := 0
      taxon := Example.leaf
      injective := by
        intro a b he
        have := congrArg Fin.val he
        apply Fin.ext
        simpa [Example.leaf] using this
      source := hz
      incoming := by
        intro v hv
        have hs := h.degree _ hv
        exact List.exists_mem_of_length_pos (by omega)
      terminal := by
        intro a v he
        have hs := (h.leaf a).2
        exact (not_lt_of_ge (le_of_eq hs)) (card_pos.mpr ⟨_, hc he⟩)
      pendant := by
        intro a
        obtain ⟨u, hu⟩ := List.length_eq_one_iff.mp (h.leaf a).1
        exact ⟨u, by simp [hu], fun v hv => List.mem_singleton.mp (hu ▸ hv)⟩
      binary := by
        intro u v w z ev ew hn ez
        by_contra he
        push Not at he
        exact (not_lt_of_ge (hb u)) (two_lt_card.mpr
          ⟨v, hc ev, w, hc ew, z, hc ez, hn, Ne.symm he.1, Ne.symm he.2⟩)
      tree_node := by
        intro u v w z t ev ew hn ez et
        have hu : u ≠ 0 := by rintro rfl; exact hz _ ez
        rcases h.degree _ hu with hs | hs
        · obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp hs.1
          rw [hx] at ez et
          exact (List.mem_singleton.mp ez).trans (List.mem_singleton.mp et).symm
        exact (hn (card_le_one.mp (le_of_eq hs.2) _ (hc ev) _ (hc ew))).elim }
  exact ⟨N, rfl, rfl, rfl, fun _ _ => Iff.rfl⟩

theorem menus_good : Good star ∧ Good resolved := by
  unfold Good
  decide +kernel

theorem laws_checked : lawCheck star ∧ lawCheck resolved := by
  unfold lawCheck
  decide +kernel

end PairwiseBlob.Example
