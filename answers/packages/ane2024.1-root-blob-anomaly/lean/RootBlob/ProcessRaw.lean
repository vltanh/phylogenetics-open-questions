module

public import RootBlob.ProcessPlan

@[expose] public section

noncomputable section

namespace RootBlob.Process

variable {E : Type*} [Fintype E]

variable [DecidableEq E] {Ω : Type*} [MeasurableSpace Ω]

omit [Fintype E] in
/-- `lem:raw` The first-merger recursion reduces to the pair-survival operator. -/
theorem first_eq_wait (z : E) (t : ℝ) {K : Kernel E} (h : QuartetLaws K) :
    first z t K = waitIn z (Real.exp (-t)) K := by
  have ha (x : E) : K x z z z = 1 / 3 := by linarith [h.resolution x z z z]
  have hb (x : E) : K z x z z = 1 / 3 := (h.pair_left z x z z).trans (ha x)
  have hc (x : E) : K z z x z = 1 / 3 := (h.pair_swap z z x z).trans (ha x)
  have hd (x : E) : K z z z x = 1 / 3 := (h.pair_swap z z z x).trans (hb x)
  funext a b c d
  by_cases h₁ : a = z <;> by_cases h₂ : b = z <;>
    by_cases h₃ : c = z <;> by_cases h₄ : d = z <;>
    norm_num [first, pairRate, matchRate, waitIn, resolve, h₁, h₂, h₃, h₄, ha, hb, hc, hd] <;> ring

omit [DecidableEq E] in
theorem route_congr {K L : Kernel E} {M : E → Weights E} (a b c d : E)
    (h : ∀ i j k r, M a i ≠ 0 → M b j ≠ 0 → M c k ≠ 0 → M d r ≠ 0 →
      K i j k r = L i j k r) : route M K a b c d = route M L a b c d := by
  unfold route quartetForm
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun r _ => ?_
  by_cases hi : M a i = 0
  · simp [hi]
  by_cases hj : M b j = 0
  · simp [hj]
  by_cases hk : M c k = 0
  · simp [hk]
  by_cases hr : M d r = 0
  · simp [hr]
  rw [h i j k r hi hj hk hr]

namespace Network

variable (N : Network E Ω) (ω : Ω)

theorem row_forward {p l : List E} {z i : E}
    (hs : N.order = p ++ z :: l) (h : N.row ω z i ≠ 0) : i ∈ l ∨ i = N.root := by
  by_cases hz : z = N.root
  · rw [hz, N.terminal] at h
    by_cases hi : i = N.root
    · exact Or.inr hi
    · simp [point, hi] at h
  have hp := N.ancestral ω z i hz (lt_of_le_of_ne ((N.prob ω z).1 i) (Ne.symm h))
  have hn : z ∉ p := by
    have hd := N.distinct
    rw [hs, List.nodup_append] at hd
    exact fun hm => hd.2.2 _ hm _ (List.mem_cons_self ..) rfl
  have hm := N.cover i
  rw [hs, List.mem_append, List.mem_cons] at hm
  rw [hs, List.idxOf_append_of_notMem hn, List.idxOf_cons] at hp
  simp only [beq_self_eq_true, ↓reduceIte, add_zero] at hp
  rcases hm with hi | hi | hi
  · rw [List.idxOf_append_of_mem hi] at hp
    exact False.elim ((not_lt_of_ge List.idxOf_le_length) hp)
  · subst i
    rw [List.idxOf_append_of_notMem hn, List.idxOf_cons] at hp
    simp at hp
  · exact Or.inl hi

theorem redirect_forward {p l : List E} {z a i : E} (hs : N.order = p ++ z :: l)
    (ha : a ∈ z :: l ∨ a = N.root) (h : redirect z (N.row ω z) a i ≠ 0) :
    i ∈ l ∨ i = N.root := by
  by_cases haz : a = z
  · apply N.row_forward ω hs
    simpa [redirect, haz] using h
  · have hi : i = a := by
      by_contra hn
      simp [redirect, haz, point, hn] at h
    subst i
    simpa [haz] using ha

theorem raw_suffix (l : List E) (p : List E) (hs : N.order = p ++ l) (a b c d : E)
    (ha : a ∈ l ∨ a = N.root) (hb : b ∈ l ∨ b = N.root)
    (hc : c ∈ l ∨ c = N.root) (hd : d ∈ l ∨ d = N.root) :
    N.raw ω l a b c d = (N.walk ω l).run a b c d := by
  induction l generalizing p a b c d with
  | nil =>
    simp only [List.not_mem_nil, false_or] at ha hb hc hd
    norm_num [raw, walk, Plan.run, matchRate, pairRate, ha, hb, hc, hd]
  | cons z l ih =>
    let M := redirect z (N.row ω z)
    have hM (x : E) : IsProbability (M x) := by
      by_cases hx : x = z
      · simpa [M, redirect, hx] using N.prob ω z
      · simpa [M, redirect, hx] using prob_point x
    have hs' : N.order = (p ++ [z]) ++ l := by simp [hs]
    have he : route M (N.raw ω l) a b c d = route M (N.walk ω l).run a b c d := by
      exact route_congr a b c d fun i j k r hi hj hk hr =>
        ih _ hs' i j k r (N.redirect_forward ω hs ha hi) (N.redirect_forward ω hs hb hj)
          (N.redirect_forward ω hs hc hk) (N.redirect_forward ω hs hd hr)
    change first z (N.length z) (route M (N.raw ω l)) a b c d =
      waitIn z (Real.exp (-N.length z)) (route M (N.walk ω l).run) a b c d
    rw [← first_eq_wait z _ (route_laws hM (N.walk ω l).good.laws)]
    simp only [first, he]

/-- `lem:raw` All surviving lineages reach the root and the network recursions agree. -/
theorem raw_eq : N.raw ω N.order = (N.walk ω N.order).run := by
  funext a b c d
  exact N.raw_suffix ω N.order [] rfl a b c d (Or.inl (N.cover a)) (Or.inl (N.cover b))
    (Or.inl (N.cover c)) (Or.inl (N.cover d))

end Network

end RootBlob.Process
