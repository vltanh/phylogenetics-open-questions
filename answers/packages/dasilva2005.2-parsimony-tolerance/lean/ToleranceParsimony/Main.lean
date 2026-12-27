module

public import ToleranceParsimony.Defs

@[expose] public section

set_option autoImplicit false

namespace ToleranceParsimony

open scoped BigOperators

theorem attachment_cost {σ : Type*} [Fintype σ] [DecidableEq σ]
    (f : σ → ℕ) (b : ℕ) (S : Finset σ)
    (nonempty : S.Nonempty) (mins : ∀ x, x ∈ S ↔ f x = b)
    (bound : ∀ x, b ≤ f x) (centre : σ) :
    IsLeast (Set.range fun x => f x + if x = centre then 0 else 1)
      (b + if centre ∈ S then 0 else 1) := by
  by_cases hc : centre ∈ S
  · have hb := (mins centre).1 hc
    refine ⟨⟨centre, by simp [hc, hb]⟩, ?_⟩
    rintro _ ⟨x, rfl⟩
    simp only [hc, ite_true, Nat.add_zero]
    exact (bound x).trans (Nat.le_add_right ..)
  · obtain ⟨y, hy⟩ := nonempty
    have hne : y ≠ centre := fun eq => hc (eq ▸ hy)
    refine ⟨⟨y, by simp [hc, hne, (mins y).1 hy]⟩, ?_⟩
    rintro _ ⟨x, rfl⟩
    by_cases hx : x = centre
    · subst x
      have hlt : b < f centre := lt_of_le_of_ne (bound centre)
        (fun he => hc ((mins centre).2 he.symm))
      simp [hc]
      omega
    · simp [hc, hx, bound x]

/-- The root mask of a joined arm is the set of minimizers of the
sum of the two attachment costs. -/
theorem joined_attachment_min {σ : Type*} [DecidableEq σ]
    (p q : RootMask σ) (hp : p.mask.Nonempty) (_hq : q.mask.Nonempty) :
    let cost := fun x : σ => p.inside + q.inside +
      (if x ∈ p.mask then 0 else 1) + (if x ∈ q.mask then 0 else 1)
    IsLeast (Set.range cost) (Joined p q).inside ∧
      (∀ x, x ∈ (Joined p q).mask ↔ cost x = (Joined p q).inside) := by
  dsimp
  by_cases hoverlap : (p.mask ∩ q.mask).Nonempty
  · obtain ⟨x, hx⟩ := hoverlap
    have hboth : x ∈ p.mask ∧ x ∈ q.mask := Finset.mem_inter.1 hx
    have hExists : (p.mask ∩ q.mask).Nonempty := ⟨x, hx⟩
    simp only [Joined, hExists, ite_true]
    refine ⟨⟨⟨x, by simp [hboth.1, hboth.2]⟩, ?_⟩, ?_⟩
    · rintro _ ⟨y, rfl⟩
      dsimp
      omega
    · intro y
      by_cases hpy : y ∈ p.mask <;> by_cases hqy : y ∈ q.mask <;> simp [hpy, hqy]
      omega
  · obtain ⟨x, hx⟩ := hp
    have hqx : x ∉ q.mask := fun hh => hoverlap ⟨x, Finset.mem_inter.2 ⟨hx, hh⟩⟩
    simp only [Joined, hoverlap, ite_false]
    have hmin (y : σ) :
        (p.inside + q.inside + 1) ≤ p.inside + q.inside +
          (if y ∈ p.mask then 0 else 1) + (if y ∈ q.mask then 0 else 1) := by
      by_cases hpy : y ∈ p.mask <;> by_cases hqy : y ∈ q.mask
      · exact (hoverlap ⟨y, Finset.mem_inter.2 ⟨hpy, hqy⟩⟩).elim
      all_goals simp [hpy, hqy]
    refine ⟨⟨⟨x, by simp [hx, hqx]⟩, ?_⟩, ?_⟩
    · rintro _ ⟨y, rfl⟩
      exact hmin y
    · intro y
      by_cases hpy : y ∈ p.mask <;> by_cases hqy : y ∈ q.mask
      · exact (hoverlap ⟨y, Finset.mem_inter.2 ⟨hpy, hqy⟩⟩).elim
      all_goals simp [hpy, hqy]

private theorem frequency_cons {σ : Type*} [DecidableEq σ]
    (a : RootMask σ) (rest : List (RootMask σ)) (x : σ) :
    frequency (a :: rest) x = frequency rest x + if x ∈ a.mask then 1 else 0 := by
  by_cases hx : x ∈ a.mask <;> simp [frequency, hx, Nat.add_comm]

private theorem peak_le_length {σ : Type*} [Fintype σ] [DecidableEq σ]
    (arms : List (RootMask σ)) : peak arms ≤ arms.length :=
  Finset.sup_le (fun _x _ => List.length_filter_le _ _)

private theorem frequency_le_peak {σ : Type*} [Fintype σ] [DecidableEq σ]
    (arms : List (RootMask σ)) (x : σ) : frequency arms x ≤ peak arms :=
  Finset.le_sup (f := frequency arms) (Finset.mem_univ x)

theorem modal_join_gain {σ : Type*} [Fintype σ] [DecidableEq σ]
    (p q : RootMask σ) (rest : List (RootMask σ))
    (h : ∀ a ∈ p :: q :: rest, a.mask.Nonempty) :
    star (p :: q :: rest) = star (Joined p q :: rest) + ModalGain rest p q := by
  classical
  let a := p :: q :: rest
  let b := Joined p q :: rest
  have hal := peak_le_length a
  have hbl := peak_le_length b
  have hlen : a.length = b.length + 1 := rfl
  obtain ⟨w, hw⟩ := h p (by simp)
  have hnon : (Finset.univ : Finset σ).Nonempty := ⟨w, Finset.mem_univ w⟩
  have hpos : 0 < peak a := by
    have hfreq := frequency_le_peak a w
    have hf : frequency a w =
        frequency rest w + (if w ∈ q.mask then 1 else 0) + 1 := by
      simp [a, frequency_cons, hw]
    rw [hf] at hfreq
    omega
  obtain ⟨x, _, hx⟩ := Finset.exists_mem_eq_sup Finset.univ hnon (frequency a)
  have hx' : frequency a x = peak a := hx.symm
  by_cases hj : (p.mask ∩ q.mask).Nonempty
  · have hdiff (z : σ) : frequency a z =
        frequency b z + if z ∈ p.mask ∪ q.mask then 1 else 0 := by
      simp only [a, b, frequency_cons, Joined, hj, ite_true, Finset.mem_union, Finset.mem_inter]
      by_cases hp : z ∈ p.mask <;> by_cases hq : z ∈ q.mask <;> simp [hp, hq]
    have hupper : peak b ≤ peak a := by
      apply Finset.sup_le
      intro z _
      have hza := frequency_le_peak a z
      have hd := hdiff z
      omega
    by_cases hs : (modes a \ (p.mask ∪ q.mask)).Nonempty
    · obtain ⟨z, hz⟩ := hs
      obtain ⟨hmode, hnot⟩ := Finset.mem_sdiff.1 hz
      have hza : frequency a z = peak a := (Finset.mem_filter.1 hmode).2
      have hzb := frequency_le_peak b z
      have hd := hdiff z
      simp only [hnot, ite_false, Nat.add_zero] at hd
      have heq : peak b = peak a := by omega
      change star a = star b + ModalGain rest p q
      unfold ModalGain
      rw [show p :: q :: rest = a from rfl, ite_eq_left ⟨hj, ⟨z, hz⟩⟩]
      simp only [star, heq, hlen]
      have hins : (a.map RootMask.inside).sum = (b.map RootMask.inside).sum := by
        simp [a, b, Joined, hj, Nat.add_assoc]
      omega
    · have hmode_union (z : σ) (hz : frequency a z = peak a) : z ∈ p.mask ∪ q.mask := by
        by_contra hn
        exact hs ⟨z, Finset.mem_sdiff.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ z, hz⟩, hn⟩⟩
      have hdown : peak b ≤ peak a - 1 := by
        apply Finset.sup_le
        intro z _
        have hz := frequency_le_peak a z
        have hd := hdiff z
        by_cases hmode : frequency a z = peak a
        · simp [hmode_union z hmode] at hd
          omega
        · omega
      have hxb := frequency_le_peak b x
      have hd := hdiff x
      simp [hmode_union x hx'] at hd
      have heq : peak b + 1 = peak a := by omega
      change star a = star b + ModalGain rest p q
      unfold ModalGain
      rw [show p :: q :: rest = a from rfl, ite_eq_right (fun h => hs h.2)]
      simp only [star]
      have hins : (a.map RootMask.inside).sum = (b.map RootMask.inside).sum := by
        simp [a, b, Joined, hj, Nat.add_assoc]
      omega
  · have hsame (z : σ) : frequency a z = frequency b z := by
      simp only [a, b, frequency_cons, Joined, hj, ite_false, Finset.mem_union]
      by_cases hp : z ∈ p.mask <;> by_cases hq : z ∈ q.mask
      · exact (hj ⟨z, Finset.mem_inter.2 ⟨hp, hq⟩⟩).elim
      all_goals simp [hp, hq]
    have heq : peak a = peak b := by
      unfold peak
      congr 1
      funext z
      exact hsame z
    change star a = star b + ModalGain rest p q
    simp only [ModalGain, hj, false_and, ite_false, star]
    have hins : (b.map RootMask.inside).sum = (a.map RootMask.inside).sum + 1 := by
      simp [a, b, Joined, hj]
      omega
    omega

theorem minimax_reaches {V : Type*} (edge : V → V → Prop) (level : V → ℕ)
    (weight : V → V → WithTop ℚ) (start : V) (beta : V → WithTop ℚ)
    (acyclic : ∀ u v, edge u v → level u < level v)
    (h : Need edge weight start beta) (eps : ℚ) (pos : 0 ≤ eps) (v : V) :
    Reaches (fun x y => edge x y ∧ weight x y ≤ (eps : WithTop ℚ)) start v ↔
      beta v ≤ (eps : WithTop ℚ) := by
  constructor
  · intro path
    induction path with
    | refl => simpa [h.1] using pos
    | @tail u v path step ih =>
      by_cases hv : v = start
      · subst v
        simpa [h.1] using pos
      · exact ((h.2 v hv).2 (Or.inr ⟨u, step.1, rfl⟩)).trans (max_le ih step.2)
  · induction hv : level v using Nat.strong_induction_on generalizing v with
    | ind n ih =>
      intro hbeta
      by_cases hs : v = start
      · subst v
        exact Relation.ReflTransGen.refl
      · rcases (h.2 v hs).1 with htop | ⟨u, he, heq⟩
        · rw [htop] at hbeta
          exact (WithTop.not_top_le_coe eps hbeta).elim
        · rw [heq] at hbeta
          obtain ⟨hu, hw⟩ := max_le_iff.1 hbeta
          have hlu : level u < n := hv ▸ acyclic u v he
          exact (ih (level u) hlu u rfl hu).tail ⟨he, hw⟩


end ToleranceParsimony
