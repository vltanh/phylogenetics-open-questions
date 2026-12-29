module

public import MedianBarrier.SharpMetric

@[expose] public section
namespace MedianBarrier

noncomputable section

open Finset

theorem sharp_singleton {n p a : ℕ} (ha : 1 ≤ a) (x y : Letter n p) :
    editTo (sharp a) (3*a) [x] y = sharp a x y := by
  exact edit_singleton _ _ _ _ ((sharp_upper a ha _ _).trans (by omega))

theorem support_dominates {n p a : ℕ} (ha : 1 ≤ a) (S : Block n p)
    (x : Letter n p) (hx : x ≠ .hub) (hm : ∀ i, x = .leaf i → i ∈ S.val) :
    sharp a (.decoy S) x ≤ sharp a .hub x ∧ sharp a .hub x < 3*a ∧
      ((∃ i, x = .leaf i) ∨ x = .decoy S → sharp a (.decoy S) x < sharp a .hub x) := by
  cases x with
  | hub => exact False.elim (hx rfl)
  | leaf i => simp [sharp,hm i rfl]; omega
  | decoy D =>
    by_cases h : D = S
    · subst D; simp [sharp]; omega
    · simp [sharp,h,Ne.symm h]; omega

theorem sharp_pool_forward {n p a : ℕ} (ha : 1 ≤ a) (hn : p ≤ n)
    (w : List (Letter n p)) (hw : SharpPool a w) : Nonhub w := by
  obtain ⟨A,hA,hp,hm⟩ := hw
  obtain ⟨S,hS⟩ := extend_to_block A hp hn
  have h := hm [.decoy S]
  have hb (i : Fin n) (hi : i ∈ A) :
      editTo (sharp a) (3*a) [.decoy S] (.leaf i) = a := by
    rw [sharp_singleton ha]
    simp [sharp,hS hi]
  rw [sum_congr rfl hb] at h
  have hl : w.length = 1 := by
    by_contra h'
    have hlt := sum_lt_sum (s := A) (f := fun _ => a)
      (g := fun i => editTo (sharp a) (3*a) w (.leaf i))
      (fun i _ => le_trans (by omega : a ≤ 3*a) (nonsingleton_edit_lower _ _ _ _ h'))
      (hA.imp (fun i hi => ⟨hi,lt_of_lt_of_le (by omega : a < 3*a)
        (nonsingleton_edit_lower _ _ _ _ h')⟩))
    exact not_lt.mpr h hlt
  obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp hl
  refine ⟨x,?_,rfl⟩
  intro h'
  subst x
  simp only [sharp_singleton ha] at h
  have he (i : Fin n) : sharp a (.hub : Letter n p) (.leaf i) = a+1 := by simp [sharp]
  simp_rw [he] at h
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id] at h
  exact not_lt.mpr h (Nat.mul_lt_mul_of_pos_left (by omega) (card_pos.mpr hA))

theorem sharp_pair_lower {n p a : ℕ} (ha : 1 ≤ a) (w : List (Letter n p))
    {i j : Fin n} (hij : i ≠ j) :
    2*a ≤ editTo (sharp a) (3*a) w (.leaf i) + editTo (sharp a) (3*a) w (.leaf j) := by
  by_cases h : w.length = 1
  · obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp h
    rw [sharp_singleton ha,sharp_singleton ha,sharp_symmetric a x]
    have ht := sharp_triangle a ha (.leaf i) x (.leaf j)
    simpa [show sharp a (.leaf i : Letter n p) (.leaf j) = 2*a by simp [sharp,hij]] using ht
  · have h₁ := nonsingleton_edit_lower (sharp a) (3*a) w (.leaf i) h
    omega

theorem sharp_pool_exact {n p a : ℕ} (ha : 1 ≤ a) (hp : 2 ≤ p) (hn : p ≤ n)
    (w : List (Letter n p)) : SharpPool a w ↔ Nonhub w := by
  refine ⟨sharp_pool_forward ha hn w,?_⟩
  rintro ⟨x,hx,rfl⟩
  cases x with
  | hub => exact False.elim (hx rfl)
  | leaf i =>
    exact ⟨{i},singleton_nonempty _,by simp;omega,by intro z; simp [sharp_singleton ha]⟩
  | decoy S =>
    obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp (show 2 ≤ S.val.card by rw [S.property]; exact hp)
    refine ⟨{i,j},insert_nonempty _ _,by simpa [hij] using hp,fun z => ?_⟩
    simpa [hij,sharp_singleton ha,sharp,hi,hj,two_mul] using sharp_pair_lower ha z hij

theorem common_competitor {n p k : ℕ} (hp : k ≤ p) (hn : p ≤ n) (hk : 0 < k)
    (s : Fin k → Letter n p) (hs : ∀ i, s i ≠ .hub) :
    ∃ S : Block n p, (∀ j i, s j = .leaf i → i ∈ S.val) ∧
      ∃ j, (∃ i, s j = .leaf i) ∨ s j = .decoy S := by
  by_cases h : ∃ j i, s j = .leaf i
  · obtain ⟨j,i,h⟩ := h
    let f (v : Letter n p) := match v with
      | .leaf t => t
      | _ => i
    have hc : (univ.image (fun r => f (s r))).card ≤ p :=
      card_image_le.trans (by simpa using hp)
    obtain ⟨S,hS⟩ := extend_to_block _ hc hn
    exact ⟨S,fun r t ht => hS (mem_image.mpr ⟨r,mem_univ _,by simp [ht,f]⟩),j,Or.inl ⟨i,h⟩⟩
  · let j : Fin k := ⟨0,hk⟩
    cases he : s j with
    | hub => exact False.elim (hs j he)
    | leaf i => exact False.elim (h ⟨j,i,he⟩)
    | decoy S => exact ⟨S,fun r i hi => False.elim (h ⟨r,i,hi⟩),j,Or.inr he⟩

theorem median_stability {n p a k : ℕ} (ha : 1 ≤ a) (hp : k ≤ p) (hn : p ≤ n)
    (hk : 0 < k) (s : Fin k → Letter n p) (hs : ∀ i, s i ≠ .hub)
    (w : List (Letter n p)) (hw : ∀ z, sampleCost a s w ≤ sampleCost a s z) :
    Nonhub w := by
  obtain ⟨S,hS,j,hj⟩ := common_competitor hp hn hk s hs
  have h i := support_dominates ha S (s i) (hs i) (hS i)
  have ht : sampleCost a s [.decoy S] < sampleCost a s [.hub] := by
    simp only [sampleCost,sharp_singleton ha]
    exact sum_lt_sum (fun i _ => (h i).1) ⟨j,mem_univ _,(h j).2.2 hj⟩
  have hlt := lt_of_le_of_lt (hw _) ht
  have hl : w.length = 1 := by
    by_contra hlen
    apply not_le.mpr hlt
    unfold sampleCost
    apply sum_le_sum
    intro i _
    rw [sharp_singleton ha]
    exact (h i).2.1.le.trans (nonsingleton_edit_lower _ _ _ _ hlen)
  obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp hl
  exact ⟨x,fun he => by subst x; exact (lt_irrefl _ hlt),rfl⟩

theorem iterated_pool_exact {n p a : ℕ} (ha : 1 ≤ a) (hp : 2 ≤ p) (hn : p ≤ n)
    (w : List (Letter n p)) : Generated a w ↔ Nonhub w := by
  refine ⟨?_,fun h => .seed ((sharp_pool_exact ha hp hn w).mpr h)⟩
  intro h
  induction h with
  | seed h => exact sharp_pool_forward ha hn _ h
  | step hk hle s _ u hu ih =>
    refine median_stability ha hle hn hk s (fun i => ?_) u hu
    obtain ⟨x,hx,he⟩ := ih i
    exact (List.cons.inj he).1.symm ▸ hx

end

end MedianBarrier
