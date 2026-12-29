module

public import CherryExtrema.Graft

@[expose] public section

namespace CherryExtrema

def excess : Skeleton → ℕ
  | .tip a => a - 1
  | .fork p q => excess p + excess q

def heavy (p : Skeleton) : List ℕ := (counts p).filter (fun a => decide (1 < a))

private theorem valid_fork (p q : Skeleton) : valid (.fork p q) ↔ valid p ∧ valid q := by
  simp [valid, counts, List.mem_append, forall_and, or_imp]

private theorem heavy_fork (p q : Skeleton) : heavy (.fork p q) = heavy p ++ heavy q := by
  simp [heavy, counts]

theorem count_excess (p : Skeleton) (h : valid p) :
    (counts p).sum = (counts p).length + excess p := by
  induction p with
  | tip a =>
    have aPos : 0 < a := h a (by simp [counts])
    simp [counts, excess]
    omega
  | fork p q hp hq =>
    obtain ⟨vp,vq⟩ := (valid_fork p q).mp h
    simp [counts, excess, hp vp, hq vq, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

private theorem heavy_empty (p : Skeleton) (validP : valid p) :
    excess p = 0 ↔ heavy p = [] := by
  induction p with
  | tip a =>
    have aPos : 0 < a := validP a (by simp [counts])
    by_cases h : 1 < a
    · simp [excess, heavy, counts, h, show a - 1 ≠ 0 by omega]
    · have one : a = 1 := by omega
      simp [excess, heavy, counts, one]
  | fork p q hp hq =>
    obtain ⟨vp,vq⟩ := (valid_fork p q).mp validP
    simp [excess, heavy_fork, hp vp, hq vq]

private theorem append_singleton_iff (a b : List ℕ) (x : ℕ) :
    a ++ b = [x] ↔ (a = [] ∧ b = [x]) ∨ (a = [x] ∧ b = []) := by
  cases a with
  | nil => simp
  | cons u us => simp [List.append_eq_nil_iff, and_left_comm, and_comm]

private theorem heavy_single_two (p : Skeleton) (validP : valid p) :
    excess p = 1 ↔ heavy p = [2] := by
  induction p with
  | tip a =>
    have aPos : 0 < a := validP a (by simp [counts])
    by_cases h : 1 < a
    · simp [excess, heavy, counts, h]
    · have one : a = 1 := by omega
      simp [excess, heavy, counts, one]
  | fork p q hp hq =>
    obtain ⟨vp,vq⟩ := (valid_fork p q).mp validP
    rw [excess, heavy_fork, append_singleton_iff, ← heavy_empty p vp, ← heavy_empty q vq,
      ← hp vp, ← hq vq]
    omega

private theorem append_double_of_nonempty (a b : List ℕ) (ha : a ≠ []) (hb : b ≠ [])
    (h : a ++ b = [2,2]) : a = [2] ∧ b = [2] := by
  cases a with
  | nil => contradiction
  | cons x xs =>
    obtain ⟨hx, tail⟩ := List.cons.inj h
    rcases (append_singleton_iff xs b 2).mp tail with ⟨rfl, rfl⟩ | ⟨_, hEmpty⟩
    · simp [hx]
    · exact (hb hEmpty).elim

private theorem optimal_fork (p q : Skeleton) (vp : valid p) (vq : valid q) :
    optimalWeights (.fork p q) ↔ optimalWeights p ∧ optimalWeights q ∧
      (excess p = 0 ∨ excess q = 0 ∨ (excess p = 1 ∧ excess q = 1)) := by
  change ((heavy (.fork p q)).length ≤ 1 ∨ heavy (.fork p q) = [2,2]) ↔ _
  rw [heavy_fork]
  by_cases ep : excess p = 0
  · have hp := (heavy_empty p vp).mp ep
    change ((heavy p ++ heavy q).length ≤ 1 ∨ heavy p ++ heavy q = [2,2]) ↔
      ((heavy p).length ≤ 1 ∨ heavy p = [2,2]) ∧
      ((heavy q).length ≤ 1 ∨ heavy q = [2,2]) ∧ _
    simp [hp, ep]
  by_cases eq : excess q = 0
  · have hq := (heavy_empty q vq).mp eq
    change ((heavy p ++ heavy q).length ≤ 1 ∨ heavy p ++ heavy q = [2,2]) ↔
      ((heavy p).length ≤ 1 ∨ heavy p = [2,2]) ∧
      ((heavy q).length ≤ 1 ∨ heavy q = [2,2]) ∧ _
    simp [hq, eq]
  have hp : heavy p ≠ [] := fun e => ep ((heavy_empty p vp).mpr e)
  have hq : heavy q ≠ [] := fun e => eq ((heavy_empty q vq).mpr e)
  constructor
  · intro h
    have lenP := List.length_pos_of_ne_nil hp
    have lenQ := List.length_pos_of_ne_nil hq
    have equal : heavy p ++ heavy q = [2,2] := by
      rcases h with h | h
      · rw [List.length_append] at h
        omega
      · exact h
    obtain ⟨pTwo, qTwo⟩ := append_double_of_nonempty _ _ hp hq equal
    refine ⟨?_, ?_, Or.inr (Or.inr ⟨(heavy_single_two p vp).mpr pTwo,
      (heavy_single_two q vq).mpr qTwo⟩)⟩
    · change (heavy p).length ≤ 1 ∨ heavy p = [2,2]
      simp [pTwo]
    · change (heavy q).length ≤ 1 ∨ heavy q = [2,2]
      simp [qTwo]
  · rintro ⟨_,_,h⟩
    have both : excess p = 1 ∧ excess q = 1 := (h.resolve_left ep).resolve_left eq
    exact Or.inr (by rw [(heavy_single_two p vp).mp both.1, (heavy_single_two q vq).mp both.2]; rfl)

theorem realization_canonical {p : Skeleton} {t : Shape} (h : t ∈ realizations p) :
    t.canonical = t := by
  cases p with
  | tip a => exact ((mem_shapes t a).mp h).1
  | fork p q =>
    obtain ⟨⟨a,b⟩, _, rfl⟩ := Finset.mem_image.mp h
    exact canonical_idem (.fork a b)

theorem realizations_join (p q : Skeleton) :
    realizations (.fork p q) = ((realizations p) ×ˢ (realizations q)).image
      (fun t => join t.1 t.2) := by
  apply Finset.image_congr
  intro t ht
  obtain ⟨hp,hq⟩ := Finset.mem_product.mp ht
  change (Shape.fork t.1 t.2).canonical = join t.1 t.2
  rw [canonical_fork, realization_canonical hp, realization_canonical hq]

theorem fork_card_le (p q : Skeleton) :
    (realizations (.fork p q)).card ≤ (realizations p).card * (realizations q).card := by
  rw [realizations_join, ← Finset.card_product]
  exact Finset.card_image_le

theorem fork_card_of_singleton (p q : Skeleton)
    (h : (realizations p).card = 1 ∨ (realizations q).card = 1) :
    (realizations (.fork p q)).card = (realizations p).card * (realizations q).card := by
  rw [realizations_join, Finset.card_image_of_injOn, Finset.card_product]
  rintro ⟨a,b⟩ ha ⟨c,d⟩ hc equal
  obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp ha
  obtain ⟨h₃,h₄⟩ := Finset.mem_product.mp hc
  change join a b = join c d at equal
  rcases h with one | one
  · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp one
    change a ∈ realizations p at h₁
    change c ∈ realizations p at h₃
    simp [hx] at h₁ h₃
    have ac : a = c := h₁.trans h₃.symm
    rw [ac, join_comm c b, join_comm c d] at equal
    exact Prod.ext ac (join_right_injective c equal)
  · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp one
    change b ∈ realizations q at h₂
    change d ∈ realizations q at h₄
    simp [hx] at h₂ h₄
    have bd : b = d := h₂.trans h₄.symm
    rw [bd] at equal
    exact Prod.ext (join_right_injective d equal) bd

private theorem skeleton_excess (p : Skeleton) (vp : valid p) :
    (realizations p).card ≤ W (excess p + 1) ∧
    ((realizations p).card = W (excess p + 1) ↔ optimalWeights p) := by
  induction p with
  | tip a =>
    have positive : 0 < a := vp a (by simp [counts])
    by_cases h : 1 < a <;>
      simp [realizations, excess, show a-1+1 = a by omega, W, optimalWeights, counts, h]
  | fork p q hp hq =>
    obtain ⟨vp,vq⟩ := (valid_fork p q).mp vp
    obtain ⟨pBound,pOpt⟩ := hp vp
    obtain ⟨qBound,qOpt⟩ := hq vq
    have ⟨productBound,productEquality⟩ := graft_inequality (excess p+1) (excess q+1) (by omega) (by omega)
    rw [show excess p+1+(excess q+1)-1 = excess p+excess q+1 by omega] at productBound productEquality
    have productCases : W (excess p+1) * W (excess q+1) = W (excess p+excess q+1) ↔
        excess p = 0 ∨ excess q = 0 ∨ (excess p = 1 ∧ excess q = 1) :=
      productEquality.trans (by omega)
    have leW := Nat.mul_le_mul pBound qBound
    have forkLe := fork_card_le p q
    rw [excess]
    refine ⟨forkLe.trans (leW.trans productBound), ?_⟩
    rw [optimal_fork p q vp vq]
    constructor
    · intro eq
      have peq : W (excess p+1) * W (excess q+1) = W (excess p+excess q+1) :=
        le_antisymm productBound (eq ▸ forkLe.trans leW)
      have posP := W_pos (excess p+1) (by omega)
      have posQ := W_pos (excess q+1) (by omega)
      have pEq : (realizations p).card = W (excess p+1) := by
        by_contra! e
        have bad := Nat.mul_lt_mul_of_pos_right (lt_of_le_of_ne pBound e) posQ
        have small := (Nat.mul_le_mul_left (realizations p).card qBound).trans_lt bad
        exact ((forkLe.trans_lt small).trans_le productBound).ne eq
      have qEq : (realizations q).card = W (excess q+1) := by
        by_contra! e
        have bad := Nat.mul_lt_mul_of_pos_left (lt_of_le_of_ne qBound e) posP
        have small := (Nat.mul_le_mul_right (realizations q).card pBound).trans_lt bad
        exact ((forkLe.trans_lt small).trans_le productBound).ne eq
      exact ⟨pOpt.mp pEq, qOpt.mp qEq, productCases.mp peq⟩
    · rintro ⟨op,oq,caseSplit⟩
      have pEq := pOpt.mpr op
      have qEq := qOpt.mpr oq
      have small : (realizations p).card = 1 ∨ (realizations q).card = 1 := by
        rcases caseSplit with e | e | ⟨e,_⟩
        · exact Or.inl (by simpa [e, W_small.1] using pEq)
        · exact Or.inr (by simpa [e, W_small.1] using qEq)
        · exact Or.inl (by simpa [e, W_small.2.1] using pEq)
      rw [fork_card_of_singleton p q small, pEq, qEq]
      exact productCases.mpr caseSplit

theorem skeleton_extremum (p : Skeleton) (hp : valid p) :
    (realizations p).card ≤ W ((counts p).sum - (counts p).length + 1) ∧
    ((realizations p).card = W ((counts p).sum - (counts p).length + 1) ↔ optimalWeights p) := by
  have h := count_excess p hp
  have e : (counts p).sum - (counts p).length = excess p := by omega
  rw [e]
  exact skeleton_excess p hp

theorem cherry_extremum (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    cherryCount a b ≤ W (a+b-1) ∧
    (cherryCount a b = W (a+b-1) ↔ a = 1 ∨ b = 1 ∨ (a=2 ∧ b=2)) := by
  have validCherry : valid (.fork (.tip a) (.tip b)) := by simp [valid, counts, ha, hb]
  have h := skeleton_extremum (.fork (.tip a) (.tip b)) validCherry
  change cherryCount a b ≤ W (a+b-2+1) ∧
    (cherryCount a b = W (a+b-2+1) ↔ optimalWeights (.fork (.tip a) (.tip b))) at h
  have index : a+b-2+1 = a+b-1 := by omega
  rw [index] at h
  refine ⟨h.1, h.2.trans ?_⟩
  change (([a,b].filter (fun x => decide (1 < x))).length ≤ 1 ∨
    [a,b].filter (fun x => decide (1 < x)) = [2,2]) ↔ _
  by_cases aBig : 1 < a <;> by_cases bBig : 1 < b <;>
    simp [aBig,bBig] <;> omega

def concentrate (p : Skeleton) (n : ℕ) : Skeleton :=
  match p with
  | .tip _ => .tip (n+1)
  | .fork p q => .fork (concentrate p n) (concentrate q 0)

private theorem concentrate_data (p : Skeleton) (n : ℕ) :
    sameSkeleton p (concentrate p n) ∧ valid (concentrate p n) ∧
      (counts (concentrate p n)).length = (counts p).length ∧
      excess (concentrate p n) = n ∧ optimalWeights (concentrate p n) := by
  induction p generalizing n with
  | tip a =>
    by_cases h : 1 < n+1 <;>
      simp [concentrate, sameSkeleton, valid, counts, excess, optimalWeights, h]
  | fork p q hp hq =>
    obtain ⟨pShape,pValid,pLength,pExcess,pOptimal⟩ := hp n
    obtain ⟨qShape,qValid,qLength,qExcess,qOptimal⟩ := hq 0
    refine ⟨Or.inl ⟨pShape,qShape⟩, (valid_fork _ _).mpr ⟨pValid,qValid⟩, ?_, ?_, ?_⟩
    · simp [concentrate, counts, pLength, qLength]
    · simp [concentrate, excess, pExcess, qExcess]
    · exact (optimal_fork _ _ pValid qValid).mpr ⟨pOptimal,qOptimal,Or.inr (Or.inl qExcess)⟩

theorem attained (p : Skeleton) (n : ℕ) (hn : (counts p).length ≤ n) :
    ∃ q : Skeleton, sameSkeleton p q ∧ valid q ∧ (counts q).sum = n ∧
      (realizations q).card = W (n - (counts p).length + 1) := by
  let q := concentrate p (n - (counts p).length)
  obtain ⟨shape, validQ, len, extra, optimal⟩ := concentrate_data p (n - (counts p).length)
  have hSize := count_excess q validQ
  change (counts q).length = (counts p).length at len
  change excess q = n - (counts p).length at extra
  have exactN : (counts q).sum = n := by omega
  have eqCard := (skeleton_extremum q validQ).2.mpr optimal
  rw [exactN, len] at eqCard
  exact ⟨q,shape,validQ,exactN,eqCard⟩

end CherryExtrema
