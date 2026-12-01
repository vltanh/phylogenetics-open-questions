import OneSided.Rays
import OneSided.Sound

namespace OneSided
open Vertex

def third (s k : Fin 3) : Fin 3 :=
  if s ≠ 0 ∧ k ≠ 0 then 0 else if s ≠ 1 ∧ k ≠ 1 then 1 else 2

theorem third_ne_s {s k : Fin 3} (h : s ≠ k) : third s k ≠ s := by
  fin_cases s <;> fin_cases k <;> simp_all [third]

theorem third_ne_k {s k : Fin 3} (h : s ≠ k) : third s k ≠ k := by
  fin_cases s <;> fin_cases k <;> simp_all [third]

theorem third_cover {s k t : Fin 3} (h : s ≠ k) (ht : t ≠ k) :
    t = s ∨ t = third s k := by
  fin_cases s <;> fin_cases k <;> fin_cases t <;> simp_all [third]

theorem third_distinct {s k t : Fin 3}
    (hsk : s ≠ k) (hst : s ≠ t) (hkt : k ≠ t) :
    third s k ≠ third s t := by
  fin_cases s <;> fin_cases k <;> fin_cases t <;> simp_all [third]

noncomputable def position {n m : ℕ} (C : Clauses n m)
    (root : Lit n) (a : Fin n → Bool) (s : Fin m → Fin 3) :
    Vertex n m → Lit n × ℝ
  | .center => (root, 0)
  | .hub i => ((i, !(a i)), 100)
  | .lit l => (l, if l.2 = a l.1 then 900 else 1100)
  | .clause j k => if k = s j then (root, 0) else (C j (third (s j) k), 200)

theorem base_symm {n m : ℕ} (C : Clauses n m) (x y : Vertex n m) :
    base C x y = base C y x := by
  classical
  cases x <;> cases y <;> simp [base, eq_comm]

set_option maxHeartbeats 0 in
theorem complete {n m : ℕ} (hn : 2 ≤ n) (C : Clauses n m)
    (hc : Separated C) (hs : Satisfiable C) : Fits C 400 := by
  classical
  obtain ⟨a, ha⟩ := hs
  choose s hs using ha
  let root : Lit n := (⟨0, by omega⟩, false)
  let P := position C root a s
  have nonneg (x : Vertex n m) : 0 ≤ (P x).2 := by
    cases x <;> simp [P, position] <;> split_ifs <;> norm_num
  have litdepth (l : Lit n) :
      900 ≤ (P (lit l)).2 ∧ (P (lit l)).2 ≤ 1100 := by
    simp only [P, position, Prod.snd]
    split_ifs <;> norm_num
  have cdepth (j : Fin m) (k : Fin 3) :
      0 ≤ (P (clause j k)).2 ∧ (P (clause j k)).2 ≤ 200 := by
    simp only [P, position]
    split_ifs <;> norm_num
  let u : Vertex n m → Vertex n m → ℝ := fun x y => rayD (P x) (P y)
  have tu : TreeLike u := ray_tree P nonneg
  have span (x y : Vertex n m) :
      0 ≤ u x y ∧ u x y ≤ (P x).2 + (P y).2 := by
    have h := ray_bounds (P x) (P y) (nonneg x) (nonneg y)
    exact ⟨h.1, h.2.1⟩
  have flip {x y : Vertex n m}
      (h : base C y x ≤ u y x ∧ u y x ≤ base C y x + 400) :
      base C x y ≤ u x y ∧ u x y ≤ base C x y + 400 := by
    rw [base_symm C x y, tu.symm x y]
    exact h
  have vdist (y : Vertex n m) : u center y = (P y).2 := by
    change rayD (root, 0) (P y) = (P y).2
    exact ray_origin root (P y) (nonneg y)
  have vh (i : Fin n) :
      base C center (hub i) ≤ u center (hub i) ∧
        u center (hub i) ≤ base C center (hub i) + 400 := by
    rw [vdist]
    norm_num [base, P, position]
  have vl (l : Lit n) :
      base C center (lit l) ≤ u center (lit l) ∧
        u center (lit l) ≤ base C center (lit l) + 400 := by
    rw [vdist]
    simp only [base]
    constructor <;> linarith [(litdepth l).1, (litdepth l).2]
  have vc (j : Fin m) (k : Fin 3) :
      base C center (clause j k) ≤ u center (clause j k) ∧
        u center (clause j k) ≤ base C center (clause j k) + 400 := by
    rw [vdist]
    simp only [base]
    constructor <;> linarith [(cdepth j k).1, (cdepth j k).2]
  have hh (i j : Fin n) (hij : i ≠ j) :
      base C (hub i) (hub j) ≤ u (hub i) (hub j) ∧
        u (hub i) (hub j) ≤ base C (hub i) (hub j) + 400 := by
    have hr : (i, !(a i)) ≠ (j, !(a j)) :=
      fun e => hij (congrArg Prod.fst e)
    norm_num [base, hij, u, P, position, rayD, hr]
  have hl (i : Fin n) (l : Lit n) :
      base C (hub i) (lit l) ≤ u (hub i) (lit l) ∧
        u (hub i) (lit l) ≤ base C (hub i) (lit l) + 400 := by
    rcases l with ⟨j, b⟩
    by_cases h : i = j
    · subst j
      cases hb : a i <;> cases b <;>
        norm_num [base, u, P, position, rayD, hb]
    · have hr : (i, !(a i)) ≠ (j, b) :=
        fun e => h (congrArg Prod.fst e)
      by_cases hb : b = a j <;> norm_num [base, h, u, P, position, rayD, hr, hb]
  have hcl (i : Fin n) (j : Fin m) (k : Fin 3) :
      base C (hub i) (clause j k) ≤ u (hub i) (clause j k) ∧
        u (hub i) (clause j k) ≤ base C (hub i) (clause j k) + 400 := by
    have h := span (hub i) (clause j k)
    have hp : (P (hub i)).2 = 100 := rfl
    simp only [base]
    constructor <;> linarith [h.1, h.2, hp, (cdepth j k).2]
  have ll (l l' : Lit n) (hne : l ≠ l') :
      base C (lit l) (lit l') ≤ u (lit l) (lit l') ∧
        u (lit l) (lit l') ≤ base C (lit l) (lit l') + 400 := by
    rcases l with ⟨i, b⟩
    rcases l' with ⟨i', b'⟩
    by_cases h : i = i'
    · subst i'
      cases hb : a i <;> cases b <;> cases b' <;>
        simp_all [base, u, P, position, rayD] <;> norm_num
    · by_cases hb : b = a i <;> by_cases hb' : b' = a i' <;>
        norm_num [base, h, u, P, position, rayD, hne, hb, hb']
  have cl (j : Fin m) (k : Fin 3) (l : Lit n) :
      base C (clause j k) (lit l) ≤ u (clause j k) (lit l) ∧
        u (clause j k) (lit l) ≤ base C (clause j k) (lit l) + 400 := by
    by_cases hk : k = s j
    · have hp : P (clause j k) = (root, 0) := by simp [P, position, hk]
      have hd : u (clause j k) (lit l) = (P (lit l)).2 := by
        change rayD (P (clause j k)) (P (lit l)) = _
        rw [hp]
        exact ray_origin root (P (lit l)) (nonneg (lit l))
      simp only [base, hd]
      split_ifs <;> constructor <;> linarith [(litdepth l).1, (litdepth l).2]
    · let t := third (s j) k
      have ht : t ≠ k := third_ne_k (Ne.symm hk)
      have hts : t ≠ s j := third_ne_s (Ne.symm hk)
      have hp : P (clause j k) = (C j t, 200) := by simp [P, position, hk, t]
      have hpos : P (lit l) = (l, if l.2 = a l.1 then 900 else 1100) := rfl
      by_cases he : C j t = l
      · have hi : Involved C j k l := ⟨t, ht, he⟩
        change base C (clause j k) (lit l) ≤
          rayD (P (clause j k)) (P (lit l)) ∧
            rayD (P (clause j k)) (P (lit l)) ≤ base C (clause j k) (lit l) + 400
        rw [hp, hpos]
        simp only [base, if_pos hi, rayD, Prod.fst, Prod.snd, if_pos he]
        by_cases htrue : l.2 = a l.1 <;> norm_num [htrue]
      · by_cases hi : Involved C j k l
        · obtain ⟨q, hq, hql⟩ := hi
          rcases third_cover (Ne.symm hk) hq with hqs | hqt
          · have htrue : l.2 = a l.1 := by rw [← hql, hqs]; exact hs j
            have hinv : Involved C j k l := ⟨q, hq, hql⟩
            change base C (clause j k) (lit l) ≤
              rayD (P (clause j k)) (P (lit l)) ∧
            rayD (P (clause j k)) (P (lit l)) ≤ base C (clause j k) (lit l) + 400
            rw [hp, hpos]
            norm_num [base, hinv, rayD, he, htrue]
          · exfalso
            rw [hqt] at hql
            exact he hql
        · change base C (clause j k) (lit l) ≤
            rayD (P (clause j k)) (P (lit l)) ∧
            rayD (P (clause j k)) (P (lit l)) ≤ base C (clause j k) (lit l) + 400
          rw [hp, hpos]
          simp only [base, if_neg hi, rayD, Prod.fst, Prod.snd, if_neg he]
          split_ifs <;> norm_num
  have cc (j j' : Fin m) (k k' : Fin 3)
      (hne : clause j k ≠ (clause j' k' : Vertex n m)) :
      base C (clause j k) (clause j' k') ≤ u (clause j k) (clause j' k') ∧
        u (clause j k) (clause j' k') ≤ base C (clause j k) (clause j' k') + 400 := by
    by_cases hj : j = j'
    · subst j'
      have hkk : k ≠ k' := fun e => hne (congrArg (clause j) e)
      by_cases hk : k = s j
      · have hk' : k' ≠ s j := fun e => hkk (hk.trans e.symm)
        change base C (clause j k) (clause j k') ≤
          rayD (P (clause j k)) (P (clause j k')) ∧
            rayD (P (clause j k)) (P (clause j k')) ≤ base C (clause j k) (clause j k') + 400
        simp only [base, if_pos rfl, P, position, if_pos hk, if_neg hk']
        norm_num [rayD] <;> split_ifs <;> norm_num
      · by_cases hk' : k' = s j
        · change base C (clause j k) (clause j k') ≤
            rayD (P (clause j k)) (P (clause j k')) ∧
            rayD (P (clause j k)) (P (clause j k')) ≤ base C (clause j k) (clause j k') + 400
          simp only [base, if_pos rfl, P, position, if_pos hk', if_neg hk]
          norm_num [rayD] <;> split_ifs <;> norm_num
        · have ht := third_distinct (Ne.symm hk) (Ne.symm hk') hkk
          have hr : C j (third (s j) k) ≠ C j (third (s j) k') :=
            fun e => ht (hc j (congrArg Prod.fst e))
          norm_num [base, u, P, position, hk, hk', rayD, hr]
    · have h := span (clause j k) (clause j' k')
      simp only [base, if_neg hj]
      constructor <;> linarith [h.1, h.2, (cdepth j k).2, (cdepth j' k').2]
  have bounds (x y : Vertex n m) (hne : x ≠ y) :
      base C x y ≤ u x y ∧ u x y ≤ base C x y + 400 := by
    cases x with
    | center =>
      cases y with
      | center => exact False.elim (hne rfl)
      | hub i => exact vh i
      | lit l => exact vl l
      | clause j k => exact vc j k
    | hub i =>
      cases y with
      | center => exact flip (vh i)
      | hub j => exact hh i j (fun e => hne (congrArg hub e))
      | lit l => exact hl i l
      | clause j k => exact hcl i j k
    | lit l =>
      cases y with
      | center => exact flip (vl l)
      | hub i => exact flip (hl i l)
      | lit l' => exact ll l l' (fun e => hne (congrArg lit e))
      | clause j k => exact flip (cl j k l)
    | clause j k =>
      cases y with
      | center => exact flip (vc j k)
      | hub i => exact flip (hcl i j k)
      | lit l => exact cl j k l
      | clause j' k' => exact cc j j' k k' hne
  refine ⟨pad u, pad_tree u tu, ?_⟩
  intro x y
  by_cases hxy : x = y
  · subst y; norm_num [data, pad]
  · have h := bounds x y hxy
    simp only [data, pad, if_neg hxy]
    constructor <;> linarith [h.1, h.2]

theorem fits_mono {n m : ℕ} (C : Clauses n m) {b b' : ℝ}
    (hb : b ≤ b') (h : Fits C b) : Fits C b' := by
  obtain ⟨d, T, hf⟩ := h
  refine ⟨d, T, fun x y => ⟨(hf x y).1, ?_⟩⟩
  linarith [(hf x y).2]

theorem gap_proof {n m : ℕ} (hn : 2 ≤ n) (C : Clauses n m)
    (hc : Separated C) :
    (Satisfiable C ↔ Fits C 400) ∧ (Satisfiable C ↔ Fits C 402) := by
  constructor
  · constructor
    · exact complete hn C hc
    · intro h; exact sound hn C hc (fits_mono C (by norm_num) h)
  · constructor
    · intro h; exact fits_mono C (by norm_num) (complete hn C hc h)
    · exact sound hn C hc

end OneSided
