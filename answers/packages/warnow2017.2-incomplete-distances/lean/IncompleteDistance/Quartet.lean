module

public import IncompleteDistance.Hierarchy

@[expose] public section

namespace IncompleteDistance

open Finset
variable {n : ℕ} {a : Fin n} {T : Tree n a} {E : Mask n} {D : Distance n} {g ε : ℝ} {x y z : Fin n}

private noncomputable def call (g : ℝ) (s t u : Option ℝ) : Option Resolution :=
  match s, t, u with
  | some i, some j, some k => some (smallest i j k)
  | none, some j, some k =>
      some (if |j-k| ≤ g then .ab_cd else if j < k then .ac_bd else .ad_bc)
  | some i, none, some k =>
      some (if |i-k| ≤ g then .ac_bd else if i < k then .ab_cd else .ad_bc)
  | some i, some j, none =>
      some (if |i-j| ≤ g then .ad_bc else if i < j then .ab_cd else .ac_bd)
  | _, _, _ => none

private def Near (d ε : ℝ) (s : Option ℝ) :=
  ∀ i, s = some i → |i-d| ≤ 2 * ε

private def Enough (s t u : Option ℝ) (g ε : ℝ) :=
  ε < g/2 ∧ (s = none → t ≠ none ∧ u ≠ none ∧ ε < g/4) ∧
  (t = none → u ≠ none ∧ ε < g/4) ∧ (u = none → ε < g/4)

private theorem strict {i j a b : ℝ} (gap : a + 2*g ≤ b)
    (ni : |i-a| ≤ 2*ε) (nj : |j-b| ≤ 2*ε) (small : ε < g/2) :
    i < j ∧ (ε < g/4 → ¬ |i-j| ≤ g ∧ ¬ |j-i| ≤ g) := by
  rw [abs_le] at ni nj
  refine ⟨by linarith, ?_⟩
  intro h
  simp only [abs_le]
  constructor <;> intro k <;> linarith

private theorem tied {i j b : ℝ} (ni : |i-b| ≤ 2*ε) (nj : |j-b| ≤ 2*ε)
    (small : ε < g/4) : |i-j| ≤ g := by
  rw [abs_le] at ni nj ⊢
  constructor <;> linarith

private theorem winner0 {s t u : Option ℝ} {a b : ℝ} (eg : Enough s t u g ε)
    (gap : a + 2*g ≤ b) (ns : Near a ε s) (nt : Near b ε t) (nu : Near b ε u) :
    call g s t u = some .ab_cd := by
  cases s <;> cases t <;> cases u <;>
    simp [Enough, Near, call, smallest] at eg ns nt nu ⊢
  · intro h; exact False.elim (h.not_ge (tied nt nu eg.2))
  · obtain ⟨h,k⟩ := strict gap ns nu eg.1
    simp [h,(k eg.2).1]
  · obtain ⟨h,k⟩ := strict gap ns nt eg.1
    simp [h,(k eg.2).1]
  · simp [(strict gap ns nt eg).1.le, (strict gap ns nu eg).1.le]

private theorem winner1 {s t u : Option ℝ} {a b : ℝ} (eg : Enough s t u g ε)
    (gap : a + 2*g ≤ b) (ns : Near b ε s) (nt : Near a ε t) (nu : Near b ε u) :
    call g s t u = some .ac_bd := by
  cases s <;> cases t <;> cases u <;>
    simp [Enough, Near, call, smallest] at eg ns nt nu ⊢
  · obtain ⟨h,k⟩ := strict gap nt nu eg.1
    simp [h,(k eg.2).1]
  · intro h; exact False.elim (h.not_ge (tied ns nu eg.2))
  · obtain ⟨h,k⟩ := strict gap nt ns eg.1
    simp [h.not_gt,(k eg.2).2]
  · simp [(strict gap nt ns eg).1.not_ge, (strict gap nt nu eg).1.le]

private theorem winner2 {s t u : Option ℝ} {a b : ℝ} (eg : Enough s t u g ε)
    (gap : a + 2*g ≤ b) (ns : Near b ε s) (nt : Near b ε t) (nu : Near a ε u) :
    call g s t u = some .ad_bc := by
  cases s <;> cases t <;> cases u <;>
    simp [Enough, Near, call, smallest] at eg ns nt nu ⊢
  · obtain ⟨h,k⟩ := strict gap nu nt eg.1
    simp [h.not_gt,(k eg.2).2]
  · obtain ⟨h,k⟩ := strict gap nu ns eg.1
    simp [h.not_gt,(k eg.2).2]
  · intro h; exact False.elim (h.not_ge (tied ns nt eg.2))
  · simp [(strict gap nu ns eg).1.not_ge, (strict gap nu nt eg).1.not_ge]

private theorem sumNear (acc : noise E D T.distance ε)
    {b c d e : Fin n} (h1 : b ≠ c) (h2 : d ≠ e) :
    Near (T.distance b c + T.distance d e) ε (pairSums E D b c d e) := by
  unfold Near pairSums
  split
  next h =>
    intro i eq
    cases eq
    have h3 := abs_le.mp (acc b c h1 h.1)
    have h4 := abs_le.mp (acc d e h2 h.2)
    rw [abs_le]
    constructor <;> linarith
  · simp

private theorem enough (hs : ε < g/4) (hm : matchingMissing E)
    (acc : noise E D T.distance ε) (hd : [a,x,y,z].Nodup) :
    Enough (pairSums E D a x y z) (pairSums E D a y x z) (pairSums E D a z x y) g ε := by
  simp at hd
  have h (i j k : Fin n) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
      observed E i j ∨ observed E i k := by
    by_contra! hn
    exact hm i j k (by simp [hij,hik,hjk]) hn
  have h1 := h a x y hd.1.1 hd.1.2.1 hd.2.1.1
  have he : 0 ≤ ε := by
    rcases h1 with h1|h1
    · exact le_trans (abs_nonneg _) (acc a x hd.1.1 h1)
    · exact le_trans (abs_nonneg _) (acc a y hd.1.2.1 h1)
  have h2 := h a x z hd.1.1 hd.1.2.2 hd.2.1.2
  have h3 := h a y z hd.1.2.1 hd.1.2.2 hd.2.2
  have h4 := h x a y (Ne.symm hd.1.1) hd.2.1.1 hd.1.2.1
  have h5 := h x a z (Ne.symm hd.1.1) hd.2.1.2 hd.1.2.2
  have h6 := h x y z hd.2.1.1 hd.2.1.2 hd.2.2
  have h7 := h y a x (Ne.symm hd.1.2.1) (Ne.symm hd.2.1.1) hd.1.1
  have h8 := h y a z (Ne.symm hd.1.2.1) hd.2.2 hd.1.2.2
  have h9 := h y x z (Ne.symm hd.2.1.1) hd.2.2 hd.2.1.2
  have h10 := h z a x (Ne.symm hd.1.2.2) (Ne.symm hd.2.1.2) hd.1.1
  have h11 := h z a y (Ne.symm hd.1.2.2) (Ne.symm hd.2.2) hd.1.2.1
  have h12 := h z x y (Ne.symm hd.2.1.2) (Ne.symm hd.2.2) hd.2.1.1
  have hh : ε < g/2 := by linarith
  simp only [Enough,pairSums, observed, hh, hs]
  unfold observed at *
  grind

private theorem decisions (v : T.Valid g) (acc : noise E D T.distance ε)
    (hd : [a,x,y,z].Nodup)
    (eg : Enough (pairSums E D a x y z) (pairSums E D a y x z)
      (pairSums E D a z x y) g ε) :
    (x ∉ T.lca y z → decideQuartet E D g a x y z = some .ab_cd) ∧
    (y ∉ T.lca x z → decideQuartet E D g a x y z = some .ac_bd) ∧
    (z ∉ T.lca x y → decideQuartet E D g a x y z = some .ad_bc) := by
  simp at hd
  obtain ⟨⟨ax,ay,az⟩,⟨xy,xz⟩,yz⟩ := hd
  have xa := Ne.symm ax
  have ya := Ne.symm ay
  have za := Ne.symm az
  have ns := sumNear acc ax yz
  have nt := sumNear acc ay xz
  have nu := sumNear acc az xy
  simp only [Tree.distance, ax,ay,az,xa,ya,za,xy,xz,yz,ite_false,ite_true] at ns nt nu
  have e : decideQuartet E D g a x y z =
      call g (pairSums E D a x y z) (pairSums E D a y x z) (pairSums E D a z x y) := by
    unfold decideQuartet
    cases pairSums E D a x y z <;> cases pairSums E D a y x z <;>
      cases pairSums E D a z x y <;> rfl
  rw [e]
  refine ⟨fun h => ?_,fun h => ?_,fun h => ?_⟩
  · obtain ⟨he,hg⟩ := v.deep ya za xa yz h
    rw [T.lca_comm y x,T.lca_comm z x] at he
    rw [T.lca_comm y x, he] at hg
    rw [he] at nu
    refine winner0 eg (by linarith) ns nt ?_
    convert nu using 1
    ring
  · obtain ⟨he,hg⟩ := v.deep xa za ya xz h
    rw [T.lca_comm z y] at he
    rw [he] at hg nu
    refine winner1 eg (by linarith) ns nt ?_
    convert nu using 1
    ring
  · obtain ⟨he,hg⟩ := v.deep xa ya za xy h
    rw [he] at hg nt
    refine winner2 eg (by linarith) ns ?_ nu
    convert nt using 1
    ring

private theorem conclusion (v : T.Valid g) (acc : noise E D T.distance ε)
    (hd : [a,x,y,z].Nodup)
    (eg : Enough (pairSums E D a x y z) (pairSums E D a y x z)
      (pairSums E D a z x y) g ε) :
    decideQuartet E D g a x y z = some .ad_bc ↔ z ∉ T.lca x y := by
  obtain ⟨p,q,r⟩ := decisions v acc hd eg
  refine ⟨fun h => ?_,r⟩
  simp at hd
  rcases v.triple (Ne.symm hd.1.1) (Ne.symm hd.1.2.1) (Ne.symm hd.1.2.2) hd.2.1.1
    with h'|h'|h'
  · exact h'
  · simp [q h'] at h
  · simp [p h'] at h

private theorem allSeen (D : Distance n) (hs : ε < g/2) (a x y z : Fin n) :
    Enough (pairSums univ D a x y z) (pairSums univ D a y x z)
      (pairSums univ D a z x y) g ε := by simp [Enough, pairSums, observed, hs]

private theorem same {U : Tree n a} (v : T.Valid g) (w : U.Valid g)
    (h : ∀ x y z, [a,x,y,z].Nodup → (z ∉ T.lca x y ↔ z ∉ U.lca x y)) :
    T.clades = U.clades :=
  Subset.antisymm (v.subclades w fun i j k l => (h i j k l).mp)
    (w.subclades v fun i j k l => (h i j k l).mpr)

theorem matchingUnique {n : ℕ} {a : Fin n} (T U : Tree n a) (E : Mask n)
    (D : Distance n) (gap ε : ℝ) (v : T.Valid gap) (w : U.Valid gap)
    (small : ε < gap/4) (matching : matchingMissing E)
    (acc : noise E D T.distance ε) (acc' : noise E D U.distance ε) :
    T.clades = U.clades := by
  apply same v w
  intro x y z hd
  have he := enough small matching acc hd
  exact (conclusion v acc hd he).symm.trans (conclusion w acc' hd he)

theorem completeUnique {U : Tree n a} (v : T.Valid g) (w : U.Valid g)
    (hs : ε < g/2) (acc : noise univ D T.distance ε) (acc' : noise univ D U.distance ε) :
    T.clades = U.clades := by
  apply same v w
  intro x y z hd
  have he := allSeen D hs a x y z
  exact (conclusion v acc hd he).symm.trans (conclusion w acc' hd he)

theorem noisyQuartet (v : T.Valid g) (hs : ε < g/4) (hm : matchingMissing E)
    (acc : noise E D T.distance ε) (hd : [a,x,y,z].Nodup) :
    decideQuartet E D g a x y z = decideQuartet univ T.distance g a x y z := by
  have eg := enough hs hm acc hd
  have he : 0 ≤ ε := by
    have hh := hd
    simp at hh
    by_cases h : observed E a x
    · exact (abs_nonneg _).trans (acc a x hh.1.1 h)
    have hy : observed E a y := by
      by_contra hn
      exact hm a x y (by simp; grind) ⟨h,hn⟩
    exact (abs_nonneg _).trans (acc a y hh.1.2.1 hy)
  obtain ⟨p,q,r⟩ := decisions v acc hd eg
  have tr : noise univ T.distance T.distance 0 := by intro i j _ _; simp
  obtain ⟨p',q',r'⟩ := decisions v tr hd (allSeen _ (by linarith) _ _ _ _)
  simp at hd
  rcases v.triple (Ne.symm hd.1.1) (Ne.symm hd.1.2.1) (Ne.symm hd.1.2.2) hd.2.1.1
    with h|h|h
  · exact (r h).trans (r' h).symm
  · exact (q h).trans (q' h).symm
  · exact (p h).trans (p' h).symm

end IncompleteDistance
