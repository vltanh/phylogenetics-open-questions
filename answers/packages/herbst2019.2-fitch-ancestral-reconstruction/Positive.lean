import Literal

/-! A two-candidate estimator with a fair-leaf guarantee for every alphabet.
For r ≥ 4 its four orbit laws are U₁, H₁, U₂, H₂. On a disjoint pair of
messages it retains one uniform representative from each child. -/
namespace Fitch.Positive
open Fitch

private theorem mean_pair_bound (a b : Mix α) (f : α → ℝ) (join : α → α → Mix α)
    (h : ∀ x y, (f x + f y)/2 ≤ (join x y).mean f) :
    (a.mean f + b.mean f)/2 ≤ (a.bind fun x => b.bind fun y => join x y).mean f := by
  simp only [Mix.mean_bind]
  apply le_trans _ (a.mono fun x => b.mono (h x))
  have inner (x : α) : b.mean (fun y => (f x + f y)/2) = (1/2)*b.mean f+(1/2)*f x := by
    rw [← b.affine (1/2) ((1/2)*f x) f]
    apply b.congr_mean; intro; ring
  simp_rw [inner]
  rw [show (fun x => (1/2)*b.mean f+(1/2)*f x) = (fun x => (1/2)*f x+(1/2)*b.mean f) by
    funext x; ring, a.affine]
  linarith

private theorem tree_bound (r : ℕ) (f : α → ℝ) (start : α) (hstart : f start = 1)
    (across : Prob → Mix α → Mix α)
    (hacross : ∀ p m, (across p m).mean f = transfer r p.val (m.mean f))
    (join : α → α → Mix α) (hjoin : ∀ a b, (f a + f b)/2 ≤ (join a b).mean f)
    (rec : Tree → Mix α) (hleaf : rec .leaf = .pure start)
    (hfork : ∀ p q a b, rec (.fork p q a b) =
      (across p (rec a)).bind (fun x => (across q (rec b)).bind (join x))) (t : Tree) :
    coin r t ≤ (rec t).mean f := by
  induction t with
  | leaf => simp [hleaf, coin, Mix.mean,hstart]
  | fork p q a b ha hb =>
    rw [hfork]
    apply le_trans _ (mean_pair_bound _ _ _ join hjoin)
    rw [hacross,hacross]
    simp only [coin,transfer]
    linarith [mul_le_mul_of_nonneg_left ha p.property.1,mul_le_mul_of_nonneg_left hb q.property.1]

-- First bit: two elements (otherwise one). Second bit: conditioned to contain the truth.
abbrev Small := Bool × Bool

def card (i : Bool) : ℝ := if i then 2 else 1
noncomputable def value (R : ℝ) (a : Small) : ℝ := if a.2 then 1/card a.1 else 1/R

private theorem card_bounds (i : Bool) : 1 ≤ card i ∧ card i ≤ 2 := by
  cases i <;> norm_num [card]

noncomputable def ratio (a b : ℝ) (ha : 0 ≤ a) (hb : 0 < b) (hab : a ≤ b) : Prob :=
  ⟨a/b, div_nonneg ha hb.le,(div_le_one hb).mpr hab⟩

/-- Fold a size-k message whose conditional inclusion probability is h.
The mixing weight is (R h - k)/(R-k). -/
noncomputable def included (R : ℝ) (hR : 4 ≤ R) (k : Bool) (h : ℝ)
    (lo : card k ≤ R*h) (hi : h ≤ 1) : Mix Small :=
  .blend (ratio (R*h-card k) (R-card k) (by linarith)
    (by linarith [(card_bounds k).2]) (by nlinarith)) (.pure (k,true)) (.pure (k,false))

private theorem included_value (R : ℝ) (hR : 4 ≤ R) (k : Bool) (h : ℝ) (lo hi) :
    (included R hR k h lo hi).mean (value R) = h/card k := by
  have h1 : R-card k ≠ 0 := by linarith [(card_bounds k).2]
  have h2 : card k ≠ 0 := by linarith [(card_bounds k).1]
  simp only [included, Mix.mean, ratio, value, if_true, if_false, Bool.false_eq_true]
  field_simp [h1,h2,show R ≠ 0 by linarith]
  ring

/-- First expose one uniform member of the second set, then its other member, if present. -/
noncomputable def overlaps (R : ℝ) (hR : 4 ≤ R) (i j : Bool) : Mix ℕ :=
  let h := card_bounds i
  let first := ratio (card i) R (by linarith) (by linarith) (by linarith)
  let afterHit := ratio (card i-1) (R-1) (by linarith) (by linarith) (by linarith)
  let afterMiss := ratio (card i) (R-1) (by linarith) (by linarith) (by linarith)
  .blend first
    (if j then .blend afterHit (.pure 2) (.pure 1) else .pure 1)
    (if j then .blend afterMiss (.pure 1) (.pure 0) else .pure 0)

noncomputable def mixedEvent (R : ℝ) (hR : 4 ≤ R) (i : Bool) (k : ℕ) : Mix Small :=
  let h := card_bounds i
  if k = 0 then included R hR true (1/card i)
    (by change 2 ≤ R*(1/card i); rw [mul_one_div,le_div_iff₀ (by linarith)]; linarith)
    ((div_le_one (by linarith)).mpr h.1)
  else if k = 1 then included R hR false (1/card i)
    (by change 1 ≤ R*(1/card i); rw [mul_one_div,le_div_iff₀ (by linarith)]; linarith)
    ((div_le_one (by linarith)).mpr h.1)
  else .pure (i,true)

private theorem mixedEvent_value (R : ℝ) (hR : 4 ≤ R) (i : Bool) (k : ℕ) :
    (mixedEvent R hR i k).mean (value R) = if k=0 then (1/card i)/2 else 1/card i := by
  by_cases hk : k=0
  · simp [mixedEvent,hk,included_value,card]
  · by_cases hk' : k=1
    · simp [mixedEvent,hk,hk',included_value,card]
    · simp [mixedEvent,hk,hk',Mix.mean,value]

noncomputable def mixed (R : ℝ) (hR : 4 ≤ R) (i j : Bool) : Mix Small :=
  (overlaps R hR i j).bind (mixedEvent R hR i)

private theorem mixed_bound (R : ℝ) (hR : 4 ≤ R) (i j : Bool) :
    (1/card i+1/R)/2 ≤ (mixed R hR i j).mean (value R) := by
  simp only [mixed, Mix.mean_bind, mixedEvent_value]
  let g := fun (k : ℕ) => if k=0 then (1/card i)/2 else 1/card i
  have c := card_bounds i
  have cpos : 0 < card i := by linarith
  have gr : (1/card i)/2 ≤ 1/card i := by linarith [one_div_pos.mpr cpos]
  have lower (m : Mix ℕ) : (1/card i)/2 ≤ m.mean g := by
    rw [← m.mean_const ((1/card i)/2)]
    apply m.mono; intro k; dsimp [g]; split <;> linarith
  let first := ratio (card i) R (by linarith) (by linarith) (by linarith)
  have iden : (1/card i+1/R)/2 = first.val*(1/card i)+(1-first.val)*((1/card i)/2) := by
    dsimp [first,ratio]; field_simp [cpos.ne',show R ≠ 0 by linarith]; ring
  change _ ≤ (overlaps R hR i j).mean g
  rw [iden]
  unfold overlaps
  simp only [Mix.mean]
  apply add_le_add
  · apply le_of_eq
    congr 1
    cases j <;> simp [g,Mix.mean]
    ring
  · exact mul_le_mul_of_nonneg_left (lower _) (sub_nonneg.mpr first.property.2)

noncomputable def join (R : ℝ) (hR : 4 ≤ R) (a b : Small) : Mix Small :=
  match a.2,b.2 with
  | false,false => (overlaps R hR a.1 b.1).bind fun k => .pure (decide (k≠1),false)
  | true,false => mixed R hR a.1 b.1
  | false,true => mixed R hR b.1 a.1
  | true,true =>
    if a.1 && b.1 then .blend (ratio 1 (R-1) (by norm_num) (by linarith) (by linarith))
      (.pure (true,true)) (.pure (false,true)) else .pure (false,true)

private theorem join_bound (R : ℝ) (hR : 4 ≤ R) (a b : Small) :
    (value R a + value R b)/2 ≤ (join R hR a b).mean (value R) := by
  obtain ⟨i,ai⟩ := a; obtain ⟨j,bj⟩ := b
  cases ai <;> cases bj
  · simp [join,Mix.mean_bind,Mix.mean,value,Mix.mean_const]
  · simpa [join,value,add_comm] using mixed_bound R hR j i
  · simpa [join,value] using mixed_bound R hR i j
  · have h := (div_le_one (show 0 < R-1 by linarith)).mpr (show 1 ≤ R-1 by linarith)
    rw [one_div] at h
    cases i <;> cases j <;> norm_num [join,value,card,Mix.mean,ratio]
    linarith

noncomputable def across (p : Prob) (m : Mix Small) : Mix Small :=
  .blend p m (m.bind fun a => .pure (a.1,false))

noncomputable def lawLarge (r : ℕ) (hr : 4 ≤ (r : ℝ)) : Tree → Mix Small
  | .leaf => .pure (false,true)
  | .fork p q a b => (across p (lawLarge r hr a)).bind
      (fun x => (across q (lawLarge r hr b)).bind (join r hr x))

theorem two_candidate_large (r : ℕ) (hr : 4 ≤ (r : ℝ)) (t : Tree) :
    coin r t ≤ (lawLarge r hr t).mean (value r) := by
  apply tree_bound r (value r) (false,true) (by norm_num [value,card]) across _ (join r hr)
    (join_bound r hr) (lawLarge r hr) rfl (by intros; rfl) t
  intro p m
  simp [across,Mix.mean_bind,Mix.mean,value,transfer,Mix.mean_const]

/-- For two or three states ordinary Fitch is used; a three-element result is the
whole alphabet and is thinned to a uniform pair. -/
def thin (r : ℕ) (hr : 2 ≤ r) (a : Atom r) : Atom r :=
  if size a ≤ 2 then a else (⟨1,by omega⟩,false)

theorem thin_size (r : ℕ) (hr : 2 ≤ r) (a : Atom r) : size (thin r hr a) ≤ 2 := by
  unfold thin; split <;> simp_all [size]

private theorem thin_score (r : ℕ) (hr : 2 ≤ r) (hr3 : r ≤ 3) (a : Atom r) :
    accuracy r (thin r hr a) = accuracy r a := by
  unfold thin
  split
  · rfl
  · have eq : size a = r := by have := a.1.isLt; unfold size at *; omega
    simp [accuracy,score,eq]

noncomputable def lowJoin (r : ℕ) (hr : 2 ≤ r) (a b : Atom r) :=
  (mergeAtom r a b).bind (fun z => .pure (thin r hr z))

noncomputable def lawLow (r : ℕ) (hr : 2 ≤ r) : Tree → Mix (Atom r)
  | .leaf => .pure (⟨0,by omega⟩,true)
  | .fork p q a b => (stem p (lawLow r hr a)).bind
      (fun x => (stem q (lawLow r hr b)).bind (lowJoin r hr x))

theorem two_candidate_low (r : ℕ) (hr : 2 ≤ r) (hr3 : r ≤ 3) (t : Tree) :
    coin r t ≤ (lawLow r hr t).mean (accuracy r) := by
  apply tree_bound r (accuracy r) (⟨0,by omega⟩,true) (by simp [accuracy,score,size])
    stem stem_accuracy (lowJoin r hr) _ (lawLow r hr) rfl (by intros; rfl) t
  intro a b
  simp only [lowJoin,Mix.mean_bind,Mix.mean,thin_score r hr hr3]
  exact mergeAtom_bound (small_tables r hr (by omega)) a b

noncomputable def twoCandidateAccuracy (r : ℕ) (hr : 2 ≤ r) (t : Tree) : ℝ :=
  if h : 4 ≤ (r : ℝ) then (lawLarge r h t).mean (value r) else (lawLow r hr t).mean (accuracy r)

theorem two_candidate_all_alphabets (r : ℕ) (hr : 2 ≤ r) (t : Tree) :
    coin r t ≤ twoCandidateAccuracy r hr t := by
  unfold twoCandidateAccuracy
  split
  · exact two_candidate_large _ _ _
  · apply two_candidate_low _ hr _ t
    by_contra! h; have : (4 : ℝ) ≤ r := by exact_mod_cast h
    contradiction

end Fitch.Positive
