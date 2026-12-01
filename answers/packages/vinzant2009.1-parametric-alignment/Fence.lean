import Alignment

/-! A general separation lemma for appending distinct tags to sequence rows.
A common subsequence worth more than all non-fence positions must use
a separator in each long fence. Its last separator gives a common cut. -/
namespace ParametricAlignment
open List Letter

def sinceSep (a : Word α) (l : Letter α) : Word α :=
  match l with
  | .sep => []
  | _ => l :: a

private theorem sinceSep_clean (t acc : Word α) (ht : guards t = 0) :
    t.foldl sinceSep acc = t.reverse ++ acc := by
  induction t generalizing acc with
  | nil => simp
  | cons a t ih =>
    cases a <;> simp [guards, mass, indicator] at ht <;>
      simp [sinceSep, ih _ ht, List.append_assoc]

private theorem sinceSep_bars (n : Nat) (acc : Word α) :
    (bars (n+1) : Word α).foldl sinceSep acc = [] := by
  induction n generalizing acc with
  | zero => rfl
  | succ n ih =>
    rw [show (bars (n+1+1) : Word α) = sep :: bars (n+1) from replicate_succ ..]
    exact ih _

private theorem sinceSep_split (p t : Word α) (n : Nat) (ht : guards t = 0) :
    (p ++ bars (n+1) ++ t).foldl sinceSep [] = t.reverse := by
  simp [List.foldl_append, sinceSep_bars, sinceSep_clean _ _ ht]

private theorem decompose_fence {c t z : Word α} {F : Nat}
    (hc : guards c < guards z) (ht : guards t = 0)
    (hz : z <+ (c ++ bars F) ++ t) :
    ∃ p u, z = p ++ u ∧ p <+ c ++ bars F ∧ u <+ t ∧
      z.foldl sinceSep [] = u.reverse := by
  obtain ⟨v, u, hvu, hv, hu⟩ := sublist_append_iff.mp hz
  obtain ⟨a, b, hab, ha, hb⟩ := sublist_append_iff.mp hv
  obtain ⟨n, hn, hbn⟩ := sublist_replicate_iff.mp hb
  have hau := mass_mono indicator ha
  have huu := mass_mono indicator hu
  have hgu : guards u = 0 := by
    change mass indicator u = 0
    change mass indicator t = 0 at ht
    omega
  refine ⟨v, u, hvu, hv, hu, ?_⟩
  rw [hvu, hab, hbn]
  cases n with
  | zero =>
    rw [hvu, hab, hbn] at hc
    simp [guards, hgu, mass] at *; omega
  | succ n => exact sinceSep_split a u n hgu

private theorem mass_excluding_seps (w : α → Nat) (s : Nat) :
    ∀ l : Word α, mass (weight w s) l =
      mass (fun a => match a with | .sep => 0 | _ => weight w s a) l + guards l * s := by
  intro l
  induction l with
  | nil => simp [mass, guards]
  | cons a l ih =>
    cases a <;> simp only [mass, guards, indicator, weight, Nat.add_mul, Nat.one_mul,
      Nat.zero_mul, Nat.zero_add] at * <;> omega

/-- The scores of all sufficiently valuable subsequences factor through the
two fenced prefixes and the two separator-free tags. The hypothesis on value
uses an input-derived threshold and makes no assumption about alignments. -/
theorem fence_split (w : α → Nat) (s F : Nat) {a b t u z : Word α}
    (hta : guards t = 0) (htb : guards u = 0) (hg : guards b = guards a)
    (hx : z <+ (a ++ bars F) ++ t) (hy : z <+ (b ++ bars F) ++ u)
    (valuable : mass (weight w s) (a ++ t) < mass (weight w s) z) :
    ∃ p v, z = p ++ v ∧ p <+ a ++ bars F ∧ p <+ b ++ bars F ∧ v <+ t ∧ v <+ u := by
  let f (a : Letter α) := match a with | .sep => 0 | _ => weight w s a
  have hm := mass_mono f hx
  have h0 : f sep = 0 := rfl
  simp only [mass_append, bars, mass_replicate, h0, Nat.mul_zero, Nat.add_zero] at hm
  have h1 := mass_excluding_seps w s z
  have h2 := mass_excluding_seps w s (a ++ t)
  change mass (weight w s) z = mass f z + guards z * s at h1
  change mass (weight w s) (a ++ t) = mass f (a ++ t) + guards (a ++ t) * s at h2
  have hgt : guards a < guards z := by
    apply Nat.lt_of_not_ge
    intro hle
    have hmul := Nat.mul_le_mul_right s hle
    have hga : guards (a ++ t) = guards a := by
      simp only [guards, mass_append] at *; omega
    rw [hga, mass_append f] at h2
    omega
  obtain ⟨p, v, he, hp, hv, hs⟩ := decompose_fence hgt hta hx
  obtain ⟨p', v', he', hp', hv', hs'⟩ := decompose_fence (hg ▸ hgt) htb hy
  have hvv : v = v' := by
    have hr : v.reverse = v'.reverse := hs.symm.trans hs'
    simpa using congrArg List.reverse hr
  subst v'
  have hpp : p = p' := List.append_cancel_right (he.symm.trans he')
  subst p'
  exact ⟨p, v, he, hp, hp', hv, hv'⟩

def tag (a : α) (i r j : Nat) : Word α :=
  replicate i (base a) ++ (replicate r other ++ replicate j (base a))

private theorem tag_embed (a : α) {i r j i' r' j' : Nat}
    (hi : i ≤ i') (hr : r ≤ r') (hj : j ≤ j') : tag a i r j <+ tag a i' r' j' :=
  ((replicate_sublist_replicate _).mpr hi).append
    (((replicate_sublist_replicate _).mpr hr).append ((replicate_sublist_replicate _).mpr hj))

private theorem sub_tag (a : α) {i r j : Nat} {z : Word α} (hz : z <+ tag a i r j) :
    ∃ p q t, p ≤ i ∧ q ≤ r ∧ t ≤ j ∧ z = tag a p q t := by
  obtain ⟨x, y, rfl, hx, hy⟩ := sublist_append_iff.mp hz
  obtain ⟨u, v, rfl, hu, hv⟩ := sublist_append_iff.mp hy
  obtain ⟨p, hp, rfl⟩ := sublist_replicate_iff.mp hx
  obtain ⟨q, hq, rfl⟩ := sublist_replicate_iff.mp hu
  obtain ⟨t, ht, rfl⟩ := sublist_replicate_iff.mp hv
  exact ⟨p, q, t, hp, hq, ht, rfl⟩

private def leading : Word α → Nat
  | base _ :: l => leading l + 1
  | _ => 0

private theorem leading_run (a : α) (n : Nat) (l : Word α) :
    leading (replicate n (base a) ++ l) = n + leading l := by
  induction n with
  | zero => simp
  | succ n ih => simp [replicate_succ, leading, ih]; omega

private theorem tag_runs (a : α) (p q t : Nat) :
    leading (tag a p (q+1) t) = p ∧ leading (tag a p (q+1) t).reverse = t := by
  constructor
  · simp [tag, leading_run, replicate_succ, leading]
  · simp only [tag, reverse_append, reverse_replicate, append_assoc, leading_run]
    simp [replicate_succ, leading]

private theorem tag_middle (a : α) (p q t : Nat) :
    mass (fun x : Letter α => match x with | other => 1 | _ => 0) (tag a p q t) = q := by
  simp [tag]

private theorem tag_score (w : α → Nat) (s : Nat) (a : α) (i r j : Nat) :
    mass (weight w s) (tag a i r j) = r*s + (i+j)*w a := by
  simp only [tag, mass_append, mass_replicate, weight, Nat.add_mul]
  omega

/-- All pairwise tag optima can use every middle letter and nested outer runs. -/
theorem tag_formula (w : α → Nat) (s : Nat) (a : α) (i j i' j' r : Nat)
    (hsize : (i+j)*w a ≤ r*s) :
    let z := tag a (min i i') r (min j j')
    z <+ tag a i r j ∧ z <+ tag a i' r j' ∧
      ∀ v, v <+ tag a i r j → v <+ tag a i' r j' → mass (weight w s) v ≤ mass (weight w s) z := by
  dsimp only
  refine ⟨tag_embed a (by omega) (by omega) (by omega),
    tag_embed a (by omega) (by omega) (by omega), ?_⟩
  intro v hv hv'
  obtain ⟨p, q, t, hp, hq, ht, he⟩ := sub_tag a hv
  obtain ⟨p', q', t', hp', hq', ht', he'⟩ := sub_tag a hv'
  have heq := he.symm.trans he'
  have hmid : q = q' := by
    have hm := congrArg (mass (fun x : Letter α => match x with | other => 1 | _ => 0)) heq
    simpa only [tag_middle] using hm
  subst q'
  rw [he, tag_score, tag_score]
  cases q with
  | zero =>
    have := Nat.mul_le_mul_right (w a) (by omega : p+t ≤ i+j)
    simp only [Nat.zero_mul, Nat.zero_add]
    omega
  | succ q =>
    have hl := congrArg leading heq
    have hr := congrArg (fun x : Word α => leading x.reverse) heq
    simp only [(tag_runs a p q t).1, (tag_runs a p' q t').1] at hl
    change leading (tag a p (q+1) t).reverse = leading (tag a p' (q+1) t').reverse at hr
    rw [(tag_runs a p q t).2, (tag_runs a p' q t').2] at hr
    have hsum : p+t ≤ min i i' + min j j' := by omega
    exact Nat.add_le_add (Nat.mul_le_mul_right s hq) (Nat.mul_le_mul_right (w a) hsum)

/-- Exact optimum on a pair of complete, distinctly tagged sequence rows.
The explicit common subsequence is specified by its existential witness. -/
theorem tagged_formula (w : α → Nat) (s B F : Nat) (a : α) (i j i' j' r : Nat)
    (gs : List (Block α)) (hc : ∀ g ∈ gs, g.copies ≤ B)
    (hsize : (i+j)*w a ≤ r*s)
    (hF : mass (weight w s) (upper B gs ++ tag a i r j) < F*s) :
    let X := (upper B gs ++ bars F) ++ tag a i r j
    let Y := (lower B gs ++ bars F) ++ tag a i' r j'
    let V := total w s gs + (gs.length * B + F)*s +
        (r*s + (min i i' + min j j') * w a)
    (∃ z, z <+ X ∧ z <+ Y ∧ mass (weight w s) z = V) ∧
      ∀ z, z <+ X → z <+ Y → mass (weight w s) z ≤ V := by
  dsimp only
  obtain ⟨⟨v, hvx, hvy, hsv⟩, hmax⟩ := separator_formula w s B F F (by omega) gs hc
  obtain ⟨htx, hty, htmax⟩ := tag_formula w s a i j i' j' r hsize
  constructor
  · refine ⟨v ++ tag a (min i i') r (min j j'), hvx.append htx, hvy.append hty, ?_⟩
    rw [mass_append, hsv, tag_score]
  · intro z hx hy
    by_cases hz : mass (weight w s) (upper B gs ++ tag a i r j) < mass (weight w s) z
    · have ht (p q : Nat) : guards (tag a p r q) = 0 := by simp [guards, tag, indicator]
      obtain ⟨p, u, he, hp, hp', hu, hu'⟩ := fence_split w s F (ht i j) (ht i' j')
        (by rw [guards_lower, guards_upper]) hx hy hz
      have hb := hmax p hp hp'
      have htag := htmax u hu hu'
      rw [tag_score] at htag
      rw [he, mass_append]
      exact Nat.add_le_add hb htag
    · rw [Nat.add_mul]
      omega

end ParametricAlignment
