module

public import QuotientHash.Defs

@[expose] public section

namespace QuotientHashChallenge

open QuotientHash

theorem decode_digit (p : Merge) (b : Base) : decode p (digit p b) = replace p b := by
  cases p <;> cases b <;> rfl

theorem decode_injective (p : Merge) : Function.Injective (decode p) := by
  intro a b h
  fin_cases a <;> fin_cases b <;> cases p <;> simp_all [decode]

theorem digit_surjective (p : Merge) : Function.Surjective (digit p) := by
  cases p <;> decide

theorem digit_eq_iff (p : Merge) (a b : Base) :
    digit p a = digit p b ↔ replace p a = replace p b := by
  cases p <;> cases a <;> cases b <;> decide

theorem radix_lt (w : List (Fin 3)) : radix w < 3 ^ w.length := by
  induction w with
  | nil => norm_num [radix]
  | cons d w ih =>
      have hd := d.isLt
      simp only [radix, List.length_cons, pow_succ]
      omega

theorem radix_injective_same_length {u v : List (Fin 3)}
    (hlen : u.length = v.length) (hcode : radix u = radix v) : u = v := by
  induction u generalizing v with
  | nil =>
      cases v with
      | nil => rfl
      | cons d v => simp at hlen
  | cons a u ih =>
      cases v with
      | nil => simp at hlen
      | cons b v =>
          have ha := a.isLt
          have hb := b.isLt
          have hav : a.val = b.val := by simp only [radix] at hcode; omega
          have hab : a = b := Fin.ext hav
          have htail : radix u = radix v := by simp only [radix] at hcode; omega
          have hlength : u.length = v.length := by simpa using hlen
          exact congrArg₂ List.cons hab (ih hlength htail)

theorem key_injective : Function.Injective key := by
  intro u v h
  exact radix_injective_same_length (congrArg Prod.fst h) (congrArg Prod.snd h)

theorem radix_append (u v : List (Fin 3)) :
    radix (u ++ v) = radix u + 3 ^ u.length * radix v := by
  induction u with
  | nil => simp [radix]
  | cons d u ih =>
      simp only [List.cons_append, radix, ih, List.length_cons, pow_succ]
      ring

theorem rolling_forward (old next : Fin 3) (tail : List (Fin 3)) :
    radix (tail ++ [next]) = radix (old :: tail) / 3 + next.val * 3 ^ tail.length := by
  have hdrop : radix (old :: tail) / 3 = radix tail := by
    have ho := old.isLt
    simp only [radix]
    omega
  rw [hdrop, radix_append]
  simp [radix, Nat.mul_comm]

theorem rolling_reverse (next last : Fin 3) (initial : List (Fin 3)) :
    radix (next :: initial) =
      (radix (initial ++ [last]) % 3 ^ initial.length) * 3 + next.val := by
  have hsmall := radix_lt initial
  simp [radix_append, radix, Nat.add_mod, Nat.mul_mod,
    Nat.mod_eq_of_lt hsmall, Nat.mul_comm, Nat.add_comm]

theorem key_eq_iff (p : Merge) (u v : List Base) :
    key (u.map (digit p)) = key (v.map (digit p)) ↔
      u.map (replace p) = v.map (replace p) := by
  have hdecode : Function.Injective (List.map (decode p)) :=
    List.map_injective_iff.mpr (decode_injective p)
  constructor
  · intro h
    have he := congrArg (List.map (decode p)) (key_injective h)
    simpa [List.map_map, Function.comp_def, decode_digit] using he
  · intro h
    apply congrArg key
    apply hdecode
    simpa [List.map_map, Function.comp_def, decode_digit] using h

theorem stats_image_injective {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S T : Finset α) (f : α → β) (hf : Function.Injective f) :
    setStats (S.image f) (T.image f) = setStats S T := by
  have hi : (S.image f ∩ T.image f).card = (S ∩ T).card := by
    rw [← Finset.image_inter S T hf, Finset.card_image_of_injective _ hf]
  have hu : (S.image f ∪ T.image f).card = (S ∪ T).card := by
    rw [← Finset.image_union, Finset.card_image_of_injective _ hf]
  simp only [setStats, Finset.card_image_of_injective _ hf, hi, hu]

theorem decode_projected (p : Merge) (S : Finset (List Base)) :
    (projected p (twoStrands S)).image (List.map (decode p)) = literalSet p S := by
  simp [projected, literalSet, Finset.image_image, List.map_map,
    Function.comp_def, decode_digit]

theorem exact_statistics (p : Merge) (S T : Finset (List Base)) :
    setStats (encoded p S) (encoded p T) = setStats (literalSet p S) (literalSet p T) := by
  calc
    setStats (encoded p S) (encoded p T) =
        setStats (projected p (twoStrands S)) (projected p (twoStrands T)) :=
      stats_image_injective _ _ key key_injective
    _ = setStats ((projected p (twoStrands S)).image (List.map (decode p)))
        ((projected p (twoStrands T)).image (List.map (decode p))) :=
      (stats_image_injective _ _ (List.map (decode p))
        (List.map_injective_iff.mpr (decode_injective p))).symm
    _ = setStats (literalSet p S) (literalSet p T) := by
      rw [decode_projected, decode_projected]

theorem exact_jaccard (p : Merge) (S T : Finset (List Base)) :
    jaccard (encoded p S) (encoded p T) = jaccard (literalSet p S) (literalSet p T) := by
  have hs := exact_statistics p S T
  have hi := congrArg (fun x : ℕ × ℕ × ℕ × ℕ => x.2.2.1) hs
  have hu := congrArg (fun x : ℕ × ℕ × ℕ × ℕ => x.2.2.2) hs
  simp only [setStats] at hi hu
  simp only [jaccard]
  rw [hi, hu]

theorem mem_streamKeys (p : Merge) (ws : List (List Base)) (x : ℕ × ℕ) :
    x ∈ streamKeys p ws ↔ ∃ w ∈ ws,
      x = key (w.map (digit p)) ∨ x = key ((reverseComplement w).map (digit p)) := by
  induction ws with
  | nil => simp [streamKeys]
  | cons w ws ih =>
      simp only [streamKeys, Finset.mem_insert, ih, List.mem_cons]
      aesop

theorem stream_exact (p : Merge) (ws : List (List Base)) :
    streamKeys p ws = encoded p ws.toFinset := by
  ext x
  rw [mem_streamKeys]
  simp only [encoded, projected, twoStrands, Finset.mem_image,
    Finset.mem_union, List.mem_toFinset]
  aesop

theorem stream_merge (p : Merge) (us vs : List (List Base)) :
    streamKeys p (us ++ vs) = streamKeys p us ∪ streamKeys p vs := by
  ext x
  simp only [mem_streamKeys, Finset.mem_union, List.mem_append]
  aesop

theorem complement_descends_iff {α β : Type*} (q : α → β)
    (hq : Function.Surjective q) (c : α → α) :
    (∃ g : β → β, ∀ a, g (q a) = q (c a)) ↔
      ∀ a b, q a = q b → q (c a) = q (c b) := by
  constructor
  · rintro ⟨g, hg⟩ a b hab
    rw [← hg a, ← hg b, hab]
  · intro h
    classical
    refine ⟨fun z => q (c (Classical.choose (hq z))), ?_⟩
    intro a
    exact h _ _ (Classical.choose_spec (hq (q a)))

theorem which_complements_descend (p : Merge) :
    (∃ g : Fin 3 → Fin 3, ∀ b, g (digit p b) = digit p (complement b)) ↔
      p = .AT ∨ p = .CG := by
  rw [complement_descends_iff (digit p) (digit_surjective p) complement]
  cases p <;> decide

theorem strand_shortcut_counterexample :
    jaccard (literalSet .AC { [Base.A] }) (literalSet .AC { [Base.C] }) = 1 / 3 ∧
    jaccard (oneStrandLiteral .AC { [Base.A] })
      (oneStrandLiteral .AC { [Base.C] }) = 1 := by
  norm_num [jaccard, literalSet, oneStrandLiteral, twoStrands,
    reverseComplement, complement, replace, Finset.union_insert, Finset.insert_inter]

theorem alphabet_lower_bound {β : Type*} [Fintype β] (k : ℕ)
    (e : (Fin k → Fin 3) → β) (he : Function.Injective e) :
    3 ^ k ≤ Fintype.card β := by
  simpa using Fintype.card_le_of_injective e he

end QuotientHashChallenge
