module
public import DirectRF.Defs
@[expose] public noncomputable section
namespace DirectRF
open Finset Relation

theorem entry {V : Type} (e : V → V → Prop) (g : V → ℕ) (root : ℕ → V)
    (cross : ∀ a b, e a b → g a ≠ g b → b = root (g b))
    (v z : V) (p : ReflTransGen e v z) (other : g v ≠ g z) :
    ReflTransGen e v (root (g z)) := by
  induction p with
  | refl => exact False.elim (other rfl)
  | @tail a b h step ih =>
    by_cases eq : g a = g b
    · rw [← eq]
      exact ih (fun t => other (t.trans eq))
    · exact (cross a b step eq) ▸ h.tail step

theorem inside {V : Type} (e : V → V → Prop) (g : V → ℕ) (root : ℕ → V)
    (cross : ∀ a b, e a b → g a ≠ g b → b = root (g b))
    (anti : ∀ a b, ReflTransGen e a b → ReflTransGen e b a → a = b)
    (down : ∀ a, ReflTransGen e (root (g a)) a)
    (v z : V) (p : ReflTransGen e v z) (same : g v = g z) :
    ReflTransGen (fun a b => e a b ∧ g a = g b) v z := by
  induction p with
  | refl => exact .refl
  | @tail a b h step ih =>
    by_cases eq : g a = g b
    · exact (ih (same.trans eq.symm)).tail ⟨step, eq⟩
    · have back := down v
      rw [same, ← cross a b step eq] at back
      rw [anti v b (h.tail step) back]

theorem propagate {V : Type} (t r : V → V → Prop) (root : V → V) (time : V → ℕ)
    (scan : Scan t r root time) (s : Finset V) (c : V → Bool) (flat : Flat t s c)
    (v : V) (early : ∀ w ∈ s, time v ≤ time w) (b : V) (edge : Link r v b)
    (safe : b ∉ s) : c b = c (root v) := by
  have reach : ∀ n a, time a < n → time a < time v → c a = c (root a) := by
    intro n
    induction n with
    | zero => intro a h; omega
    | succ n ih =>
      intro a less lt
      by_cases h : a = root a
      · exact congrArg c h
      obtain ⟨p, hp⟩ := scan.2.1 a h
      obtain ⟨he, ht⟩ := scan.1 _ _ hp
      rw [← flat p a hp (fun m => by have := early _ m; omega)
        (fun m => by have := early _ m; omega), ← he]
      exact ih p (by omega) (by omega)
  obtain ⟨eq, p, hp, lt⟩ := scan.2.2 v b edge
  rw [← flat p b hp (fun m => by have := early _ m; omega) safe,
    reach (time v) p lt lt, (scan.1 _ _ hp).1, eq]

theorem certificate {V : Type} {k : ℕ} {e f : V → V → Prop}
    (passes : Passes k e f) (s : Finset V) (c : V → Bool)
    (few : s.card ≤ k) (flat : Flat f s c) : Flat e s c := by
  classical
  induction passes generalizing s c with
  | base spans =>
    have : s = ∅ := card_eq_zero.mp (by omega)
    subst s
    exact spans c flat
  | @step k e f t r u root time scan cover incl keep sub tail ih =>
    have tree : Flat t s c := fun a b h => flat a b (incl a b h)
    have residual : Flat r s c := by
      by_cases h : s.Nonempty
      · obtain ⟨v,hv,early⟩ := exists_min_image s time h
        let d := fun a => if a = v then c (root v) else c a
        have ok : ∀ a, a ∉ s → d a = c a := by
          intro a ha
          have ne : a ≠ v := fun eq => ha (eq.symm ▸ hv)
          simp [d, ne]
        have small : (s.erase v).card ≤ k := by rw [card_erase_of_mem hv]; omega
        have good : Flat u (s.erase v) d := by
          intro a b hu ha hb
          simp only [mem_erase, not_and] at ha hb
          by_cases av : a = v
          · subst a
            by_cases bv : b = v
            · rw [bv]
            rw [ok b (hb bv), propagate t r root time scan s c tree v early b
              (.inl (sub _ _ hu)) (hb bv)]
            simp [d]
          by_cases bv : b = v
          · subst b
            rw [ok a (ha av), propagate t r root time scan s c tree v early a
              (.inr (sub _ _ hu)) (ha av)]
            simp [d]
          rw [ok a (ha av), ok b (hb bv)]
          exact flat a b (keep a b hu) (ha av) (hb bv)
        intro a b hr ha hb
        rw [← ok a ha, ← ok b hb]
        exact ih _ _ small good a b hr (fun m => ha (mem_of_mem_erase m))
          (fun m => hb (mem_of_mem_erase m))
      · have empty := not_nonempty_iff_eq_empty.mp h
        subst s
        exact ih _ _ (by simp) (fun a b hu => flat a b (keep a b hu))
    intro a b h ha hb
    rcases cover a b h with (ht|ht)|hr
    · exact tree a b ht ha hb
    · exact (tree b a ht hb ha).symm
    · exact residual a b hr ha hb

end DirectRF
