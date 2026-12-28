module

public import EskinNoisyPPH.Witnesses

public section

namespace EskinNoisyPPH

variable {n m v : ℕ}

private noncomputable def depth (t : LabelledTree n m v) (u : Fin (v + 1)) : ℕ :=
  Nat.find (t.reachesRoot u)

private theorem depth_parent_lt (t : LabelledTree n m v) {u : Fin (v + 1)} (hu : u ≠ t.root) :
    depth t (t.parent u) < depth t u := by
  have hroot : (t.parent^[depth t u]) u = t.root := Nat.find_spec (t.reachesRoot u)
  cases h : depth t u with
  | zero => rw [h] at hroot; exact (hu hroot).elim
  | succ k =>
    rw [h, Function.iterate_succ_apply] at hroot
    exact Nat.lt_succ_of_le (Nat.find_min' (t.reachesRoot (t.parent u)) hroot)

private theorem depth_iterate_le (t : LabelledTree n m v) (a : ℕ) (u : Fin (v + 1)) :
    depth t ((t.parent^[a]) u) ≤ depth t u := by
  induction a generalizing u with
  | zero => rfl
  | succ a ih =>
    rw [Function.iterate_succ_apply]
    apply (ih (t.parent u)).trans
    by_cases h : u = t.root
    · simp [h, t.rootFixed]
    · exact (depth_parent_lt t h).le

private theorem changed_of_distinct (t : LabelledTree n m v) (j : Fin m) (a : ℕ)
    {u : Fin (v + 1)} (hroot : (t.parent^[a]) u = t.root)
    (hd : t.label u j ≠ t.label t.root j) :
    ∃ (w : Fin (v + 1)) (b : ℕ), (t.parent^[b]) u = w ∧
      t.label w j ≠ t.label (t.parent w) j := by
  induction a generalizing u with
  | zero => exact (hd (congrArg (fun x => t.label x j) hroot)).elim
  | succ a ih =>
    by_cases h : t.label u j = t.label (t.parent u) j
    · obtain ⟨w, b, hb, hw⟩ := ih (by simpa only [Function.iterate_succ_apply] using hroot)
        (by simpa only [h] using hd)
      exact ⟨w, b + 1, by simpa only [Function.iterate_succ_apply] using hb, hw⟩
    · exact ⟨u, 0, rfl, h⟩

private theorem label_at_changed (t : LabelledTree n m v) (j : Fin m) {w : Fin (v + 1)}
    (hw : t.label w j ≠ t.label (t.parent w) j)
    (a : ℕ) {u : Fin (v + 1)} (h : (t.parent^[a]) u = w) :
    t.label u j = t.label w j := by
  induction a generalizing u with
  | zero => exact congrArg (fun x => t.label x j) h
  | succ a ih =>
    by_cases hu : t.label u j = t.label (t.parent u) j
    · exact hu.trans (ih (by simpa only [Function.iterate_succ_apply] using h))
    · exact congrArg (fun x => t.label x j) (t.changesOnce j u w hu hw)

private theorem differs_at_changed (t : LabelledTree n m v) (j : Fin m) {w : Fin (v + 1)}
    (hw : t.label w j ≠ t.label (t.parent w) j) :
    t.label w j ≠ t.label t.root j := by
  intro he
  have hn : w ≠ t.root := by
    intro h
    subst w
    exact hw (by rw [t.rootFixed])
  obtain ⟨a, hr⟩ := t.reachesRoot (t.parent w)
  obtain ⟨w', b, hh, hd⟩ := changed_of_distinct t j a hr (fun he' => hw (he.trans he'.symm))
  have eq := t.changesOnce j w' w hd hw
  have hdepth := depth_iterate_le t b (t.parent w)
  rw [hh, eq] at hdepth
  exact (depth_parent_lt t hn).not_ge hdepth

private theorem change_iff_iterate (t : LabelledTree n m v) (j : Fin m) {w : Fin (v + 1)}
    (hw : t.label w j ≠ t.label (t.parent w) j) (u : Fin (v + 1)) :
    t.label u j ≠ t.label t.root j ↔ ∃ a : ℕ, (t.parent^[a]) u = w := by
  constructor
  · intro hu
    obtain ⟨a, ha⟩ := t.reachesRoot u
    obtain ⟨w', b, hb, hc⟩ := changed_of_distinct t j a ha hu
    exact ⟨b, hb.trans (t.changesOnce j w' w hc hw)⟩
  · rintro ⟨a, ha⟩
    rw [label_at_changed t j hw a ha]
    exact differs_at_changed t j hw

private theorem rooted_pair_omission (t : LabelledTree n m v) (j k : Fin m) :
    ∃ a : Bool × Bool, a ≠ (t.label t.root j, t.label t.root k) ∧
      ∀ u, (t.label u j, t.label u k) ≠ a := by
  let r := t.label t.root
  by_cases hboth : ∃ u, (t.label u j, t.label u k) = (!(r j), !(r k))
  · obtain ⟨u, hu⟩ := hboth
    obtain ⟨hj, hk⟩ := Prod.mk.inj hu
    have not_bit (b : Bool) : (!b) ≠ b := by cases b <;> decide
    obtain ⟨a, ha⟩ := t.reachesRoot u
    obtain ⟨w₁, b₁, hb₁, hc₁⟩ := changed_of_distinct t j a ha (hj ▸ not_bit (r j))
    obtain ⟨w₂, b₂, hb₂, hc₂⟩ := changed_of_distinct t k a ha (hk ▸ not_bit (r k))
    by_cases h : b₁ ≤ b₂
    · have hpath : (t.parent^[b₂ - b₁]) w₁ = w₂ := by
        rw [← hb₁, ← Function.iterate_add_apply, Nat.sub_add_cancel h, hb₂]
      refine ⟨(!(r j), r k), fun he => not_bit (r j) (Prod.mk.inj he).1, ?_⟩
      intro u' he
      obtain ⟨h₁, h₂⟩ := Prod.mk.inj he
      obtain ⟨c, hc⟩ := (change_iff_iterate t j hc₁ u').mp (h₁ ▸ not_bit (r j))
      have h₂' : t.label u' k ≠ r k := (change_iff_iterate t k hc₂ u').mpr
        ⟨b₂ - b₁ + c, by rw [Function.iterate_add_apply, hc, hpath]⟩
      exact h₂' h₂
    · have hpath : (t.parent^[b₁ - b₂]) w₂ = w₁ := by
        rw [← hb₂, ← Function.iterate_add_apply, Nat.sub_add_cancel (Nat.le_of_lt (Nat.lt_of_not_ge h)), hb₁]
      refine ⟨(r j, !(r k)), fun he => not_bit (r k) (Prod.mk.inj he).2, ?_⟩
      intro u' he
      obtain ⟨h₁, h₂⟩ := Prod.mk.inj he
      obtain ⟨c, hc⟩ := (change_iff_iterate t k hc₂ u').mp (h₂ ▸ not_bit (r k))
      have h₁' : t.label u' j ≠ r j := (change_iff_iterate t j hc₁ u').mpr
        ⟨b₁ - b₂ + c, by rw [Function.iterate_add_apply, hc, hpath]⟩
      exact h₁' h₁
  · refine ⟨(!(r j), !(r k)), ?_, fun u hu => hboth ⟨u, hu⟩⟩
    intro h
    have hb := (Prod.mk.inj h).1
    cases r j <;> simp_all

/-- For both known and free ancestry, an actual perfect-phylogeny witness passes every pair test. -/
theorem tree_implies_pair_tests (fixed : Option (Hap m)) (h : Phase n m)
    (ht : admitsTree fixed h) : allPairTests fixed h := by
  obtain ⟨v, t, hr, hs⟩ := ht
  intro j k _
  obtain ⟨a, ha, habsent⟩ := rooted_pair_omission t j k
  refine ⟨a, ?_, ?_⟩
  · intro r hfixed
    rw [← hr r hfixed]
    exact ha
  · rintro ⟨i, copy, he⟩
    exact habsent (t.sample i copy) (by simpa only [hs] using he)

end EskinNoisyPPH
