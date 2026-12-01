import FixedTimeCophylogeny.Defs
namespace FixedTimeCophylogeny

local instance (u v : HostVertex) : Decidable (reaches u v) :=
  inferInstanceAs (Decidable (v ∈ descendants u))
local instance (p c : HostEdge) : Decidable (stays p c) :=
  inferInstanceAs (Decidable (p = c ∨ reaches (hTarget p) (hSource c)))
local instance (a c : HostEdge) : Decidable (through a c) :=
  inferInstanceAs (Decidable (a = c ∨ reaches (hTarget a) (hSource c)))
local instance (p a b : HostEdge) : Decidable (fork p a b) :=
  inferInstanceAs (Decidable (∃ x y : HostEdge, x ≠ y ∧ hSource x = hTarget p ∧
    hSource y = hTarget p ∧ through x a ∧ through y b))

theorem reachability_table : ∀ u v : HostVertex,
    reaches u v ↔ pathWithin 12 u v = true := by decide

def HArc (u v : HostVertex) : Prop := ∃ e : HostEdge, hSource e = u ∧ hTarget e = v

theorem reach_refl (u : HostVertex) : reaches u u := by fin_cases u <;> decide

theorem reach_trans : ∀ u v w : HostVertex, reaches u v → reaches v w → reaches u w := by
  decide

theorem reach_arc (e : HostEdge) : reaches (hSource e) (hTarget e) := by
  fin_cases e <;> decide

theorem pathWithin_sound (k : ℕ) (u v : HostVertex) :
    pathWithin k u v = true → Relation.ReflTransGen HArc u v := by
  induction k generalizing u v with
  | zero =>
      intro h
      have he : u = v := by simpa [pathWithin] using h
      subst v; exact Relation.ReflTransGen.refl
  | succ k ih =>
      intro h
      have hh : u = v ∨ ∃ e : HostEdge, hSource e = u ∧ pathWithin k (hTarget e) v = true := by
        simpa only [pathWithin,decide_eq_true_eq] using h
      rcases hh with he | ⟨e,he,hp⟩
      · subst v; exact Relation.ReflTransGen.refl
      · exact (ih (hTarget e) v hp).head ⟨e,he,rfl⟩

theorem reachability_is_closure (u v : HostVertex) :
    reaches u v ↔ Relation.ReflTransGen HArc u v := by
  constructor
  · intro h; exact pathWithin_sound 12 u v ((reachability_table u v).1 h)
  · intro h
    induction h with
    | refl => exact reach_refl _
    | tail _ hArc ih =>
        obtain ⟨e,hs,ht⟩ := hArc
        exact reach_trans _ _ _ ih (by simpa [hs,ht] using reach_arc e)

theorem host_arcs_increase : ∀ e : HostEdge, (hSource e).val < (hTarget e).val := by
  decide

theorem host_binary : ∀ v : HostVertex,
    let i := ((Finset.univ : Finset HostEdge).filter (fun e => hTarget e = v)).card
    let o := ((Finset.univ : Finset HostEdge).filter (fun e => hSource e = v)).card
    (v = 0 ∧ i = 0 ∧ o = 1) ∨ (i = 1 ∧ o = 2) ∨
      (i = 2 ∧ o = 1) ∨ (v = 11 ∧ i = 1 ∧ o = 0) := by decide

theorem host_reticulation_count :
    ((Finset.univ : Finset HostVertex).filter (fun v =>
      ((Finset.univ : Finset HostEdge).filter (fun e => hTarget e = v)).card = 2)).card = 5 := by
  decide

theorem read_color (c : Color) : readColor (colorEdge c) = c := by
  fin_cases c <;> decide

theorem color_injective : Function.Injective colorEdge := by decide

theorem pair_injective : Function.Injective pairEdge := by decide

theorem color_stays_iff (a b : Color) :
    stays (colorEdge a) (colorEdge b) ↔ a = b := by
  fin_cases a <;> fin_cases b <;> decide

theorem color_tip (a : Color) : stays (colorEdge a) 15 := by
  fin_cases a <;> decide

theorem stem_stays (e : HostEdge) : stays 0 e := by
  fin_cases e <;> decide

theorem fork_table (k a b : Color) :
    fork (pairEdge k) (colorEdge a) (colorEdge b) ↔
      a ≠ b ∧ k = pairOf a b := by
  fin_cases k <;> fin_cases a <;> fin_cases b <;> decide

theorem fork_exists_unique (a b : Color) :
    a ≠ b ↔ ∃! k, fork (pairEdge k) (colorEdge a) (colorEdge b) := by
  constructor
  · intro h
    refine ⟨pairOf a b, (fork_table _ _ _).2 ⟨h,rfl⟩, ?_⟩
    intro k hk
    exact ((fork_table _ _ _).1 hk).2
  · rintro ⟨k,hk,_⟩
    exact ((fork_table _ _ _).1 hk).1

theorem stem_live_iff (m : ℕ) (hm : 2 ≤ m) (i : Fin (m-1)) (e : HostEdge) :
    live m (i.val+2) e ↔ e = 0 := by
  have hi := i.isLt
  fin_cases e <;> simp [live,hTime,hSource,hTarget] <;> omega

theorem pair_membership (e : HostEdge) :
    (∃ k, e = pairEdge k) ↔ e = 1 ∨ e = 3 ∨ e = 4 := by
  fin_cases e <;> decide

theorem color_membership (e : HostEdge) :
    (∃ c, e = colorEdge c) ↔ e = 11 ∨ e = 12 ∨ e = 13 := by
  fin_cases e <;> decide

theorem pair_live_iff (m : ℕ) (hm : 2 ≤ m) (e : HostEdge) :
    live m (m+3) e ↔ ∃ k, e = pairEdge k := by
  rw [pair_membership]
  fin_cases e <;> simp [live,hTime,hSource,hTarget] <;> omega

theorem color_live_iff (m : ℕ) (hm : 2 ≤ m) (j : Fin 3) (e : HostEdge) :
    live m (m+5+j.val) e ↔ ∃ c, e = colorEdge c := by
  have hj := j.isLt
  rw [color_membership]
  fin_cases e <;> simp [live,hTime,hSource,hTarget] <;> omega

theorem timed_iff_allowed {n m : ℕ} (hm : 2 ≤ m) (A : Assignment n m) :
    timed A ↔ allowed A := by
  simp only [timed,allowed,stem_live_iff m hm,pair_live_iff m hm,color_live_iff m hm]

end FixedTimeCophylogeny
