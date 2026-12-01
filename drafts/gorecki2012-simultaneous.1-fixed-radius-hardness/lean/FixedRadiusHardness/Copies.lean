import FixedRadiusHardness.Rooting

namespace FixedRadiusHardness

variable {A : Type*} (d l : ℝ) (addr : A → Path)

/-- Exact cost change when the root is moved into a component while the
opposite component has an ancestral LCA. Depth increases away from the root. -/
theorem outward_difference (a b c : Tree A)
    (ha : lca addr c <+: lca addr a) (hb : lca addr c <+: lca addr b) :
    cost d l addr (.fork a (.fork b c)) - cost d l addr (.fork (.fork a b) c) =
      d * (1-dup (lca addr a) (lca addr b)) +
      l * (((lcp (lca addr a) (lca addr b)).length : ℝ) -
        (lca addr c).length + 2*(1-dup (lca addr a) (lca addr b))) := by
  have hc := common_prefix ha hb
  have hbc : lca addr (.fork b c) = lca addr c := by
    simp only [lca,lcp_comm (lca addr b) (lca addr c),lcp_of_prefix hb]
  have hw₁ : «local» d l (lca addr b) (lca addr c) =
      d+l*(((lca addr b).length : ℝ)-(lca addr c).length) := by
    rw [local_comm]; exact local_ancestor d l hb
  have hw₂ : «local» d l (lca addr a) (lca addr c) =
      d+l*(((lca addr a).length : ℝ)-(lca addr c).length) := by
    rw [local_comm]; exact local_ancestor d l ha
  have hw₃ : «local» d l (lcp (lca addr a) (lca addr b)) (lca addr c) =
      d+l*(((lcp (lca addr a) (lca addr b)).length : ℝ)-(lca addr c).length) := by
    rw [local_comm]; exact local_ancestor d l hc
  simp only [cost,hbc]
  simp only [lca,hw₁,hw₂,hw₃]
  unfold «local» loss
  ring

theorem outward_nonnegative (hd : 0 ≤ d) (hl : 0 ≤ l) (a b c : Tree A)
    (ha : lca addr c <+: lca addr a) (hb : lca addr c <+: lca addr b) :
    cost d l addr (.fork (.fork a b) c) ≤ cost d l addr (.fork a (.fork b c)) := by
  have hdep : ((lca addr c).length : ℝ) ≤ (lcp (lca addr a) (lca addr b)).length := by
    exact_mod_cast prefix_length (common_prefix ha hb)
  have hdup := (dup_bounds (lca addr a) (lca addr b)).2
  have h₁ : 0 ≤ d*(1-dup (lca addr a) (lca addr b)) :=
    mul_nonneg hd (sub_nonneg.mpr hdup)
  have h₂ : 0 ≤ l*(((lcp (lca addr a) (lca addr b)).length : ℝ)-
      (lca addr c).length+2*(1-dup (lca addr a) (lca addr b))) := by
    apply mul_nonneg hl
    linarith
  have he := outward_difference d l addr a b c ha hb
  linarith

theorem dominant_root_lower (hd : 0 ≤ d) (hl : 0 ≤ l) (t c : Tree A)
    (hdom : lca addr c <+: lca addr t) {x : ℝ}
    (hx : RootCostWith d l addr t c x) : cost d l addr (.fork t c) ≤ x := by
  induction t generalizing c x with
  | leaf a => exact le_of_eq hx.symm
  | fork a b ia ib =>
    have ha : lca addr c <+: lca addr a :=
      prefix_trans hdom (lcp_prefix_left _ _)
    have hb : lca addr c <+: lca addr b :=
      prefix_trans hdom (lcp_prefix_right _ _)
    rcases hx with hx | hx | hx
    · exact le_of_eq hx.symm
    · have hbc : lca addr (.fork b c) = lca addr c := by
        simp only [lca,lcp_comm (lca addr b) (lca addr c),lcp_of_prefix hb]
      have hi := ia (.fork b c) (by simpa only [hbc] using ha) hx
      exact le_trans (outward_nonnegative d l addr hd hl a b c ha hb) hi
    · have hac : lca addr (.fork a c) = lca addr c := by
        simp only [lca,lcp_comm (lca addr a) (lca addr c),lcp_of_prefix ha]
      have hi := ib (.fork a c) (by simpa only [hac] using hb) hx
      have hm := outward_nonnegative d l addr hd hl b a c hb ha
      have he : cost d l addr (.fork (.fork b a) c) =
          cost d l addr (.fork (.fork a b) c) :=
        cost_iso d l addr (TreeIso.fork
          (TreeIso.swap (iso_refl b) (iso_refl a)) (iso_refl c))
      rw [he] at hm
      exact le_trans hm hi

/-- If the two root sides have the same species LCA, this root is optimal
among all edge rootings, including roots inside either side. -/
theorem equal_lca_root_optimal (hd : 0 ≤ d) (hl : 0 ≤ l) (a b : Tree A)
    (hm : lca addr a = lca addr b) :
    bestRoot d l addr (.fork a b) = cost d l addr (.fork a b) := by
  apply le_antisymm
  · exact bestRoot_le d l addr _ (rootCost_here d l addr _)
  · have hx := bestRoot_attained d l addr (.fork a b)
    rcases hx with hx | hx
    · apply dominant_root_lower d l addr hd hl a b _ hx
      exact ⟨[],by simp [hm]⟩
    · have h := dominant_root_lower d l addr hd hl b a
        (by exact ⟨[],by simp [hm]⟩) hx
      simpa only [cost_fork_comm d l addr b a] using h

theorem copies_lca (t : Tree A) (n : ℕ) : lca addr (copies t n) = lca addr t := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [copies,lca,ih,lcp_self]

theorem copies_cost (t : Tree A) (n : ℕ) :
    cost d l addr (copies t n) = (n+1 : ℕ)*cost d l addr t + (n : ℝ)*d := by
  induction n with
  | zero => simp [copies]
  | succ n ih =>
    have hlc : «local» d l (lca addr t) (lca addr t) = d := by
      have he : dup (lca addr t) (lca addr t) = 1 := by simp [dup,lcp_self]
      unfold «local» loss
      rw [he,lcp_self]
      ring
    simp only [copies,cost,copies_lca,ih,hlc]
    push_cast
    ring

/-- n+2 copies are sufficient to retain the entire rooted score exactly;
the added n+1 skeleton vertices are duplications with zero losses. -/
theorem copy_root_identity (hd : 0 ≤ d) (hl : 0 ≤ l) (t : Tree A) (n : ℕ) :
    bestRoot d l addr (copies t (n+1)) =
      (n+2 : ℕ)*cost d l addr t + (n+1 : ℕ)*d := by
  have hr := equal_lca_root_optimal d l addr hd hl t (copies t n)
    (copies_lca addr t n).symm
  change bestRoot d l addr (.fork t (copies t n)) = _
  rw [hr]
  simpa [copies,Nat.add_assoc] using copies_cost d l addr t (n+1)

theorem copies_tips (t : Tree A) (n : ℕ) : tips (copies t n) = (n+1)*tips t := by
  induction n with
  | zero => simp [copies]
  | succ n ih => simp only [copies,tips,ih]; ring

theorem copies_labels [DecidableEq A] (t : Tree A) (n : ℕ) :
    labels (copies t n) = labels t := by
  induction n with
  | zero => rfl
  | succ n ih => simp [copies,labels,ih]

end FixedRadiusHardness
