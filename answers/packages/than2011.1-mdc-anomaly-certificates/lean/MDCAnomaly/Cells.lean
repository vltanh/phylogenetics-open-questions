module

public import MDCAnomaly.Polynomials
public import MDCAnomaly.Changes
public import MDCAnomaly.Optimal

@[expose] public section
namespace MDCAnomaly
open MDCAnomaly.Tree

private theorem candidates_sound (n : ℕ) (A : Cluster) (t : Tree) (h : t ∈ candidates n A) :
    valid t ∧ taxa t = A := by
  induction n generalizing A t with
  | zero => simp [candidates] at h
  | succ n ih =>
    rw [candidates] at h
    split at h
    next he =>
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp he
      rw [Finset.mem_singleton] at ha
      exact ⟨trivial, by rw [ha]; rfl⟩
    next _ =>
      obtain ⟨B,hb,hl⟩ := Finset.mem_biUnion.mp h
      obtain ⟨x,hx,hr⟩ := Finset.mem_biUnion.mp hl
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hr
      obtain ⟨vx,tx⟩ := ih _ _ hx
      obtain ⟨vy,ty⟩ := ih _ _ hy
      have hh := ((cut_iff _ _).mp hb).1.1
      exact ⟨⟨vx,vy,by rw [tx,ty]; exact Finset.disjoint_sdiff⟩,
        by rw [taxa,tx,ty,Finset.union_sdiff_of_subset hh]⟩

private theorem candidates_complete (t : Tree) (h : valid t) (n : ℕ)
    (hn : (taxa t).card ≤ n) : t ∈ candidates n (taxa t) := by
  have hp := Finset.card_pos.mpr (taxa_nonempty t)
  induction t generalizing n with
  | leaf i =>
    cases n with
    | zero => omega
    | succ n => simp [taxa, candidates]
  | fork a b ih jh =>
    obtain ⟨sa,sb⟩ := fork_sizes a b h
    have ha := Finset.card_pos.mpr (taxa_nonempty a)
    have hb := Finset.card_pos.mpr (taxa_nonempty b)
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨hc, hh⟩ := fork_cut a b h
      rw [candidates, ite_eq_right (by omega)]
      refine Finset.mem_biUnion.mpr ⟨taxa a,hc,Finset.mem_biUnion.mpr
        ⟨a,ih h.1 n (by omega) ha,Finset.mem_image.mpr ⟨b,?_,rfl⟩⟩⟩
      rw [hh]
      exact jh h.2.1 n (by omega) hb

theorem candidate_iff (s t : Tree) : t ∈ pool s ↔ valid t ∧ taxa t = taxa s := by
  constructor
  · exact candidates_sound _ _ _
  · rintro ⟨h,he⟩
    unfold pool
    rw [← he]
    exact candidates_complete t h _ le_rfl

theorem sign_cells (s : Tree) (hs : valid s) (strict : Bool) :
    (∀ t ∈ pool s, polynomialMap (contrast s t)) ∧
    ∀ q, tests strict (cladeWeight q s) (taxa s).card s ↔
      ∀ t ∈ pool s, 0 ≤ contrast s t q ∧
        (strict = true → contrast s t q = 0 → sameTopology s t) := by
  refine ⟨fun t _ => contrast_polynomial _ _, ?_⟩
  intro q
  rw [← anomaly_test _ _ _ hs]
  simp only [candidate_iff, contrast, sub_nonneg, sub_eq_zero, survives, and_imp]

theorem critical_values (m : ℕ) (hm : 0 < m) (q : ℝ → ℕ → ℝ)
    (s : Tree) (hs : varying m q s) :
    ∃ Z : Finset ℝ, Z.card ≤ (pool s).card * (m-1) ∧
      ∀ t ∈ pool s, ∀ x, 0 < x → x ∉ Z →
        (contrast s t (q x) = 0 ↔ ∀ y, contrast s t (q y) = 0) := by
  classical
  have hh (t : Tree) : ∃ B : Finset ℝ, B.card ≤ m-1 ∧
      ∀ x, 0 < x → x ∉ B →
        (contrast s t (q x) = 0 ↔ ∀ y, contrast s t (q y) = 0) := by
    rcases edge_crossings m hm q s t hs with he | ⟨B,hb,h⟩
    · exact ⟨∅, by simp, fun _ _ _ => by simp [contrast,he]⟩
    · refine ⟨B,hb,fun x hx hn => ⟨?_,fun e => e x⟩⟩
      intro he
      exact False.elim (hn ((h x).mpr ⟨hx, sub_eq_zero.mp he⟩))
  choose B hb ht using hh
  refine ⟨(pool s).biUnion B, ?_, ?_⟩
  · apply Finset.card_biUnion_le.trans
    simpa using Finset.sum_le_sum (s := pool s) (fun t _ => hb t)
  · intro t h x hx hn
    exact ht t x hx fun e => hn (Finset.mem_biUnion.mpr ⟨_,h,e⟩)

end MDCAnomaly
