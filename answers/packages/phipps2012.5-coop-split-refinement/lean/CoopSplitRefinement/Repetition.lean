module

public import CoopSplitRefinement.Metrics

set_option autoImplicit false

@[expose] public section

namespace CoopSplitRefinement
open Finset
open scoped BigOperators NNReal
noncomputable section

variable {m : ℕ} {G H : Graph m} {w : Fin m → ℝ≥0}
  {a b c : ℝ≥0} {x y z : ℕ} {s : Fin m} {tags : Finset (Fin m)}

namespace Plan

variable (P : Plan m) (B : ℕ → Finset (Fin m))

def phase (j : Fin P.graph.length) (k : ℕ) :=
  xorLabels (B (P.source j)) ((P.order j).take k).toFinset

def extend (x : ℕ) : Finset (Fin m) := by
  classical
  exact if x < P.base then B x else
    univ.filter fun t => ∃ j k, (0 < k ∧ k < P.size j) ∧ P.node j k = x ∧ t ∈ P.phase B j k

lemma extend_old (hx : x < P.base) : P.extend B x = B x := by simp [extend, hx]

lemma extend_node (hb : compatible P.graph B) (j : Fin P.graph.length)
    (k : ℕ) (hk : k ≤ P.size j) : P.extend B (P.node j k) = P.phase B j k := by
  by_cases h : k = 0
  · subst k
    rw [P.first, P.extend_old B (P.old j).1]
    simp [phase, xorLabels]
  by_cases ht : k = P.size j
  · subst k
    rw [P.last, P.extend_old B (P.old j).2, phase, List.take_length, (P.valid j).2.1,
      hb _ (P.graph.get_mem j)]
    change B (P.sink j) = xorLabels (B (P.source j))
      (xorLabels (B (P.source j)) (B (P.sink j)))
    ext t
    simp only [xorLabels, mem_union, mem_sdiff]
    tauto
  have hr := And.intro (Nat.pos_of_ne_zero h) (lt_of_le_of_ne hk ht)
  classical
  rw [extend, ite_eq_right (not_lt_of_ge (P.middle_high j hr))]
  apply Finset.ext
  intro t
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨_,i,l,hl,e,isin⟩
    obtain ⟨rfl,rfl⟩ := P.middle_unique hl hr e
    exact isin
  · exact fun hx => ⟨mem_univ _,j,k,hr,rfl,hx⟩

lemma phase_step (j : Fin P.graph.length) (k : ℕ) (hk : k < P.size j) :
    xorLabels (P.phase B j k) (P.phase B j (k+1)) = {(P.order j)[k]} := by
  have hnd : ((P.order j).take k ++ (P.order j).drop k).Nodup := by
    rw [List.take_append_drop]
    exact (P.valid j).1
  have hn : (P.order j)[k] ∉ (P.order j).take k := by
    have ht : (P.order j)[k] ∈ (P.order j).drop k := by rw [List.drop_eq_getElem_cons hk]; exact .head _
    exact fun h => (List.nodup_append.mp hnd).2.2 _ h _ ht rfl
  unfold phase
  rw [← List.take_concat_get' _ _ hk]
  ext t
  simp only [xorLabels, mem_union, mem_sdiff, List.mem_toFinset, List.mem_append,
    List.mem_singleton, mem_singleton]
  by_cases h : t = (P.order j)[k]
  · subst t; tauto
  · tauto

lemma valid_extension (hb : compatible P.graph B) : compatible P.result (P.extend B) := by
  intro e he
  obtain ⟨j,k,hk,rfl⟩ := (P.member e).mp he
  change {(P.order j)[k]} = xorLabels (P.extend B (P.node j k)) (P.extend B (P.node j (k+1)))
  rw [P.extend_node B hb _ _ hk.le, P.extend_node B hb _ _ hk, P.phase_step B j k hk]

end Plan

/-- `lem:extend` Toggling successive labels extends the side coordinates. -/
theorem Proof.extend_bits (G : Graph m) (base : ℕ) (hbase : coreBelow G base)
    (orders : Fin G.length → List (Fin m)) (ho : ValidOrders G orders)
    (B : ℕ → Finset (Fin m)) (hb : compatible G B) :
    ∃ D : ℕ → Finset (Fin m), compatible (refined G base orders) D ∧ ∀ v < base, D v = B v := by
  let P := Plan.mk G base orders hbase ho
  exact ⟨P.extend B, P.valid_extension B hb, fun _ h => P.extend_old B h⟩

lemma WordPath.exact {B : ℕ → Finset (Fin m)} {l : List (Fin m)}
    (w : Fin m → ℝ≥0) (hb : compatible G B)
    (p : WordPath G x y l) (h : l.Nodup) :
    xorLabels (B x) (B y) = l.toFinset ∧ PathWeight G w x y (hamming w B x y) := by
  induction p with
  | nil t =>
    refine ⟨by simp [xorLabels], ?_⟩
    simpa [hamming,xorLabels] using PathWeight.nil (G := G) (w := w) t
  | @cons x y z s l e _ ih =>
    obtain ⟨hn,h'⟩ := List.nodup_cons.mp h
    obtain ⟨q,p⟩ := ih h'
    have d : Disjoint ({s} : Finset (Fin m)) (xorLabels (B y) (B z)) := by simp [q,hn]
    have k := xor_join (hb.eq e) d
    refine ⟨?_,?_⟩
    · rw [k,q]
      simp
    · have t : clearStep B x y z {s} := ⟨by rw [k]; exact subset_union_left, d⟩
      rw [clear_weight w hb e t]
      exact e.path.join p

/-- `thm:repeat` Every walk between the obstructing vertices repeats a split label. -/
theorem Proof.witness_repetition
    (orders : Fin witness.length → List (Fin 6)) (ho : ValidOrders witness orders) :
    let H := refined witness 9 orders
    Reach H 7 3 ∧ ∀ l, WordPath H 7 3 l → ¬l.Nodup := by
  let w : Fin 6 → ℝ≥0 := fun _ => 1
  let P := Plan.mk witness 9 orders Witness.ids ho
  refine ⟨⟨_,P.lift (Witness.cost_upper w)⟩,?_⟩
  intro l p nd
  obtain ⟨D,hD,eq⟩ := Proof.extend_bits witness 9 Witness.ids orders ho coreBits Witness.labels
  have result : IsDistance (refined witness 9 orders) w 7 3 (hamming w D 7 3) :=
    ⟨(p.exact w hD nd).2, fun _ q => Proof.path_lower_bound _ _ _ hD q⟩
  have H : hamming w D 7 3 = hamming w coreBits 7 3 := by
    rw [hamming,hamming, eq 7 (by decide), eq 3 (by decide)]
  rw [H] at result
  exact Proof.witness_no_geodesic_subdivision w (by intro; exact one_pos) orders ho result

end

end CoopSplitRefinement
