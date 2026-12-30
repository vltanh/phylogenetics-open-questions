module

public import OneComponentNormal.GraphDefs
public import OneComponentNormal.CountingDefs
public import OneComponentNormal.TableDefs

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OneComponentNormalChallenge
open OneComponentNormal OneComponentNormal.Core
open Finset
open scoped Classical

theorem normal_iff_no_comparable_equal_marks (t : Core) :
    t.Normal ↔ ∀ r, ¬ Above t r r := by
  sorry

theorem canonical_iso_iff_eq {t u : Core} (ht : t.Canonical) (hu : u.Canonical) :
    Iso t u ↔ t = u := by
  sorry

theorem unique_canonical_representative {t : Core} (h : t.leaves.Nodup) :
    ∃! u : Core, u.Canonical ∧ Iso t u := by
  sorry

theorem mem_objects_iff (U S D : Finset ℕ) (t : Core) :
    t ∈ objects U S D ↔ Matches U S D t := by
  sorry

theorem mem_profileObjects_iff (U : Finset ℕ) (M : Multiset ℕ) (t : Core) :
    t ∈ profileObjects U M ↔ Profile U M t := by
  sorry

theorem exists_read {X : Finset ℕ} {k : ℕ}
    (G : Network X k) : ∃ f, G.Read f := by
  sorry

theorem canonical_read {X : Finset ℕ} {k : ℕ}
    (G : Network X k) : ∃ f, G.Read f ∧ (f G.root).Canonical := by
  sorry

theorem graph_structure {X : Finset ℕ} {k : ℕ} (G : Network X k) :
    (∀ v ∈ G.verts, Relation.ReflTransGen G.Edge G.root v) ∧
      G.verts.card + 1 = 2 * X.card := by
  sorry

theorem normal_read_iff {X : Finset ℕ} {k : ℕ} {G : Network X k} {f : G.V → Core}
    (h : G.Read f) : G.Normal ↔ (f G.root).Normal := by
  sorry

theorem iso_iff_root {X : Finset ℕ} {k : ℕ} {G H : Network X k}
    {f : G.V → Core} {g : H.V → Core}
    (hf : G.Read f) (hg : H.Read g)
    (hc : (f G.root).Canonical) (hd : (g H.root).Canonical) :
    G.Iso H ↔ f G.root = g H.root := by
  sorry

theorem iso_labels {X : Finset ℕ} {k : ℕ} {G H : Network X k} (hi : G.Iso H) :
    G.D = H.D := by
  sorry

theorem folding_iff (X : Finset ℕ) (k : ℕ) (t : Core) :
    t ∈ networkObjects X k ↔
      t.Canonical ∧ ∃ (G : Network X k) (f : G.V → Core), G.Normal ∧ G.Read f ∧ f G.root = t := by
  sorry

theorem graph_equiv (X : Finset ℕ) (k : ℕ) :
    Nonempty (Quot (fun G H : {N : Network X k // N.Normal} => G.val.Iso H.val) ≃
      ↥(networkObjects X k)) := by
  sorry

theorem graph_count (X : Finset ℕ) (k : ℕ) : Network.graphCount X k = networkCount X k := by
  sorry

theorem exists_chain_of_one_leaf {t : Core} (h : t.leaves.card = 1) :
    ∃ rs a, t = chain rs a := by
  sorry

theorem two_leaves_le_of_reticulation {U D : Finset ℕ} {t : Core}
    (hD : D.Nonempty) (h : Matches U ∅ D t) : 2 ≤ U.card := by
  sorry

theorem matches_two_leaves_iff (a b : ℕ) (hab : a < b) (D : Finset ℕ) (t : Core) :
    Matches {a, b} ∅ D t ↔
      ∃ l r : List ℕ, (l : Multiset ℕ) = D.val ∧ (r : Multiset ℕ) = D.val ∧
        t = fork (chain l a) (chain r b) := by
  sorry

theorem matches_two_leaves_unique (a b : ℕ) (hab : a < b) (D : Finset ℕ) (t : Core) :
    Matches {a, b} ∅ D t ↔
      ∃! p : List ℕ × List ℕ, (p.1 : Multiset ℕ) = D.val ∧
        (p.2 : Multiset ℕ) = D.val ∧ t = fork (chain p.1 a) (chain p.2 b) := by
  sorry

theorem count_two_leaves (U D : Finset ℕ) (hU : U.card = 2) :
    count U ∅ D = D.card.factorial ^ 2 := by
  sorry

theorem extremal_count_formula (X : Finset ℕ) :
    extremalCount X = X.card.choose 2 * (X.card - 2).factorial ^ 2 := by
  sorry

theorem graph_extreme (X : Finset ℕ) (h : 2 ≤ X.card) :
    Network.graphCount X (X.card - 2) = X.card.choose 2 * (X.card - 2).factorial ^ 2 := by
  sorry

theorem profileCount_recurrence (U : Finset ℕ) (M : Multiset ℕ) :
    profileCount U M = (if U.card = 1 ∧ M = 0 then 1 else 0) +
      ∑ x ∈ singleMarks M, profileCount U (M.erase x) +
      ∑ p ∈ leafSplits U ×ˢ markSplits M,
        profileCount p.1 p.2 * profileCount (U \ p.1) (M - p.2) := by
  sorry

theorem profileCount_relabel (U : Finset ℕ) (M : Multiset ℕ)
    (σ τ : Equiv.Perm ℕ) :
    profileCount (U.map σ.toEmbedding) (M.map τ) = profileCount U M := by
  sorry

theorem count_eq_scalarCount (U S D : Finset ℕ) (hSD : Disjoint S D) :
    count U S D = scalarCount U.card S.card D.card := by
  sorry

theorem networkCount_eq_choose_mul (X : Finset ℕ) (k : ℕ) :
    networkCount X k = X.card.choose k * scalarCount (X.card - k) 0 k := by
  sorry

theorem card_leafSplits_fiber (U : Finset ℕ) (a : ℕ)
    (ha : 1 ≤ a) (haU : a < U.card) :
    ((leafSplits U).filter (fun A => A.card = a)).card =
      (U.card - 1).choose (a - 1) := by
  sorry

theorem decode_encodeMarks (S D : Finset ℕ) (hSD : Disjoint S D)
    (p : Finset ℕ × (Finset ℕ × Finset ℕ)) (hp : p ∈ markCodes S D) :
    decodeMarks S D (encodeMarks D p) = p := by
  sorry

theorem encode_decodeMarks (S D : Finset ℕ) (hSD : Disjoint S D)
    (B : Multiset ℕ) (hB : B ≤ S.val + D.val + D.val) :
    encodeMarks D (decodeMarks S D B) = B := by
  sorry

theorem sum_markCodes_apply_card (S D : Finset ℕ) (f : ℕ → ℕ → ℕ → ℕ) :
    ∑ p ∈ markCodes S D, f p.1.card p.2.1.card p.2.2.card =
      ∑ b ∈ Finset.range (S.card + 1), S.card.choose b *
        (∑ l ∈ Finset.range (D.card + 1), D.card.choose l *
          (∑ r ∈ Finset.range (D.card - l + 1), (D.card - l).choose r * f b l r)) := by
  sorry

theorem scalarCount_recurrence (o s d : ℕ) :
    scalarCount o s d = scalarStep scalarCount o s d := by
  sorry

theorem countDP_eq_profileCount (n : ℕ) (U : Finset ℕ) (M : Multiset ℕ)
    (h : 2 * U.card + M.card ≤ n) : countDP n U M = profileCount U M := by
  sorry

theorem exactCount_eq_count (U D : Finset ℕ) : exactCount U D = count U ∅ D := by
  sorry

theorem networkCountDP_correct (X : Finset ℕ) (k : ℕ) :
    networkCountDP X k = networkCount X k := by
  sorry

theorem scalarDP_eq_scalarCount (fuel o s d : ℕ)
    (hfuel : 2 * o + s + 2 * d ≤ fuel) :
    scalarDP fuel o s d = scalarCount o s d := by
  sorry

theorem scalarNetworkCount_correct (n k : ℕ) :
    scalarNetworkCount n k = networkCount (Finset.range n) k := by
  sorry

theorem single_factor (o s d : ℕ) :
    scalarCount o s d = (2 * o + 2 * d - 1).ascFactorial s * scalarCount o 0 d := by
  sorry

theorem paired_recurrence (o d : ℕ) :
    scalarCount o 0 d = pairedStep (fun a l => scalarCount a 0 l) o d := by
  sorry

theorem table_correct (n k m : ℕ) (hm : m + k ≤ n + 1) (o d : ℕ)
    (ho : o < m) (hd : d ≤ k) :
    lookup (table (facts n) k m) o d = scalarCount o 0 d := by
  sorry

theorem tabulated_correct (X : Finset ℕ) (k : ℕ) :
    tabulated X.card k = Network.graphCount X k := by
  sorry

theorem table_summands (m k : ℕ) :
    (∑ o ∈ range (m + 1), ∑ d ∈ range (k + 1), ∑ _a ∈ Ico 1 o,
      ∑ l ∈ range (d + 1), ∑ _r ∈ range (d - l + 1), 1) =
      m.choose 2 * (k + 3).choose 3 := by
  sorry

theorem single_leaf (s d : ℕ) :
    scalarCount 1 s d = if d = 0 then s.factorial else 0 := by
  sorry

theorem two_with_singles (s d : ℕ) :
    scalarCount 2 s d = s.factorial * d.factorial ^ 2 * (2 * d + s + 2).choose s := by
  sorry

theorem three_ordinary (k : ℕ) :
    scalarCount 3 0 k =
      3 * ∑ j ∈ range (k + 1), k.choose j *
        ((k - j).factorial * ((k - j).factorial * j.factorial ^ 2 *
          (2 * j + (k - j) + 2).choose (k - j))) := by
  sorry

theorem graph_near_extreme (X : Finset ℕ) (h : 3 ≤ X.card) :
    Network.graphCount X (X.card - 3) =
      X.card.choose 3 * (3 * ∑ j ∈ range (X.card - 3 + 1),
        (X.card - 3).choose j * ((X.card - 3 - j).factorial *
          ((X.card - 3 - j).factorial * j.factorial ^ 2 *
            (2 * j + (X.card - 3 - j) + 2).choose (X.card - 3 - j)))) := by
  sorry

theorem graph_positive (X : Finset ℕ) (k : ℕ) :
    0 < Network.graphCount X k ↔ (X.card = 1 ∧ k = 0) ∨ k + 2 ≤ X.card := by
  sorry

end OneComponentNormalChallenge
