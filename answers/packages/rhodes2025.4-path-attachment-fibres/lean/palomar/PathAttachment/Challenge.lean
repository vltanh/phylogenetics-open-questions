module

public import PathAttachment.StatementJoint

@[expose] public section

noncomputable section

namespace PathAttachmentChallenge

open PathAttachment

theorem atom_physical_distance (t : ℕ → ℝ) (ht : StrictMono t)
    (a : Atom) (ha : a.Positive) (j : ℕ) :
    a.weight * |a.point t - t j| = a.potential t j := by
  sorry

theorem physicalAtom_spec (t : ℕ → ℝ) (e : ℕ) (w z : ℝ)
    (hw : 0 < w) (hz₀ : t e < z) (hz₁ : z < t (e + 1)) :
    (physicalAtom t e w z).Positive ∧
      (physicalAtom t e w z).weight = w ∧
      (physicalAtom t e w z).point t = z := by
  sorry

theorem same_profile_iff {ι κ : Type*} [Fintype ι] [Fintype κ] (t : ℕ → ℝ) (ht : StrictMono t)
    (n : ℕ) (hn : 0 < n) (c d : ℝ) (A : ι → Atom) (B : κ → Atom)
    (hA : ∀ i, (A i).edge < n) (hB : ∀ i, (B i).edge < n)
    (hwA : weight A = 1) (hwB : weight B = 1) :
    (∀ j ≤ n, profile t c A j = profile t d B j) ↔
      c = d ∧ ∀ j ≤ n, mass A j = mass B j := by
  sorry

theorem recover_decode {ι : Type*} [Fintype ι]
    (n : ℕ) (hn : 0 < n) (t : ℕ → ℝ) (ht : StrictMono t)
    (c : ℝ) (A : ι → Atom) (hA : ∀ i, (A i).edge < n) (hw : weight A = 1) :
    ∀ j, mass A j = decode n t (profile t c A) j := by
  sorry

theorem reconstruct_profile {ι : Type*} [Fintype ι]
    (n : ℕ) (hn : 0 < n) (t f : ℕ → ℝ) (ht : StrictMono t)
    (A : ι → Atom) (hA : ∀ i, (A i).edge < n)
    (hm : ∀ j, mass A j = decode n t f j) :
    weight A = 1 ∧ ∀ j ≤ n, profile t (decodedStem n t f) A j = f j := by
  sorry

theorem raw_profile_realization (n : ℕ) (hn : 0 < n)
    (t f : ℕ → ℝ) (ht : StrictMono t)
    (hp : ∀ j, 0 ≤ decode n t f j) (hi : NoIsolated (decode n t f)) :
    let C := positiveEdges n (decode n t f)
    Valid n (coverAtom (decode n t f) C) ∧
    weight (coverAtom (decode n t f) C) = 1 ∧
    ∀ j ≤ n, profile t (decodedStem n t f) (coverAtom (decode n t f) C) j = f j := by
  sorry

theorem raw_profile_necessity {ι : Type*} [Fintype ι]
    (n : ℕ) (hn : 0 < n) (t : ℕ → ℝ) (ht : StrictMono t)
    (c : ℝ) (A : ι → Atom) (ha : Valid n A) (hw : weight A = 1) :
    (∀ j, 0 ≤ decode n t (profile t c A) j) ∧
    NoIsolated (decode n t (profile t c A)) ∧
    decodedStem n t (profile t c A) = c := by
  sorry

theorem run_minimum_sites {b n : ℕ} {p : ℕ → ℝ} (R : RunSystem b n p)
    (h : ∀ i, 2 ≤ R.length i) :
    Valid n (coverAtom p R.edges) ∧
    (∀ j, mass (coverAtom p R.edges) j = p j) ∧
    Fintype.card R.edges = R.cost ∧
    ∀ (ι : Type*) [Fintype ι] (A : ι → Atom),
      (∀ i, (A i).Positive) → (∀ j, mass A j = p j) → R.cost ≤ Fintype.card ι := by
  sorry

theorem singleton_run_obstruction {ι : Type*} [Fintype ι] {b n : ℕ} {p : ℕ → ℝ} (R : RunSystem b n p)
    (i : Fin b) (hi : R.length i = 1) :
    ¬ ∃ (A : ι → Atom),
      (∀ a, (A a).Positive) ∧ ∀ j, mass A j = p j := by
  sorry

theorem cover_sites_injective (p : ℕ → ℝ) (C : Finset ℕ) (hc : Covers p C)
    (t : ℕ → ℝ) (ht : StrictMono t) :
    Function.Injective (fun i : C => (coverAtom p C i).point t) := by
  sorry

theorem refined_mass {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ι → Atom) (i : ι) (m : ℕ) (hm : 0 < m) (j : ℕ) :
    mass (refinedAtoms A i m) j = mass A j := by
  sorry

theorem refined_card {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) (m : ℕ) :
    Fintype.card (RefinedIndex i m) = Fintype.card ι - 1 + m := by
  sorry

theorem refined_sites_injective {ι : Type*} (A : ι → Atom)
    (hA : ∀ j, (A j).Positive) (he : Function.Injective (fun j => (A j).edge))
    (i : ι) (m : ℕ) (hm : 0 < m) (t : ℕ → ℝ) (ht : StrictMono t) :
    Function.Injective (fun j : RefinedIndex i m => (refinedAtoms A i m j).point t) := by
  sorry

theorem refined_same_profile {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : ℕ) (t : ℕ → ℝ) (c : ℝ) (A : ι → Atom)
    (hA : Valid n A) (i : ι) (m : ℕ) (hm : 0 < m) :
    ∀ j, profile t c (refinedAtoms A i m) j = profile t c A j := by
  sorry

theorem uniform_minimum_sites (L : ℕ) (hL : 2 ≤ L) :
    let R := uniformRun L (Nat.lt_of_lt_of_le (Nat.succ_pos 1) hL)
    Valid (L - 1) (coverAtom (uniformMass L) R.edges) ∧
    weight (coverAtom (uniformMass L) R.edges) = 1 ∧
    (∀ j, mass (coverAtom (uniformMass L) R.edges) j = uniformMass L j) ∧
    Fintype.card R.edges = (L + 1) / 2 ∧
    ∀ (ι : Type*) [Fintype ι] (A : ι → Atom),
      (∀ i, (A i).Positive) → (∀ j, mass A j = uniformMass L j) →
        (L + 1) / 2 ≤ Fintype.card ι := by
  sorry

theorem arbitrarily_large_site_minimum (r : ℕ) :
    (uniformRun (2 * r + 2) (Nat.succ_pos (2 * r + 1))).cost = r + 1 := by
  sorry

theorem binary_degree_count {V : Type*} [Fintype V]
    (arc : V → V → Prop) (role : V → VertexRole)
    (h : BinaryDegrees arc role) :
    roleCount role .hybrid + roleCount role .sink =
      roleCount role .source + roleCount role .branch := by
  sorry

theorem one_sink_reticulation_count {V : Type*} [Fintype V]
    (arc : V → V → Prop) (role : V → VertexRole)
    (h : BinaryDegrees arc role) (hone : roleCount role .sink = 1)
    (hsource : 0 < roleCount role .source) :
    roleCount role .hybrid = roleCount role .source - 1 +
      roleCount role .branch := by
  sorry

theorem ladder_binary_degrees (k : ℕ) (hk : 0 < k) :
    BinaryDegrees (ladderArc k) (ladderRole k) := by
  sorry

theorem dag_attachment_law {N : ℕ} (P : ∀ v : Fin N, RankedStep v)
    (hP : ∀ v, (P v).Valid) (v : Fin N)
    (t : ℕ → ℝ) (ht : StrictMono t) (n : ℕ)
    (edge : Fin N → ℕ) (z : Fin N → ℝ)
    (hedge : ∀ s, dagSource P s → edge s < n)
    (hleft : ∀ s, dagSource P s → t (edge s) < z s)
    (hright : ∀ s, dagSource P s → z s < t (edge s + 1)) :
    Valid n (routeAtom P v t edge z) ∧
      weight (routeAtom P v t edge z) = 1 ∧
      ∀ j, profile t (dagRoute P v).meanLength (routeAtom P v t edge z) j =
        (dagRoute P v).distance z (t j) := by
  sorry

theorem graph_reticulation_lower_for_route {N : ℕ}
    (P : ∀ v : Fin N, RankedStep v) (role : Fin N → VertexRole)
    (hsource : ∀ v, role v = .source ↔ dagSource P v)
    (hdegree : BinaryDegrees (dagArc P) role) (hsink : roleCount role .sink = 1)
    (v : Fin N) :
    (dagRoute P v).sites.card - 1 ≤ roleCount role .hybrid := by
  sorry

theorem network_profile_necessary_conditions {N : ℕ}
    (P : ∀ v : Fin N, RankedStep v) (hP : ∀ v, (P v).Valid)
    (v : Fin N) (hv : ¬ dagSource P v) (t : ℕ → ℝ) (ht : StrictMono t)
    (n : ℕ) (hn : 0 < n) (edge : Fin N → ℕ) (z : Fin N → ℝ)
    (hedge : ∀ s, dagSource P s → edge s < n)
    (hleft : ∀ s, dagSource P s → t (edge s) < z s)
    (hright : ∀ s, dagSource P s → z s < t (edge s + 1)) :
    (∀ j, 0 ≤ decode n t (networkProfile P v t z) j) ∧
    NoIsolated (decode n t (networkProfile P v t z)) ∧
    0 < decodedStem n t (networkProfile P v t z) := by
  sorry

theorem network_reticulation_minimum_lower {N b n : ℕ}
    (P : ∀ v : Fin N, RankedStep v) (hP : ∀ v, (P v).Valid)
    (role : Fin N → VertexRole)
    (hsource : ∀ v, role v = .source ↔ dagSource P v)
    (hdegree : BinaryDegrees (dagArc P) role) (hsink : roleCount role .sink = 1)
    (v : Fin N) (t : ℕ → ℝ) (ht : StrictMono t) (hn : 0 < n)
    (edge : Fin N → ℕ) (z : Fin N → ℝ)
    (hedge : ∀ s, dagSource P s → edge s < n)
    (hleft : ∀ s, dagSource P s → t (edge s) < z s)
    (hright : ∀ s, dagSource P s → z s < t (edge s + 1))
    (R : RunSystem b n (decode n t (networkProfile P v t z)))
    (hrun : ∀ i, 2 ≤ R.length i) :
    R.cost - 1 ≤ roleCount role .hybrid := by
  sorry

theorem dag_route_mean_pos {N : ℕ} (P : ∀ v : Fin N, RankedStep v)
    (hP : ∀ v, (P v).Valid) (v : Fin N) (hv : ¬ dagSource P v) :
    0 < (dagRoute P v).meanLength := by
  sorry

theorem dag_route_source_bound {N : ℕ} (P : ∀ v : Fin N, RankedStep v)
    (role : Fin N → VertexRole)
    (hsource : ∀ v, role v = .source ↔ dagSource P v) (v : Fin N) :
    (dagRoute P v).sites.card ≤ roleCount role .source := by
  sorry

theorem weighted_ladder_realization (k : ℕ) (hk : 0 < k)
    (w : ℕ → ℝ) (c : ℝ) (hw : ∀ i < k, 0 < w i)
    (htotal : routePrefix w k = 1) (hc : 0 < c) :
    (∀ v, (ladderProgram k hk w c v).Valid) ∧
    BinaryDegrees (dagArc (ladderProgram k hk w c)) (ladderRole k) ∧
    roleCount (ladderRole k) .source = k ∧
    roleCount (ladderRole k) .hybrid = k - 1 ∧
    roleCount (ladderRole k) .sink = 1 ∧
    (dagRoute (ladderProgram k hk w c) (ladderSink k hk)).meanLength = c ∧
    ∀ s, (dagRoute (ladderProgram k hk w c) (ladderSink k hk)).mass s =
      if s.val < k then w s.val else 0 := by
  sorry

theorem weighted_ladder_constant_length (k : ℕ) (hk : 0 < k)
    (w : ℕ → ℝ) (c : ℝ) :
    (dagRoute (ladderProgram k hk w c) (ladderSink k hk)).AllLengths c := by
  sorry

theorem atom_ladder_realizes {ι : Type*} [Fintype ι]
    (n : ℕ) (t : ℕ → ℝ) (ht : StrictMono t) (c : ℝ) (hc : 0 < c)
    (A : ι → Atom) (hA : Valid n A) (hweight : weight A = 1)
    (hinj : Function.Injective (fun i => (A i).point t)) :
    NetworkRealizes n t (profile t c A) (Fintype.card ι - 1) := by
  sorry

theorem refined_optimal_law {b n : ℕ} (hn : 0 < n) (t f : ℕ → ℝ)
    (ht : StrictMono t) (R : RunSystem b n (decode n t f))
    (hr : ∀ i, 2 ≤ R.length i) (i : R.edges) (m : ℕ) (hm : 0 < m) :
    let A := coverAtom (decode n t f) R.edges
    Valid n (refinedAtoms A i m) ∧
    weight (refinedAtoms A i m) = 1 ∧
    Function.Injective (fun j => (refinedAtoms A i m j).point t) ∧
    (∀ j ≤ n, profile t (decodedStem n t f) (refinedAtoms A i m) j = f j) ∧
    Fintype.card (RefinedIndex i m) = R.cost - 1 + m := by
  sorry

theorem network_feasibility_iff (n : ℕ) (hn : 0 < n) (t f : ℕ → ℝ)
    (ht : StrictMono t) :
    (∃ r, NetworkRealizes n t f r) ↔
      (∀ j, 0 ≤ decode n t f j) ∧ NoIsolated (decode n t f) ∧
        0 < decodedStem n t f := by
  sorry

theorem network_witness_minimum_lower {b n r : ℕ} (hn : 0 < n)
    (t f : ℕ → ℝ) (ht : StrictMono t)
    (R : RunSystem b n (decode n t f)) (hr : ∀ i, 2 ≤ R.length i)
    (W : NetworkWitness n t f r) : R.cost - 1 ≤ r := by
  sorry

theorem network_reticulation_spectrum {b n : ℕ} (hn : 0 < n)
    (t f : ℕ → ℝ) (ht : StrictMono t)
    (R : RunSystem b n (decode n t f)) (hr : ∀ i, 2 ≤ R.length i)
    (hc : 0 < decodedStem n t f) (r : ℕ) :
    NetworkRealizes n t f r ↔ R.cost - 1 ≤ r := by
  sorry

theorem joint_ladder_realizes {ι : Type*} [Fintype ι]
    (n : ℕ) (t : ℕ → ℝ) (ht : StrictMono t) (c : ℝ) (hc : 0 < c)
    (A : ι → Atom) (hA : Valid n A) (hweight : weight A = 1)
    (hinj : Function.Injective (fun i => (A i).point t)) :
    JointRealizes n t (profile t c A) (quartet A) (Fintype.card ι - 1) := by
  sorry

theorem gap_inverse {ι : Type*} [Fintype ι] (t : ℕ → ℝ) (ht : StrictMono t)
    (c : ℝ) (A : ι → Atom) (hw : weight A = 1) (j : ℕ) :
    gapLeft A j = levelMass t (profile t c A) j - quartet A j ∧
    gapRight A j = quartet A (j+1) - levelMass t (profile t c A) j := by
  sorry

theorem joint_fibre {ι κ : Type*} [Fintype ι] [Fintype κ]
    (n : ℕ) (t : ℕ → ℝ) (ht : StrictMono t) (c d : ℝ)
    (A : ι → Atom) (B : κ → Atom) (ha : Valid n A) (hb : Valid n B)
    (wa : weight A = 1) (wb : weight B = 1) :
    ((∀ j ≤ n, profile t c A j = profile t d B j) ∧
     ∀ j ≤ n, quartet A j = quartet B j) ↔
    c = d ∧ ∀ j < n, gapLeft A j = gapLeft B j ∧ gapRight A j = gapRight B j := by
  sorry

theorem joint_necessary {n r : ℕ} (hn : 0 < n) (t f q : ℕ → ℝ)
    (ht : StrictMono t) (h : JointRealizes n t f q r) :
    JointValid n t f q ∧ (occupied n q).card - 1 ≤ r := by
  sorry

theorem gap_reconstruct {n : ℕ} (t f q : ℕ → ℝ)
    (ht : StrictMono t) (ok : JointValid n t f q) :
    let A := gapLaw n t f q
    Valid n A ∧ weight A = 1 ∧ Function.Injective (fun i => (A i).edge) ∧
      (∀ j ≤ n, profile t (decodedStem n t f) A j = f j) ∧
      ∀ j ≤ n, quartet A j = q j := by
  sorry

theorem refined_quartet {ι : Type*} [Fintype ι] [DecidableEq ι] (A : ι → Atom)
    (i : ι) (m : ℕ) (hm : 0 < m) (j : ℕ) :
    quartet (refinedAtoms A i m) j = quartet A j := by
  sorry

theorem joint_spectrum {n : ℕ} (hn : 0 < n) (t f q : ℕ → ℝ)
    (ht : StrictMono t) (r : ℕ) :
    JointRealizes n t f q r ↔ JointValid n t f q ∧ (occupied n q).card - 1 ≤ r := by
  sorry

theorem gap_stability (t f g q u : ℕ → ℝ) (ht : StrictMono t) (j : ℕ)
    (ε δ : ℝ) (a : |f j - g j| ≤ ε) (b : |f (j+1) - g (j+1)| ≤ ε)
    (p : |q j - u j| ≤ δ) (r : |q (j+1) - u (j+1)| ≤ δ) :
    let E := ε / (t (j+1) - t j) + δ
    |(levelMass t f j - q j) - (levelMass t g j - u j)| ≤ E ∧
    |(q (j+1) - levelMass t f j) - (u (j+1) - levelMass t g j)| ≤ E := by
  sorry

theorem gap_selection (q u : ℕ → ℝ) (j : ℕ) (δ : ℝ)
    (p : |q j - u j| ≤ δ) (r : |q (j+1) - u (j+1)| ≤ δ)
    (sep : q j < q (j+1) → 4*δ < q (j+1) - q j) :
    2*δ < u (j+1) - u j ↔ q j < q (j+1) := by
  sorry

end PathAttachmentChallenge
