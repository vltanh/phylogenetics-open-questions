module

public import AllLevelsAPX.Cover
public import AllLevelsAPX.Frequency

@[expose] public section

noncomputable section
namespace AllLevelsAPX
open Finset
open scoped Classical BigOperators

theorem cover_instance (k : ℕ) (hk : 1 ≤ k) (G : Instance) :
    G.source.valid ∧ (∀ v, sourceDegree G.source v ≤ 3) ∧
    (∀ t, occurrence (direct k G.source) t ≤ frequency k 3) ∧
    sourceOpt G.source + G.cost = G.source.A.length ∧ G.source.A.length ≤ 26*G.cost ∧
    G.source.A.length = 5*G.n + G.A.card ∧
    ∀ r, G.Covers (G.extract r) ∧
      (G.extract r).card - G.cost ≤ sourceOpt G.source - forward G.source r :=
  ⟨G.source_valid,G.source_degree,frequency_bound k hk _ G.source_valid 3 G.source_degree,
    G.exact_source,G.cover_bound,G.source_size,fun r => ⟨(G.decode r).1,G.decode_loss r⟩⟩

theorem cover_transfer (k : ℕ) (hk : 1 ≤ k) (G : Instance) (rigid : FrameRigidity k) :
    let D := G.source
    let T := direct k D
    targetOpt k T + G.cost = (packetSize k false+1)*D.A.length ∧
    targetOpt k T ≤ (26*packetSize k false+25)*G.cost ∧
    ∀ N, Valid N (support T).card k →
      let C := G.extract (recovered N T D)
      G.Covers C ∧ C.card - G.cost ≤ targetOpt k T - score N (renumbered T) := by
  dsimp only
  obtain ⟨valid,_,_,sourceEq,size,_,decode⟩ := cover_instance k hk G
  have eq := (direct_bound k hk G.source valid rigid).1
  have count : targetOpt k (direct k G.source) + G.cost =
      (packetSize k false+1)*G.source.A.length := by
    rw [eq,baseDirect,add_assoc,sourceEq,add_mul,one_mul]
  refine ⟨count,?_,?_⟩
  · have bound := Nat.mul_le_mul_left (packetSize k false+1) size
    rw [← count] at bound
    apply Nat.le_of_add_le_add_right (b := G.cost)
    exact bound.trans (by ring_nf;exact le_rfl)
  · intro N hN
    let r := recovered N (direct k G.source) G.source
    have gap := (recover_order k hk G.source valid rigid N hN).2.2
    exact ⟨(decode r).1,(decode r).2.trans gap⟩

theorem simple_suboptimal (k : ℕ) (hk : 1 ≤ k) (D : Digraph) (ok : D.valid)
    (rigid : FrameRigidity k) (many : k < sourceOpt D)
    (N : Network) (valid : Valid N (support (direct k D)).card k) (simple : Simple N) :
    score N (renumbered (direct k D)) < targetOpt k (direct k D) := by
  rw [(direct_bound k hk D ok rigid).1]
  exact (simple_ceiling k hk D ok rigid N valid simple).trans_lt (Nat.add_lt_add_left many _)

theorem hardness_threshold (B m A S z ε : ℝ) (b : 0 ≤ B) (a : 0 < A)
    (pos : 0 ≤ ε) (threshold : ε*(252+375*B) < 2)
    (approx : (1-ε)*(B*m+A) ≤ z) (repair : z ≤ B*m+S) (base : 2*m ≤ 3*S) :
    125*A < 126*S := by
  have charge := mul_le_mul_of_nonneg_left base (mul_nonneg pos b)
  have lower : 2*(1-ε)*A ≤ (2+3*ε*B)*S := by linarith
  by_contra! no
  have scale := mul_le_mul_of_nonneg_left no (show 0 ≤ 2+3*ε*B by positivity)
  linarith [mul_lt_mul_of_pos_right threshold a]

theorem threshold_transfer (k : ℕ) (hk : 1 ≤ k) (D : Digraph) (ok : D.valid)
    (rigid : FrameRigidity k) (N : Network) (valid : Valid N (support (direct k D)).card k)
    (ε : ℝ) (nonneg : 0 ≤ ε) (threshold : ε*(252+375*(packetSize k false : ℝ)) < 2)
    (approx : (1-ε)*targetOpt k (direct k D) ≤ score N (renumbered (direct k D)))
    (S : ℕ) (better : forward D (recovered N (direct k D) D) ≤ S)
    (base : 2*D.A.length ≤ 3*S) : 125*sourceOpt D < 126*S := by
  have bound := (recover_order k hk D ok rigid N valid).2.1.trans (Nat.add_le_add_left better _)
  have pos : 0 < sourceOpt D := by
    have := reverse_bound D ok
    have := List.length_pos_iff.mpr ok.1
    omega
  rw [(direct_bound k hk D ok rigid).1,baseDirect] at approx
  push_cast at approx
  have high := hardness_threshold (packetSize k false) D.A.length (sourceOpt D) S
    (score N (renumbered (direct k D))) ε (by positivity) (by exact_mod_cast pos)
    nonneg threshold approx (by unfold baseDirect at bound;exact_mod_cast bound)
    (by exact_mod_cast base)
  exact_mod_cast high

end AllLevelsAPX
