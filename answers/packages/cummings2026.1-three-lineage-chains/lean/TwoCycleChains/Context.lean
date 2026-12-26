module

public import TwoCycleChains.Absorb
public import TwoCycleChains.ContextDefs

@[expose] public noncomputable section
namespace TwoCycleChains

open Filter
open scoped Topology

theorem calibrated_probes {k : ℕ} (m : ℕ) (q : Fin k → ℝ) (a b w : ℝ)
    (u : Fin k → ℝ) (ps qs : List Segment) (ha : 0 < a) (hb : 0 < b) (hw : 0 < w) :
    matchesProbes m q a b w u ps qs ↔ visible m q (summary ps) (summary qs) := by
  simp only [matchesProbes, visible, chain_triple, chain_response, add_right_inj, mul_right_inj' ha.ne',
    mul_right_inj' hb.ne', mul_right_inj' hw.ne', sub_left_inj]
  simp only [profile, ite_true, add_right_inj]
  rfl

theorem distinct_outsiders {k : ℕ} (m : ℕ) (q : Fin k → ℝ)
    (a b w : ℝ) (u : Fin k → ℝ)
    (ha : 0 < a) (hb : 0 < b) (hw : 0 < w)
    (h : 4 ≤ m ∧ ∃ i j, q i ≠ q j) (ps qs : List Segment) :
    matchesProbes m q a b w u ps qs ↔ Equivalent ps qs := by
  rw [calibrated_probes m q a b w u ps qs ha hb hw, summary_iff]
  constructor
  · obtain ⟨hm,i,j,hd⟩ := h
    have hij : i ≠ j := fun he => hd (congrArg q he)
    have hk : 2 ≤ k := by omega
    rintro ⟨ha,hb,hc⟩
    have hi := hc hm i
    have hj := hc hm j
    unfold read4 at hi hj
    have hs : summary ps 2 = summary qs 2 := by
      apply mul_right_cancel₀ (sub_ne_zero.mpr hd)
      linear_combination hi - hj
    funext l
    fin_cases l
    · exact ha (by omega) hk
    · exact hb (by omega) hk
    · exact hs
    · rw [hs] at hi
      exact add_right_cancel hi
  · intro he
    rw [he]
    exact ⟨fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩

theorem indistinguishable_blocks {k : ℕ} (m : ℕ) (q : Fin k → ℝ)
    (a b w : ℝ) (u : Fin k → ℝ)
    (ha : 0 < a) (hb : 0 < b) (hw : 0 < w)
    (h : ¬ (4 ≤ m ∧ ∃ i j, q i ≠ q j)) (p : Summary) (hp : active p)
    (hr : p ∈ regularSet) (U : Set Summary) (hu : U ∈ 𝓝 p) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ v ∈ U, active v ∧ v ∈ regularSet ∧
      matchesProbes m q a b w u (block p) (block v) ∧
      summary (block v) 2 = summary (block p) 2 + ε ∧
      ¬ Equivalent (block p) (block v) := by
  obtain ⟨z,hz⟩ : ∃ z : ℝ, 4 ≤ m → ∀ i, q i = z := by
    by_cases hk : 0 < k
    · exact ⟨q ⟨0,hk⟩, fun hm i => by_contra fun hn => h ⟨hm,i,⟨0,hk⟩,hn⟩⟩
    exact ⟨0, fun _ i => False.elim (hk (Nat.zero_lt_of_lt i.isLt))⟩
  let s := blockMap p
  let bump (ε : ℝ) : Summary := ![s 0,s 1,s 2+ε,s 3-ε*z]
  have hcont : Continuous bump := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [bump] <;> fun_prop
  have zero : bump 0 = blockMap p := by
    funext i
    fin_cases i <;> simp [bump,s]
  have near : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      bump ε ∈ blockMap '' (U ∩ {v | active v} ∩ regularSet) := by
    apply (hcont.continuousWithinAt (s := Set.Ioi 0) (x := 0)).eventually
    rw [zero]
    exact regular_image p hr _ (inter_mem (inter_mem hu (active_open.mem_nhds hp))
      (regular_open.mem_nhds hr))
  filter_upwards [near, self_mem_nhdsWithin] with ε hev he
  obtain ⟨v,⟨⟨hv,hact⟩,hrv⟩,hv'⟩ := hev
  refine ⟨v,hv,hact,hrv,?_⟩
  rw [calibrated_probes m q a b w u _ _ ha hb hw, summary_iff, block_summary, block_summary, hv']
  refine ⟨⟨fun _ _ => rfl, fun _ _ => rfl, ?_⟩, rfl, ?_⟩
  · intro hm i
    simp [read4, bump, s, hz hm i]
    ring
  · intro heq
    have heq' : s 2 = s 2 + ε := congrFun heq 2
    change 0 < ε at he
    linarith

end TwoCycleChains
