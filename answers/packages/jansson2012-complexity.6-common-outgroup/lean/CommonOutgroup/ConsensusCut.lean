module

public import CommonOutgroup.Closure
public import CommonOutgroup.Deletion

@[expose] public section
namespace CommonOutgroup

noncomputable section

open Finset

variable {V C : Type*} [Fintype V] [Fintype C] {a r q : ℕ}

theorem compatible_demands (G : Graph V C) (a r : ℕ) :
    ∃ H, IsTree H ∧ demands G a r ⊆ shown H := by
  classical
  have hs : Separates G {none} := ⟨mem_singleton_self _,by simp⟩
  exact ⟨_,realize_tree _ _ _ _,realize_fits hs a r⟩

variable [DecidableEq (Parts V C a r)] [DecidableEq (Triple (Parts V C a r))]

theorem consensus_family (G : Graph V C) (a r : ℕ) [DecidableEq (Parts V C a r)] :
    let R := demands (residual G) a r
    let F := probes R
    F.Nonempty ∧ (∀ U ∈ F, IsTree U) ∧
      Excludes (shared F) ∧ (∀ K, IsTree K → (shared F ⊆ shown K ↔ R ⊆ shown K)) := by
  obtain ⟨H,hh,hf⟩ := compatible_demands (residual G) a r
  refine ⟨⟨_,mem_insert_self _ _⟩,fun _ h => (probe_sound hh hf _ h).1,?_,?_⟩
  · rw [probe_intersection hh hf]
    exact excludes_forced (residual_avoidable G) a r
  · intro K hk
    rw [probe_intersection hh hf,forced_iff hk]

omit [DecidableEq (Parts V C a r)] [DecidableEq (Triple (Parts V C a r))] in
theorem residual_extract (G : Graph V C) (H : Tree V C a r) :
    extract (residual G) H = extract G H := by
  rfl

theorem consensus_transfer (G : Graph V C) {H : Tree V C a r} {S : Finset (Option V)}
    (ha : 6 * (ordinary V C r) ^ 2 + 2 ≤ a)
    (hr : r = q * (Fintype.card V + 2)) (hq : 2 ≤ q)
    (hh : IsTree H) (hs : Separates G S) (hpos : 0 < cost (residual G) S)
    {m d : ℕ} (hmd : d ≤ m) :
    let P := shared (probes (demands (residual G) a r))
    P ⊆ shown H →
    (∀ K, IsTree K → P ⊆ shown K → d * (shown H \ P).card ≤ m * (shown K \ P).card) →
      Separates G (extract G H) ∧
      d * q * cost G (extract G H) ≤ m * (q + 1) * cost G S := by
  intro P hF h
  have ht := (consensus_family G a r).2.2
  have hf := (ht.2 H hh).mp hF
  obtain ⟨hs',hu⟩ := transfer ht.1 ha hr hq hh hf (S := S) hs hpos m d
    (fun K hK hK' => h K hK ((ht.2 K hK).mpr hK'))
  rw [residual_extract] at hs' hu
  exact ⟨hs',residual_transfer (G := G) hs' hs (Nat.mul_le_mul hmd (Nat.le_succ q)) hu⟩

end

end CommonOutgroup
