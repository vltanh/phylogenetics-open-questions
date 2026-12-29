module

public import BlobAmplification.Closure
public import BlobAmplification.LayerDefs

@[expose] public section

namespace BlobAmplification

variable {α : Type*} [DecidableEq α]

theorem fanSeeds_valid {U A : Finset α} (hAU : A ⊆ U) (hA : A.card = 3) :
    fanSeeds U A ⊆ quartets U := by
  intro q hq
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq
  obtain ⟨hxU, hxA⟩ := Finset.mem_sdiff.mp hx
  refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
  · exact Finset.insert_subset hxU hAU
  · simp [hxA, hA]

theorem fanSeeds_card {U A : Finset α} (hAU : A ⊆ U) (hA : A.card = 3) :
    (fanSeeds U A).card = U.card - 3 := by
  have hinj : Set.InjOn (fun x => insert x A) (↑(U \ A) : Set α) := by
    intro x hx y hy hxy
    have hxA := (Finset.mem_sdiff.mp hx).2
    change insert x A = insert y A at hxy
    have hxin : x ∈ insert y A := by rw [← hxy]; simp
    rcases Finset.mem_insert.mp hxin with h | h
    · exact h
    · exact (hxA h).elim
  rw [fanSeeds, Finset.card_image_of_injOn hinj,
    Finset.card_sdiff_of_subset hAU, hA]

/-- `lem:fan` Two fan rows and a witness fill their five-set in one layer. -/
theorem fan_two {U : Finset α} {T : Table α} {B D : Finset (Finset α)}
    {a b c : α} (hd : a ≠ b ∧ a ≠ c ∧ b ≠ c)
    (hAU : ({a, b, c} : Finset α) ⊆ U)
    (hC : Produces U T B D)
    {x y : α} (hxU : x ∈ U) (hyU : y ∈ U)
    (hxA : x ∉ ({a, b, c} : Finset α))
    (hyA : y ∉ ({a, b, c} : Finset α)) (hxy : x ≠ y)
    (hQx : insert x {a,b,c} ∈ B) (hQy : insert y {a,b,c} ∈ B)
    (hsep : ({a, c, x, y} : Finset α) ∈ B ∨ ({x, y} : Finset α) ∉ T {a, c, x, y}) :
    quartets (insert x (insert y {a, b, c})) ⊆ D := by
  let A : Finset α := {a, b, c}
  let S : Finset α := insert x (insert y A)
  have hA : A.card = 3 := Finset.card_triple_eq_three_iff.mpr hd
  have hxN : x ∉ insert y A := by simp [A, hxy, hxA]
  have hyN : y ∉ A := hyA
  have hS : S.card = 5 := by
    simp only [S, Finset.card_insert_of_notMem hxN,
      Finset.card_insert_of_notMem hyN, hA]
  have hSU : S ⊆ U := Finset.insert_subset hxU (Finset.insert_subset hyU hAU)
  have hSx : S.erase x = insert y A := by
    ext z
    simp only [S, Finset.mem_erase, Finset.mem_insert]
    aesop
  have hSy : S.erase y = insert x A := by
    ext z
    simp only [S, Finset.mem_erase, Finset.mem_insert]
    aesop
  have hSb : S.erase b = {a, c, x, y} := by
    ext z
    simp only [S, A, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxA hyA
    aesop
  have hbx : b ≠ x := by intro h; subst x; simp at hxA
  have hby : b ≠ y := by intro h; subst y; simp at hyA
  intro q hq
  apply hC S hSU hS x (by simp [S]) y (by simp [S]) hxy
  · rw [hSx]
    exact hQy
  · rw [hSy]
    exact hQx
  · refine ⟨b, by simp [S, A], hbx, hby, ?_⟩
    simpa [hSb] using hsep
  · exact hq

/-- `lem:fan` A quartet with k outside taxa occurs by layer k minus one. -/
theorem fan_levels {U : Finset α} {T : Table α} {L : ℕ → Finset (Finset α)}
    {a b c : α} (hd : a ≠ b ∧ a ≠ c ∧ b ≠ c)
    (hAU : ({a, b, c} : Finset α) ⊆ U)
    (hC : ∀ m, Produces U T (L m) (L (m+1))) (hseed : fanSeeds U {a, b, c} ⊆ L 0)
    (hsep : ∀ x ∈ U \ ({a, b, c} : Finset α),
      ∀ y ∈ U \ ({a, b, c} : Finset α), x ≠ y →
        ({a, c, x, y} : Finset α) ∈ L 0 ∨ ({x, y} : Finset α) ∉ T {a, c, x, y}) :
    ∀ q ∈ quartets U, q ∈ L ((q \ ({a,b,c} : Finset α)).card - 1) := by
  let A : Finset α := {a, b, c}
  have hA : A.card = 3 := Finset.card_triple_eq_three_iff.mpr hd
  have aux : ∀ k : ℕ, ∀ q : Finset α, q ⊆ U → q.card = 4 →
      (q \ A).card = k → q ∈ L (k-1) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro q hqU hq4 hk
      have hcover : q ⊆ A ∪ (q \ A) := by
        intro z hz
        by_cases hzA : z ∈ A <;> simp [hzA, hz]
      have hpos : 0 < k := by
        have h1 := Finset.card_le_card hcover
        have h2 := Finset.card_union_le A (q \ A)
        omega
      by_cases hk1 : k ≤ 1
      · have hR : (q \ A).card = 1 := by omega
        obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hR
        have hxR : x ∈ q \ A := by rw [hx]; simp
        obtain ⟨hxq, hxA⟩ := Finset.mem_sdiff.mp hxR
        have hsub : q ⊆ insert x A := by
          intro z hz
          by_cases hzA : z ∈ A
          · exact Finset.mem_insert_of_mem hzA
          · have hzR : z ∈ q \ A := Finset.mem_sdiff.mpr ⟨hz, hzA⟩
            rw [hx] at hzR
            have hzx : z = x := Finset.mem_singleton.mp hzR
            simp [hzx]
        have heq : q = insert x A :=
          Finset.eq_of_subset_of_card_le hsub (by simp [hxA, hA, hq4])
        rw [heq,show k-1=0 by omega]
        exact hseed (Finset.mem_image.mpr
          ⟨x, Finset.mem_sdiff.mpr ⟨hqU hxq, hxA⟩, rfl⟩)
      by_cases hk2 : k = 2
      · have hR : (q \ A).card = 2 := by omega
        obtain ⟨x, y, hxy, hRxy⟩ := Finset.card_eq_two.mp hR
        have hxR : x ∈ q \ A := by rw [hRxy]; simp
        have hyR : y ∈ q \ A := by rw [hRxy]; simp
        obtain ⟨hxq, hxA⟩ := Finset.mem_sdiff.mp hxR
        obtain ⟨hyq, hyA⟩ := Finset.mem_sdiff.mp hyR
        have hxU := hqU hxq
        have hyU := hqU hyq
        have hsub : q ⊆ insert x (insert y A) := by
          intro z hz
          by_cases hzA : z ∈ A
          · simp [hzA]
          · have hzR : z ∈ q \ A := Finset.mem_sdiff.mpr ⟨hz, hzA⟩
            rw [hRxy] at hzR
            simp only [Finset.mem_insert, Finset.mem_singleton] at hzR ⊢
            tauto
        rw [hk2]
        exact fan_two hd hAU (hC 0) hxU hyU hxA hyA hxy
          (hseed (Finset.mem_image.mpr ⟨x, Finset.mem_sdiff.mpr ⟨hxU, hxA⟩, rfl⟩))
          (hseed (Finset.mem_image.mpr ⟨y, Finset.mem_sdiff.mpr ⟨hyU, hyA⟩, rfl⟩))
          (hsep x (Finset.mem_sdiff.mpr ⟨hxU, hxA⟩)
            y (Finset.mem_sdiff.mpr ⟨hyU, hyA⟩) hxy)
          (Finset.mem_powersetCard.mpr ⟨hsub, hq4⟩)
      · have hk3 : 2 < (q \ A).card := by omega
        obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩ :=
          Finset.two_lt_card_iff.mp hk3
        have hnot : ¬ A ⊆ q := by
          intro hAQ
          have hc := Finset.card_sdiff_of_subset hAQ
          rw [hq4, hA] at hc
          omega
        obtain ⟨w, hwA, hwnq⟩ := Finset.not_subset.mp hnot
        let S : Finset α := insert w q
        have hSU : S ⊆ U := Finset.insert_subset (hAU hwA) hqU
        have hS : S.card = 5 := by simp [S, hwnq, hq4]
        have hknown : ∀ t ∈ q \ A, S.erase t ∈ L (k-1-1) := by
          intro t ht
          have htq := (Finset.mem_sdiff.mp ht).1
          have htA := (Finset.mem_sdiff.mp ht).2
          have htS : t ∈ S := Finset.mem_insert_of_mem htq
          have hcard : (S.erase t).card = 4 := by
            rw [Finset.card_erase_of_mem htS, hS]
          have hdiff : S.erase t \ A = (q \ A).erase t := by
            ext v
            simp only [S, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
            aesop
          have hlen : (S.erase t \ A).card = k - 1 := by
            rw [hdiff, Finset.card_erase_of_mem ht, hk]
          exact ih (k - 1) (by omega) (S.erase t)
            ((Finset.erase_subset _ _).trans hSU) hcard hlen
        have hxS : x ∈ S := Finset.mem_insert_of_mem (Finset.mem_sdiff.mp hx).1
        have hyS : y ∈ S := Finset.mem_insert_of_mem (Finset.mem_sdiff.mp hy).1
        have hzS : z ∈ S := Finset.mem_insert_of_mem (Finset.mem_sdiff.mp hz).1
        rw [show k-1=k-1-1+1 by omega]
        apply hC (k-1-1) S hSU hS x hxS y hyS hxy (hknown x hx) (hknown y hy)
        · exact ⟨z, hzS, hxz.symm, hyz.symm, Or.inl (hknown z hz)⟩
        · exact Finset.mem_powersetCard.mpr ⟨Finset.subset_insert _ _, hq4⟩
  intro q hq
  obtain ⟨hqU, hq4⟩ := Finset.mem_powersetCard.mp hq
  exact aux (q \ A).card q hqU hq4 rfl

/-- `lem:fan` A closed family containing a witnessed fan is complete. -/
theorem fan_forces {U : Finset α} {T : Table α} {B : Finset (Finset α)}
    {a b c : α} (hd : a ≠ b ∧ a ≠ c ∧ b ≠ c)
    (hAU : ({a, b, c} : Finset α) ⊆ U)
    (hC : Closed U T B) (hseed : fanSeeds U {a, b, c} ⊆ B)
    (hsep : ∀ x ∈ U \ ({a, b, c} : Finset α),
      ∀ y ∈ U \ ({a, b, c} : Finset α), x ≠ y →
        ({a, c, x, y} : Finset α) ∈ B ∨ ({x, y} : Finset α) ∉ T {a, c, x, y}) : quartets U ⊆ B := by
  exact fun q hq => fan_levels (L := fun _ => B) hd hAU (fun _ => hC) hseed hsep q hq

theorem fan_saturates {U : Finset α} {T : Table α} {a b c : α}
    (hd : a ≠ b ∧ a ≠ c ∧ b ≠ c)
    (hAU : ({a, b, c} : Finset α) ⊆ U)
    (hsep : ∀ x ∈ U \ ({a, b, c} : Finset α),
      ∀ y ∈ U \ ({a, b, c} : Finset α), x ≠ y →
        ({x, y} : Finset α) ∉ T {a, c, x, y}) :
    closure U T (fanSeeds U {a, b, c}) = quartets U := by
  apply Finset.Subset.antisymm
  · exact fun q hq => (mem_closure_iff.mp hq).1
  · apply fan_forces hd hAU (closure_closed U T _)
    · exact seeds_subset_closure (fanSeeds_valid hAU
        (Finset.card_triple_eq_three_iff.mpr hd))
    · exact fun x hx y hy hxy => Or.inr (hsep x hx y hy hxy)

/-- Two interior leaves cannot be a cherry in the quartet with the two endpoint
leaves of the ordered caterpillar.  This is the concrete cut-rule witness. -/
theorem ordered_endpoints_separate {a c x y : ℕ}
    (hax : a < x) (hay : a < y) (hxc : x < c) (hyc : y < c) :
    ({x, y} : Finset ℕ) ∉ orderedCherries {a, c, x, y} := by
  classical
  intro h
  obtain ⟨_, hlo | hhi⟩ := Finset.mem_filter.mp h
  · have hamin : a ∈ ({a, c, x, y} : Finset ℕ) \ {x, y} := by
      simp [ne_of_lt hax, ne_of_lt hay]
    have hx := hlo x (by simp) a hamin
    omega
  · have hcmax : c ∈ ({a, c, x, y} : Finset ℕ) \ {x, y} := by
      simp [ne_of_gt hxc, ne_of_gt hyc]
    have hx := hhi x (by simp) c hcmax
    omega

theorem endpointAnchors_card {n : ℕ} (hn : 4 ≤ n) :
    (endpointAnchors n).card = 3 := by
  apply Finset.card_triple_eq_three_iff.mpr
  constructor
  · omega
  constructor <;> omega

theorem endpointAnchors_subset {n : ℕ} (hn : 4 ≤ n) :
    endpointAnchors n ⊆ Finset.range n := by
  intro x hx
  simp only [endpointAnchors, Finset.mem_insert, Finset.mem_singleton] at hx
  simp only [Finset.mem_range]
  rcases hx with rfl | rfl | rfl <;> omega

/-- `thm:fan` The endpoint quartet separates the two nonanchors. -/
theorem endpoint_separation (n : ℕ) (hn : 4 ≤ n) :
    ∀ x ∈ Finset.range n \ ({0,1,n-1} : Finset ℕ),
      ∀ y ∈ Finset.range n \ ({0,1,n-1} : Finset ℕ), x ≠ y →
        ({x,y} : Finset ℕ) ∉ orderedCherries {0,n-1,x,y} := by
  intro x hx y hy _
  obtain ⟨hxU, hxA⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨hyU, hyA⟩ := Finset.mem_sdiff.mp hy
  have hxn := Finset.mem_range.mp hxU
  have hyn := Finset.mem_range.mp hyU
  have hx0 : x ≠ 0 := by intro h; subst x; simp at hxA
  have hy0 : y ≠ 0 := by intro h; subst y; simp at hyA
  have hxe : x ≠ n - 1 := by intro h; subst x; simp at hxA
  have hye : y ≠ n - 1 := by intro h; subst y; simp at hyA
  exact ordered_endpoints_separate (by omega) (by omega) (by omega) (by omega)

/-- `thm:fan` The caterpillar fan forces complete collapse. -/
theorem caterpillar_fan_full (n : ℕ) (hn : 4 ≤ n) :
    closure (Finset.range n) orderedCherries
      (fanSeeds (Finset.range n) (endpointAnchors n)) = quartets (Finset.range n) := by
  apply fan_saturates
    (show (0 : ℕ) ≠ 1 ∧ (0 : ℕ) ≠ n - 1 ∧ (1 : ℕ) ≠ n - 1 by omega)
    (endpointAnchors_subset hn)
  exact endpoint_separation n hn

theorem caterpillar_fan_card (n : ℕ) (hn : 4 ≤ n) :
    (fanSeeds (Finset.range n) (endpointAnchors n)).card = n - 3 := by
  simpa using fanSeeds_card (endpointAnchors_subset hn) (endpointAnchors_card hn)

/-- `thm:fan` Its seed count is minimal. -/
theorem caterpillar_minimum (n : ℕ) (hn : 4 ≤ n) :
    IsLeast {s : ℕ | ∃ seeds : Finset (Finset ℕ),
      seeds ⊆ quartets (Finset.range n) ∧ seeds.card = s ∧
      closure (Finset.range n) orderedCherries seeds = quartets (Finset.range n)}
      (n - 3) := by
  constructor
  · exact ⟨fanSeeds (Finset.range n) (endpointAnchors n),
      fanSeeds_valid (endpointAnchors_subset hn) (endpointAnchors_card hn),
      caterpillar_fan_card n hn, caterpillar_fan_full n hn⟩
  · intro s hs
    obtain ⟨seeds, hvalid, hcard, hfull⟩ := hs
    have hb := complete_collapse_requires_seeds (Finset.range n) orderedCherries
      seeds (by simpa using hn) hvalid hfull
    simpa [hcard] using hb

/-- `thm:fan` Every positive seed count attains the shifted bound on a caterpillar. -/
theorem output_bound_attained (s : ℕ) (hs : 0 < s) :
    ∃ U : Finset ℕ, ∃ seeds : Finset (Finset ℕ),
      U.card = s + 3 ∧ seeds ⊆ quartets U ∧ seeds.card = s ∧
      (closure U orderedCherries seeds).card = (s + 3).choose 4 := by
  have hn : 4 ≤ s + 3 := by omega
  refine ⟨Finset.range (s + 3),
    fanSeeds (Finset.range (s + 3)) (endpointAnchors (s + 3)), by simp,
    fanSeeds_valid (endpointAnchors_subset hn) (endpointAnchors_card hn), ?_, ?_⟩
  · simpa using caterpillar_fan_card (s + 3) hn
  · rw [caterpillar_fan_full (s + 3) hn]
    simp [quartets]

end BlobAmplification
