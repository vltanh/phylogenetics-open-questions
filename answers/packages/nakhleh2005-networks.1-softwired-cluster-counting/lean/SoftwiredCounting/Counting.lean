module

public import SoftwiredCounting.Paths

@[expose] public section

namespace SoftwiredCounting

variable {n m : ℕ} (G : EdgeData n m)

theorem bool_eq_of_true_iff {b c : Bool} (h : b = true ↔ c = true) : b = c := by
  cases b <;> cases c <;> simp_all

theorem side_choice_iff (a b : Bool) : (if a then b else !b) = b ↔ a = true := by
  cases a <;> cases b <;> decide

theorem mainEdge_coherent (c : MainCode G) (e : Fin m)
    (h : c.1 (G.left e) = c.1 (G.right e)) :
    mainEdge G c e = c.1 (G.left e) := by
  simp [mainEdge, h]

theorem mainEdge_at_cut (c : MainCode G) (e : {e : Fin m // e ∈ cut G c.1}) :
    mainEdge G c e.val = c.2 e := by simp [mainEdge, e.property]

theorem localEdge_at_incident (c : LocalCode G)
    (e : {e : Fin m // e ∈ incident G c.1}) :
    localEdge G c e.val = c.2 e := by simp [localEdge, e.property]

/-- Distinct codes have distinct actual taxon sets, including all multiplicity issues. -/
theorem encode_injective : Function.Injective (encode G) := by
  classical
  intro c d h
  have he : ∀ l, Encoded G c l ↔ Encoded G d l := by
    intro l
    simpa only [mem_encode] using (show l ∈ encode G c ↔ l ∈ encode G d by rw [h])
  cases c with
  | inl c =>
      rcases c with ⟨b, ⟨a, t⟩⟩
      cases d with
      | inl d =>
          rcases d with ⟨b', ⟨a', t'⟩⟩
          have hb : b = b' := (he (.anchor b)).mp rfl
          subst b'
          have ha : a = a' := by
            funext i
            exact bool_eq_of_true_iff (he (.marker i))
          subst a'
          have ht : t = t' := by
            funext e
            apply bool_eq_of_true_iff
            simpa only [Encoded, mainEdge_at_cut] using he (.edge e.val)
          subst t'
          rfl
      | inr d =>
          cases d <;> exact False.elim ((he (.anchor b)).mp rfl)
  | inr c =>
      cases c with
      | inl c =>
          rcases c with ⟨i, t⟩
          cases d with
          | inl d =>
              rcases d with ⟨b, a, s⟩
              exact False.elim ((he (.anchor b)).mpr rfl)
          | inr d =>
              cases d with
              | inl d =>
                  rcases d with ⟨i', t'⟩
                  have hi : i = i' := (he (.marker i)).mp rfl
                  subst i'
                  have ht : t = t' := by
                    funext e
                    apply bool_eq_of_true_iff
                    simpa only [Encoded, localEdge_at_incident] using he (.edge e.val)
                  subst t'
                  rfl
              | inr e => exact False.elim ((he (.marker i)).mp rfl)
      | inr e =>
          cases d with
          | inl d =>
              rcases d with ⟨b, a, s⟩
              exact False.elim ((he (.anchor b)).mpr rfl)
          | inr d =>
              cases d with
              | inl d =>
                  rcases d with ⟨i, t⟩
                  exact False.elim ((he (.marker i)).mpr rfl)
              | inr f =>
                  have hef : e = f := (he (.edge e)).mp rfl
                  subst f
                  rfl

theorem encode_ne_univ (c : ClusterCode G) : encode G c ≠ Finset.univ := by
  classical
  intro h
  cases c with
  | inl c =>
      rcases c with ⟨b, a, t⟩
      have hh : Label.anchor (!b) ∈ encode G (.inl (b, ⟨a, t⟩)) := by rw [h]; simp
      cases b <;> simp [Encoded] at hh
  | inr c =>
      have hh : Label.anchor false ∈ encode G (.inr c) := by rw [h]; simp
      cases c <;> simp [Encoded] at hh

/-- A complete record of marker bits and coherent edge bits produces a main code. -/
def codeFromBits (A : Fin n → Bool) (Y : Fin m → Bool) : MainCode G :=
  ⟨A, fun e => Y e.val⟩

theorem codeFromBits_edge (A : Fin n → Bool) (Y : Fin m → Bool)
    (hY : ∀ e, A (G.left e) = A (G.right e) → Y e = A (G.left e)) (e : Fin m) :
    mainEdge G (codeFromBits G A Y) e = Y e := by
  classical
  by_cases h : e ∈ cut G A
  · simp [mainEdge, codeFromBits, h]
  · have heq : A (G.left e) = A (G.right e) := by simpa using h
    simpa [mainEdge, codeFromBits, h] using (hY e heq).symm

theorem top_cluster_encoded (a : Fin n → Bool) (q : Fin m → Bool)
    (b : Bool) (j : Fin (n + 1)) :
    ∃ c : ClusterCode G, cluster G a q (.top b j) = encode G c := by
  classical
  let A : Fin n → Bool := fun v => decide (j.val ≤ v.val ∧ a v = b)
  let Y : Fin m → Bool := fun e => A (selected G q e)
  have hY : ∀ e, A (G.left e) = A (G.right e) → Y e = A (G.left e) := by
    intro e h
    cases hq : q e <;> simp [Y, selected, hq, h]
  refine ⟨.inl (b, codeFromBits G A Y), ?_⟩
  ext l
  cases l with
  | anchor c => simp [Desc, Encoded]
  | marker v => simp [Desc, Encoded, codeFromBits, A]
  | edge e =>
      simp only [mem_cluster, mem_encode, Desc, Encoded]
      rw [codeFromBits_edge G A Y hY]
      simp [Y, A]

theorem track_cluster_encoded (a : Fin n → Bool) (q : Fin m → Bool)
    (i : Fin n) (j : Fin (m + 1)) :
    ∃ c : ClusterCode G, cluster G a q (.track i j) = encode G c := by
  classical
  let B : {e : Fin m // e ∈ incident G i} → Bool :=
    fun e => decide (j.val ≤ e.val.val ∧ selected G q e.val = i)
  refine ⟨.inr (.inl ⟨i, B⟩), ?_⟩
  ext l
  cases l with
  | anchor b => simp [Desc, Encoded]
  | marker v => simp [Desc, Encoded]
  | edge e =>
      by_cases hi : e ∈ incident G i
      · simp [Desc, Encoded, localEdge, hi, B]
      · have hp : selected G q e ≠ i := by
          intro hh
          apply hi
          simpa [hh] using selected_incident G q e
        simp [Desc, Encoded, localEdge, hi, hp]

/-- Every non-root spine position is absorbed into one of the maximal code families. -/
theorem cluster_encoded_or_full (a : Fin n → Bool) (q : Fin m → Bool)
    (v : Vertex n m) :
    cluster G a q v = Finset.univ ∨ ∃ c : ClusterCode G, cluster G a q v = encode G c := by
  classical
  cases v with
  | root => exact Or.inl (root_cluster G a q)
  | top b j => exact Or.inr (top_cluster_encoded G a q b j)
  | track i j => exact Or.inr (track_cluster_encoded G a q i j)
  | selector i =>
      have hs : cluster G a q (.selector i) = cluster G a q (.track i 0) := by
        ext l
        cases l <;> simp [Desc]
      rw [hs]
      exact Or.inr (track_cluster_encoded G a q i 0)
  | join e =>
      right
      refine ⟨.inr (.inr e), ?_⟩
      ext l
      cases l <;> simp [Desc, Encoded]
  | edge e =>
      right
      refine ⟨.inr (.inr e), ?_⟩
      ext l
      cases l <;> simp [Desc, Encoded]

/-- For coherent output bits, an endpoint with the requested bit can always be selected. -/
theorem selected_output (A : Fin n → Bool) (Y : Fin m → Bool)
    (hY : ∀ e, A (G.left e) = A (G.right e) → Y e = A (G.left e)) (e : Fin m) :
    A (selected G (fun f => decide (A (G.right f) = Y f)) e) = Y e := by
  by_cases h : A (G.right e) = Y e
  · simp [selected, h]
  · have hleft : A (G.left e) = Y e := by
      have hc := hY e
      cases hl : A (G.left e) <;> cases hr : A (G.right e) <;>
        cases hy : Y e <;> simp_all
    simp [selected, h, hleft]

theorem main_code_realized (b : Bool) (c : MainCode G) :
    ∃ a q v, encode G (.inl (b, c)) = cluster G a q v := by
  classical
  let a : Fin n → Bool := fun i => if c.1 i then b else !b
  let q : Fin m → Bool := fun e => decide (c.1 (G.right e) = mainEdge G c e)
  have hparent : ∀ e, c.1 (selected G q e) = mainEdge G c e := by
    intro e
    exact selected_output G c.1 (mainEdge G c) (mainEdge_coherent G c) e
  refine ⟨a, q, .top b 0, ?_⟩
  ext l
  cases l with
  | anchor d => simp [Encoded, Desc]
  | marker i => simp [Encoded, Desc, a]
  | edge e =>
      simp only [mem_encode, mem_cluster, Encoded, Desc, Fin.val_zero,
        Nat.zero_le, true_and]
      change mainEdge G c e = true ↔ (if c.1 (selected G q e) then b else !b) = b
      rw [side_choice_iff, hparent]

def localSelection (c : LocalCode G) (e : Fin m) : Bool :=
  if G.left e = c.1 then !(localEdge G c e) else localEdge G c e

theorem localSelection_spec (c : LocalCode G) (e : Fin m) :
    selected G (localSelection G c) e = c.1 ↔ localEdge G c e = true := by
  classical
  by_cases hl : G.left e = c.1
  · have hr : G.right e ≠ c.1 := by
      intro hr
      exact G.distinct e (hl.trans hr.symm)
    cases hy : localEdge G c e <;> simp [selected, localSelection, hl, hr, hy]
  · by_cases hr : G.right e = c.1
    · cases hy : localEdge G c e <;> simp [selected, localSelection, hl, hr, hy]
    · have hn : e ∉ incident G c.1 := by simp [hl, hr]
      simp [selected, localSelection, hl, localEdge, hn]

theorem local_code_realized (c : LocalCode G) :
    ∃ a q v, encode G (.inr (.inl c)) = cluster G a q v := by
  classical
  refine ⟨fun _ => false, localSelection G c, .selector c.1, ?_⟩
  ext l
  cases l with
  | anchor b => simp [Encoded, Desc]
  | marker i => simp [Encoded, Desc]
  | edge e => simp [Encoded, Desc, localSelection_spec]

theorem singleton_code_realized (e : Fin m) :
    ∃ a q v, encode G (.inr (.inr e)) = cluster G a q v := by
  classical
  refine ⟨fun _ => false, fun _ => false, .edge e, ?_⟩
  ext l
  cases l <;> simp [Encoded, Desc]

theorem encode_is_proper (c : ClusterCode G) : IsProperCluster G (encode G c) := by
  refine ⟨encode_ne_univ G c, ?_⟩
  cases c with
  | inl c => exact main_code_realized G c.1 c.2
  | inr c =>
      cases c with
      | inl c => exact local_code_realized G c
      | inr e => exact singleton_code_realized G e

/-- Complete equality of the actual switched-path cluster family and the code image. -/
theorem properClusters_eq_image :
    properClusters G = Finset.univ.image (encode G) := by
  classical
  ext C
  rw [mem_properClusters, Finset.mem_image]
  constructor
  · rintro ⟨hne, a, q, v, rfl⟩
    rcases cluster_encoded_or_full G a q v with hfull | ⟨c, hc⟩
    · exact False.elim (hne hfull)
    · exact ⟨c, Finset.mem_univ c, hc.symm⟩
  · rintro ⟨c, _, rfl⟩
    exact encode_is_proper G c

theorem main_code_card : Fintype.card (MainCode G) = partitionFunction G := by
  classical
  simp only [MainCode, partitionFunction, Fintype.card_sigma, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]

theorem local_code_card :
    Fintype.card (LocalCode G) = ∑ i : Fin n, 2 ^ (incident G i).card := by
  classical
  simp only [LocalCode, Fintype.card_sigma, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]

/-- The original paper's proper edge-cluster convention. -/
theorem exact_cluster_count :
    (properClusters G).card =
      2 * partitionFunction G + (∑ i : Fin n, 2 ^ (incident G i).card) + m := by
  classical
  rw [properClusters_eq_image, Finset.card_image_of_injective _ (encode_injective G)]
  simp only [Finset.card_univ, ClusterCode, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_bool, Fintype.card_fin]
  rw [main_code_card, local_code_card]
  omega

/-- Adding the root cluster changes the count by exactly one. -/
theorem root_inclusive_count :
    (insert Finset.univ (properClusters G)).card =
      2 * partitionFunction G + (∑ i : Fin n, 2 ^ (incident G i).card) + m + 1 := by
  classical
  have hnot : (Finset.univ : Finset (Label n m)) ∉ properClusters G := by
    simp [IsProperCluster]
  rw [Finset.card_insert_of_notMem hnot, exact_cluster_count]

end SoftwiredCounting
