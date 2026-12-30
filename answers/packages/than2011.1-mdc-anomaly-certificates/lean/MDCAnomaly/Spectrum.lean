module

public import MDCAnomaly.Defs

@[expose] public section
namespace MDCAnomaly
open MDCAnomaly.Tree

theorem leaf_count (t : Tree) (ht : valid t) : leaves t = (taxa t).card := by
  induction t with
  | leaf i => simp [taxa, leaves]
  | fork a b ih jh =>
    rw [leaves, taxa, Finset.card_union_of_disjoint ht.2.2, ih ht.1, jh ht.2.1]

private theorem atom {k m : ℕ} (hk : k ≤ m) (a : ℝ) :
    spectrum m (fun x => a * x ^ rate k) := by
  refine ⟨fun i => if k = i then a else 0, ?_⟩
  intro x
  rw [Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr (by omega))]
  · simp
  · intro b _ ne
    simp [Ne.symm ne]

private theorem constant (m : ℕ) (a : ℝ) : spectrum m (fun _ => a) := by
  simpa [rate] using atom (Nat.zero_le m) a

private theorem plus {F G : ℝ → ℝ} {m : ℕ} (hf : spectrum m F) (hg : spectrum m G) :
    spectrum m (fun x => F x + G x) := by
  obtain ⟨c, hc⟩ := hf
  obtain ⟨d, hd⟩ := hg
  exact ⟨fun i => c i + d i, fun x => by simp only [hc, hd, add_mul, Finset.sum_add_distrib]⟩

private theorem scale {F : ℝ → ℝ} {m : ℕ} (a : ℝ) (hf : spectrum m F) :
    spectrum m (fun x => a * F x) := by
  obtain ⟨c, hc⟩ := hf
  exact ⟨fun i => a * c i, fun x => by simp only [hc, Finset.mul_sum, mul_assoc]⟩

private theorem total {m k : ℕ} (F : ℕ → ℝ → ℝ)
    (h : ∀ i < k, spectrum m (F i)) :
    spectrum m (fun x => ∑ i ∈ Finset.range k, F i x) := by
  induction k with
  | zero => simpa using constant m 0
  | succ n ih =>
    simp only [Finset.sum_range_succ]
    exact plus (ih fun i hi => h i (by omega)) (h n (by omega))

private theorem spectral_fixed (m : ℕ) (t : Tree) (f : Forest) (F : ℝ → Forest → ℝ)
    (h : ∀ g : Forest, g.length ≤ f.length + 1 → spectrum m (fun x => F x g)) :
    spectrum m (fun x => fixedPair t f (F x)) := by
  induction f generalizing F with
  | nil => exact constant m 0
  | cons y ys ih =>
    simp only [fixedPair]
    refine plus (h _ (by simp)) (ih (fun x g => F x (y :: g)) ?_)
    intro g hg
    exact h _ (by simp; omega)

private theorem spectral_pair (m : ℕ) (f : Forest) (F : ℝ → Forest → ℝ)
    (h : ∀ g : Forest, g.length ≤ f.length → spectrum m (fun x => F x g)) :
    spectrum m (fun x => pairSum f (F x)) := by
  induction f generalizing F with
  | nil => exact constant m 0
  | cons y ys ih =>
    simp only [pairSum]
    refine plus (spectral_fixed _ _ _ _ h) (ih (fun x g => F x (y :: g)) ?_)
    intro g hg
    exact h _ (by simp [hg])

private theorem spectral_paths (m r : ℕ) (f : Forest) (F : ℝ → Forest → ℝ)
    (h : ∀ g : Forest, g.length ≤ f.length → spectrum m (fun x => F x g)) :
    spectrum m (fun x => paths r f (F x)) := by
  induction r generalizing f with
  | zero => exact h f le_rfl
  | succ n ih =>
    simp only [paths]
    exact spectral_pair m f (fun x g => paths n g (F x)) fun g hg =>
      ih g fun t ht => h t (ht.trans hg)

private theorem spectral_branch (m : ℕ) (u : ℝ) (f : Forest) (F : ℝ → Forest → ℝ)
    (h : ∀ g : Forest, g.length ≤ f.length → spectrum m (fun x => F x g)) :
    spectrum m (fun x => branch u f (F x)) := by
  exact total (k := f.length) (fun i x => mass f.length i u * paths i f (F x))
    fun i _ => scale _ (spectral_paths m i f F h)

theorem variable_branch (m : ℕ) (f : Forest) (F : Forest → ℝ) (h : f.length ≤ m) :
    spectrum m (fun x => branch x f F) := by
  refine total (k := f.length) (fun i x => mass f.length i x * paths i f F) ?_
  intro r _
  simp only [mul_comm _ (paths _ _ _)]
  refine scale _ ?_
  unfold mass
  simp only [div_eq_inv_mul]
  exact total (k := r+1) (fun i x =>
    (∏ j ∈ (Finset.range (r+1)).erase i, ((rate (f.length-j) : ℝ) - rate (f.length-i)))⁻¹ *
    x ^ rate (f.length-i)) fun i _ => atom (by omega) _

private theorem fixed_walk (m : ℕ) (q : ℝ → ℕ → ℝ) (s : Tree) (hs : fixed q s)
    (F : ℝ → Forest → ℝ)
    (h : ∀ g : Forest, g.length ≤ leaves s → spectrum m (fun x => F x g)) :
    spectrum m (fun x => walk (q x) s (F x)) := by
  induction s generalizing F with
  | leaf i => exact h [leaf i] le_rfl
  | fork a b ih jh =>
    have ha : fixed q a := by
      intro i hi
      exact hs i (by simp [internalMasks, hi])
    have hb : fixed q b := by
      intro i hi
      exact hs i (by simp [internalMasks, hi])
    have he := hs (mask (fork a b)) (by simp [internalMasks])
    simp only [walk, he]
    refine ih ha (fun x f => walk (q x) b fun g =>
      branch (q 0 (mask (fork a b))) (f ++ g) (F x)) ?_
    intro f hf
    refine jh hb (fun x g => branch (q 0 (mask (fork a b))) (f ++ g) (F x)) ?_
    intro g hg
    apply spectral_branch
    intro t ht
    rw [List.length_append] at ht
    exact h _ (ht.trans (Nat.add_le_add hf hg))

private theorem invariant (q : ℝ → ℕ → ℝ) (s : Tree) (hs : fixed q s)
    (x : ℝ) (F : Forest → ℝ) :
    walk (q x) s F = walk (q 0) s F := by
  induction s generalizing F with
  | leaf i => rfl
  | fork a b ih jh =>
    have ha : fixed q a := by
      intro i hi
      exact hs i (by simp [internalMasks, hi])
    have hb : fixed q b := by
      intro i hi
      exact hs i (by simp [internalMasks, hi])
    have he := hs (mask (fork a b)) (by simp [internalMasks])
    simp only [walk, he x, ih ha, jh hb]

theorem single_edge (m : ℕ) (q : ℝ → ℕ → ℝ) (s : Tree) (hs : varying m q s)
    (F : Forest → ℝ) : spectrum m (fun x => walk (q x) s F) := by
  induction s generalizing F with
  | leaf i => exact False.elim hs
  | fork a b ih jh =>
    simp only [walk]
    rw [varying] at hs
    rcases hs with ⟨he, hn, ha, hb⟩ | ⟨he, hv⟩
    · simp only [he]
      refine fixed_walk m q a ha (fun x f => walk (q x) b fun g => branch x (f ++ g) F) ?_
      intro f hf
      refine fixed_walk m q b hb (fun x g => branch x (f ++ g) F) ?_
      intro g hg
      exact variable_branch m (f ++ g) F (by rw [List.length_append]; omega)
    · simp only [he]
      rcases hv with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · simp only [invariant q b hb]
        exact ih ha (fun f => walk (q 0) b fun g => branch (q 0 (mask (fork a b))) (f ++ g) F)
      · refine fixed_walk m q a ha (fun x f =>
          walk (q x) b fun g => branch (q 0 (mask (fork a b))) (f ++ g) F) ?_
        intro f _
        exact jh hb (fun g => branch (q 0 (mask (fork a b))) (f ++ g) F)

theorem score_spectrum (m : ℕ) (q : ℝ → ℕ → ℝ) (s t : Tree) (hs : varying m q s) :
    spectrum m (fun x => expected (q x) s t - expected (q x) s s) := by
  have h (u : Tree) : spectrum m (fun x => expected (q x) s u) :=
    single_edge m q s hs (fun f => ((internalMasks u).map fun A => (extra A f : ℝ)).sum)
  simpa [sub_eq_add_neg] using plus (h t) (scale (-1) (h s))

end MDCAnomaly
