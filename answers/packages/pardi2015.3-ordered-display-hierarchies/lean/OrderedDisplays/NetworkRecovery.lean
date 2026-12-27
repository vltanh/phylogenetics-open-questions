module

public import OrderedDisplays.Cylinder

@[expose] public section

noncomputable section

namespace OrderedDisplays

namespace Network

variable {X V W : Type} {N : Net X V} {M : Net X W}
  {u w : Node X} {a b : Arc X} {p q r : Route X} {i j : Key X} {x : X} {d : ℝ}

namespace Net

lemma tag_match (eg : N.graph = M.graph) :
    ∀ v, ∃ w, N.tag v = M.tag w := by
  intro v
  obtain ⟨a,ha⟩ := labels_nonempty (N.tree v)
  have h : N.graph (N.tag v) a := ⟨v,rfl,ha⟩
  rw [eg] at h
  obtain ⟨w,hw,_⟩ := h
  exact ⟨w,hw.symm⟩

lemma matching (h : N.Sound) (h' : M.Sound) (eg : N.graph = M.graph) :
    ∃ e : V ≃ W, ∀ v, N.tag v = M.tag (e v) := by
  choose f hf using tag_match eg
  choose g hg using tag_match eg.symm
  exact ⟨⟨f,g,fun v => h.1 ((hg _).symm.trans (hf _).symm),
    fun w => h'.1 ((hf _).symm.trans (hg _).symm)⟩,hf⟩

lemma descendant (h : N.Sound) (v : V) :
    ∃ x q, Segment N.graph x q (some (N.tag v)) := by
  obtain ⟨a,ha⟩ := labels_nonempty (N.tree v)
  obtain ⟨S⟩ := h.2.2.1
  have hg := (graph_at h v).mpr ha
  obtain ⟨p,hp⟩ := S.rooted hg
  obtain ⟨i,r,hr,⟨q,rfl⟩,_⟩ := extend_longest S (.go hg hp)
  exact ⟨i.1,q,_,.go hg hp,hr.1⟩

variable [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

lemma recover_vertex (h : N.Sound) (h' : M.Sound) (eg : N.graph = M.graph)
    (v : V) (w : W) (e : N.tag v = M.tag w)
    (hm : ∀ f, N.single f = M.single f)
    (hj : ∀ k : ℕ, k = 3 ∨ k = 6 → ∀ f g, N.lagged k f g = M.lagged k f g) :
    Same (N.tree v) (M.tree w) := by
  classical
  obtain ⟨x,q,hq⟩ := descendant h v
  have hq' := hq
  rw [eg,e] at hq'
  have lab (a : Arc X) : a ∈ labels (N.tree v) ↔ a ∈ labels (M.tree w) := by
    rw [← graph_at h v,← graph_at h' w,eg,e]
  apply two_lags _ _ (h.2.1 v) (h'.2.1 w) 3 ⟨1,rfl⟩ (.inl (by decide))
  · intro a
    by_cases ha : a ∈ labels (N.tree v)
    · have m := extract_single h v hq ha
      rw [hm,hm,eg,e,extract_single h' w hq' ((lab a).mp ha)] at m
      exact mul_right_cancel₀ (single_positive h' hq').ne' m.symm
    · rw [marginal_zero ha,marginal_zero ((lab a).not.mp ha)]
  · intro k hk a b _
    by_cases ha : a ∈ labels (N.tree v)
    · by_cases hb : b ∈ labels (N.tree v)
      · have m := extract_pair h v hq ha hb k
        rw [hj k hk,hj k hk,eg,e,extract_pair h' w hq' ((lab a).mp ha)
          ((lab b).mp hb)] at m
        exact mul_right_cancel₀ (lagged_positive h' hq' k hk).ne' m.symm
      · rw [joint_zero_R hb,joint_zero_R ((lab b).not.mp hb)]
    · rw [joint_zero_L ha,joint_zero_L ((lab a).not.mp ha)]

/-- Rooted weighted displays determine the skeleton and every incoming decision tree. -/
theorem ordered_network (N : Net X V) (M : Net X W) (h : N.Sound) (h' : M.Sound)
    (hm : ∀ f, N.single f = M.single f)
    (hj : ∀ k : ℕ, k = 3 ∨ k = 6 → ∀ f g, N.lagged k f g = M.lagged k f g) :
    N.graph = M.graph ∧
    ∃ e : V ≃ W, ∀ v, N.tag v = M.tag (e v) ∧ Same (N.tree v) (M.tree (e v)) := by
  have eg := graph_eq h h' hm
  obtain ⟨e,he⟩ := matching h h' eg
  exact ⟨eg,e,fun v => ⟨he v,recover_vertex h h' eg v (e v) (he v) hm hj⟩⟩

/-- Ordered sites suffice when a shared rule reads the display from an emission vector. -/
theorem network_sites {A : Type} [Fintype A] (N : Net X V) (M : Net X W)
    (h : N.Sound) (h' : M.Sound) (u : N.Space → A → ℝ) (v : M.Space → A → ℝ)
    (hu : ∀ s, Distribution (u s)) (hv : ∀ s, Distribution (v s))
    (decode : (A → ℝ) → Display X)
    (du : ∀ s, decode (u s) = N.view s) (dv : ∀ s, decode (v s) = M.view s)
    (hw : ∀ word : List A,
      word.length < 2^(∑ i, ((labels (N.tree i)).length - 1)) +
        2^(∑ i, ((labels (M.tree i)).length - 1)) →
      N.chain.law u word = M.chain.law v word) :
    N.graph = M.graph ∧
    ∃ e : V ≃ W, ∀ i, N.tag i = M.tag (e i) ∧ Same (N.tree i) (M.tree (e i)) := by
  have hs := stationary h
  have ht := stationary h'
  have : Nonempty N.Space := hs.nonempty
  rw [← size N,← size M] at hw
  have tests := (Chain.emission_lift _ _ u v (invertible h) (invertible h')
    (fun s => (hu s).2) (fun s => (hv s).2)).mp hw
  apply ordered_network N M h h'
  · intro f
    have eq := tests [fun e => f (decode e)]
    rw [Chain.test_one hs,Chain.test_one ht] at eq
    simpa only [du,dv,single] using eq
  · intro k hk f g
    obtain ⟨l,rfl⟩ : ∃ l, k = l+1 := ⟨k-1,by omega⟩
    have eq := tests ((fun e => f (decode e)) :: (List.replicate l 1 ++ [fun e => g (decode e)]))
    rw [Chain.test_pair hs,Chain.test_pair ht] at eq
    simpa only [du,dv,lagged] using eq

end Net

end Network

end OrderedDisplays
