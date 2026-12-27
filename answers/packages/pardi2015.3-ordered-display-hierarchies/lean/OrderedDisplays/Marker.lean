module

public import OrderedDisplays.Decode
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace OrderedDisplays

namespace Network

variable {X V W : Type} {N : Net X V} {M : Net X W}
  {u w : Node X} {a b : Arc X} {p q r : Route X} {i j : Key X} {x : X} {d : ℝ}

namespace Net

lemma root_paths (h : N.Sound)
    (hs : ∃ v w d l, v ≠ w ∧ N.graph v (none,d) ∧ N.graph w (none,l)) :
    ∃ s i j p q, Realizes (N.selected s) i p ∧ Realizes (N.selected s) j q ∧
      (∀ u, ¬ (passes p u ∧ passes q u)) := by
  obtain ⟨v,w,d,l,hne,hv,hw⟩ := hs
  obtain ⟨S⟩ := h.2.2.1
  have c : Complete N.graph [(v,none,d)] [(w,none,l)] := by
    apply complete_of_clear S (.go hv .root) (.go hw .root)
    · rintro x a b ha hb
      have he := List.mem_singleton.mp ha
      have hf := List.mem_singleton.mp hb
      cases he; cases hf; exact (hne rfl).elim
    · intro x b hx
      have e := List.mem_singleton.mp hx
      cases e; exact .inl rfl
    · intro x b hx
      have e := List.mem_singleton.mp hx
      cases e; exact .inl rfl
  obtain ⟨i,j,p,q,hi,hj,hp,hq,hc⟩ := c
  obtain ⟨s,hi',hj'⟩ := realize_both h hi hj hc
  refine ⟨s,i,j,p,q,hi',hj',?_⟩
  rintro u ⟨⟨a,ha⟩,hu⟩
  obtain ⟨r,hr,ht⟩ : ∃ r, ((u,a)::r) <:+ p ∧ Path (N.selected s) (some u) ((u,a)::r) := by
    obtain ⟨l,r,he⟩ := List.append_of_mem ha
    subst p
    obtain ⟨_,hh⟩ := hi'.1.suffix (List.suffix_append l ((u,a)::r))
    exact ⟨r,List.suffix_append _ _,.go hh.entry.2.1 hh.entry.2.2⟩
  have h' := selected_suffix h ht hj'.1 hu
  have aux {t : Step X} {p : Route X} (ht : [t] <:+ p) (hr : (u,a)::r <:+ p) :
      [t] <:+ (u,a)::r := by
    rcases List.suffix_or_suffix_of_suffix ht hr with e|e
    · exact e
    · have eq := e.eq_of_length (by have hh := e.length_le; simp at hh; simp [hh])
      rw [eq]
  rcases List.suffix_or_suffix_of_suffix (aux hp hr) (aux hq h') with e|e
  · have hh := e.eq_of_length rfl
    cases hh
    exact hne rfl
  · have hh := e.eq_of_length rfl
    cases hh
    exact hne rfl

variable [Fintype X] [DecidableEq X] [Fintype V] [DecidableEq V] {R : N.Space → X → Route X}

lemma marker_identity (h : N.Sound) (hr : N.Tracks R) (k : ℝ)
    (s : N.Space) (x y : X) :
    0 < corr (N.emission k R s) x y ∧
    corrRoot (N.emission k R s) x * corrRoot (N.emission k R s) y ≤
      k^2 * corr (N.emission k R s) x y := by
  obtain ⟨S⟩ := h.2.2.1
  obtain ⟨r,hp,_,_,he⟩ := common_route h (hr s x) (hr s y)
  have eq := taxa_moment h hr k s x y hp he
  have pos : 0 < corr (N.emission k R s) x y := by
    have ha := mul_pos (attenuation_pos (length (R s x))) (attenuation_pos (length (R s y)))
    rw [← eq] at ha
    exact pos_of_mul_pos_left ha (sq_nonneg _)
  refine ⟨pos,?_⟩
  rw [reference_moment h hr,reference_moment h hr,mul_mul_mul_comm,← eq,← pow_two]
  have hz : 0 ≤ length r := by
    obtain ⟨_,h'⟩ := ((hr s x).mono (selected_graph s)).suffix hp
    exact h'.dist S (bottom_suffix r)
  have hl := attenuation_order.mpr hz
  have hu : attenuation (length r) ≤ 1 := by simpa [attenuation] using hl
  exact mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right pos.le (pow_le_one₀ (attenuation_pos _).le hu)) (sq_nonneg _)

lemma marker_max (h : N.Sound) (hr : N.Tracks R) (k : ℝ)
    (hs : ∃ v w d l, v ≠ w ∧ N.graph v (none,d) ∧ N.graph w (none,l)) :
    ∃ s x y, corrRoot (N.emission k R s) x * corrRoot (N.emission k R s) y =
      k^2 * corr (N.emission k R s) x y := by
  obtain ⟨s,i,j,p,q,hi,hj,he⟩ := root_paths h hs
  have ep := selected_unique h hi.1 (hr s i.1)
  have eq := selected_unique h hj.1 (hr s j.1)
  subst p q
  have hm := taxa_moment h hr k s i.1 j.1 (bottom_suffix _) (fun u => iff_of_false
    (by simp [passes]) (he u))
  refine ⟨s,i.1,j.1,?_⟩
  rw [reference_moment h hr,reference_moment h hr,mul_mul_mul_comm,← hm,← pow_two]
  simp [length,attenuation]

variable [Fintype W] [DecidableEq W] {T : M.Space → X → Route X}

lemma marker_le (h : N.Sound) (h' : M.Sound) (hr : N.Tracks R) (ht : M.Tracks T)
    {k l : ℝ} (hk : 0 < k) (hl : 0 < l)
    (hs : ∃ v w d m, v ≠ w ∧ N.graph v (none,d) ∧ N.graph w (none,m))
    (heard : ∀ w, N.chain.test (N.emission k R) w = M.chain.test (M.emission l T) w) :
    k ≤ l := by
  classical
  obtain ⟨s,x,y,eq⟩ := marker_max h hr k hs
  have he : ∃ t, N.emission k R s = M.emission l T t := by
    by_contra hn
    have zero (t : M.Space) : atom (N.emission k R s) (M.emission l T t) = 0 :=
      by simp [atom,show N.emission k R s ≠ M.emission l T t from fun e => hn ⟨t,e⟩]
    have hh := heard [atom (N.emission k R s)]
    rw [Chain.test_one (stationary h),Chain.test_one (stationary h')] at hh
    have hp : 0 < N.chain.mean (fun t => atom (N.emission k R s) (N.emission k R t)) := by
      refine Finset.sum_pos' (fun t _ => mul_nonneg ((stationary h).prior_pos t).le ?_)
        ⟨s,Finset.mem_univ _,?_⟩
      · dsimp only [atom]
        split <;> simp
      · simp [atom,(stationary h).prior_pos]
    rw [hh] at hp
    simp [Chain.mean,zero] at hp
  obtain ⟨t,hv⟩ := he
  rw [hv] at eq
  obtain ⟨hp,hb⟩ := marker_identity h' ht l t x y
  rw [eq] at hb
  exact (sq_le_sq₀ hk.le hl.le).mp ((mul_le_mul_iff_left₀ hp).mp hb)

theorem unknown_marker (N : Net X V) (M : Net X W) (h : N.Sound) (h' : M.Sound)
    (R : N.Space → X → Route X) (T : M.Space → X → Route X)
    (hr : N.Tracks R) (ht : M.Tracks T)
    (hs : ∃ v w d m, v ≠ w ∧ N.graph v (none,d) ∧ N.graph w (none,m))
    (hs' : ∃ v w d m, v ≠ w ∧ M.graph v (none,d) ∧ M.graph w (none,m))
    (k l : ℝ) (hk : 0 < k) (hu : k < 1) (hl : 0 < l) (hv : l < 1)
    (hw : ∀ word : List (Column X),
      word.length < 2^(∑ i, ((labels (N.tree i)).length - 1)) +
        2^(∑ i, ((labels (M.tree i)).length - 1)) →
      N.siteData k R word = M.siteData l T word) :
    k = l ∧ N.graph = M.graph ∧
    ∃ e : V ≃ W, ∀ i, N.tag i = M.tag (e i) ∧ Same (N.tree i) (M.tree (e i)) := by
  have : Nonempty N.Space := (stationary h).nonempty
  have eq := hw
  rw [← size N,← size M] at eq
  have heard := (Chain.emission_lift _ _ (N.emission k R) (M.emission l T)
    (invertible h) (invertible h')
    (fun s => (emission_probability h R hk.le hu s).2)
    (fun s => (emission_probability h' T hl.le hv s).2)).mp eq
  have hkl := le_antisymm (marker_le h h' hr ht hk hl hs heard)
    (marker_le h' h ht hr hl hk hs' fun w => (heard w).symm)
  subst l
  exact ⟨rfl,symmetric_network_sites N M h h' R T hr ht k hk hu hw⟩

end Net

end Network

end OrderedDisplays
