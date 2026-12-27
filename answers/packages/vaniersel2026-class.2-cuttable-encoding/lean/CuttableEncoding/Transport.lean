module

public import CuttableEncoding.Eligible

set_option autoImplicit false

@[expose] public section

namespace CuttableEncodingProof

open CuttableEncoding

variable {V W X : Type} {K : Graph V} {J : Graph W} {l : X ↪ V} {k : X ↪ W} {L : ℕ}
  {d : X → X → ℕ} {a b : X}

structure Data (K : Graph V) (l : X ↪ V) (d : X → X → ℕ) : Prop where
  core : CoreBinary K.Adj l
  metric : ∀ a b, Shortest K.Adj (l a) (l b) (d a b)

lemma Data.labels (p : Data K l d) (q : Data J k d) (x y : X) :
    K.Adj (l x) (l y) ↔ J.Adj (k x) (k y) := by
  have hp := (shortest_iff (G := simple K)).mp (p.metric x y)
  have hq := (shortest_iff (G := simple J)).mp (q.metric x y)
  change (simple K).Adj (l x) (l y) ↔ (simple J).Adj (k x) (k y)
  rw [← SimpleGraph.dist_eq_one_iff_adj,← SimpleGraph.dist_eq_one_iff_adj,hp.2,hq.2]

lemma marked_tip (p : Data K l d) (q : Data J k d)
    (h : Degree (fun u v => K.Adj u v ∧ Marked l v) (l a) 1) :
    Degree (fun u v => J.Adj u v ∧ Marked k v) (k a) 1 := by
  obtain ⟨s,hs,hc⟩ := h
  obtain ⟨v,rfl⟩ := Finset.card_eq_one.mp hc
  obtain ⟨ha,x,rfl⟩ := (hs v).mp (Finset.mem_singleton_self v)
  refine ⟨{k x},fun b => ?_,Finset.card_singleton _⟩
  rw [Finset.mem_singleton]
  constructor
  · rintro rfl
    exact ⟨(p.labels q _ _).mp ha,x,rfl⟩
  · rintro ⟨h,y,rfl⟩
    have eq := Finset.mem_singleton.mp ((hs (l y)).mpr ⟨(p.labels q _ _).mpr h,y,rfl⟩)
    exact congrArg k (l.injective eq)

lemma long_transfer (p : Data K l d) (q : Data J k d)
    (f : V → W) (hf : ∀ x, f (l x) = k x) {w : List V} (h : LongRun K.Adj l L w) :
    LongRun J.Adj k L (w.map f) := by
  obtain ⟨hl,hm,u,v,hp,hu,hv⟩ := h
  obtain ⟨x,rfl⟩ := hm u (List.mem_of_mem_head? hp.1.1)
  obtain ⟨y,rfl⟩ := hm v (List.mem_of_getLast? hp.1.2.1)
  refine ⟨by simpa using hl,?_,k x,k y,⟨⟨?_,?_,?_⟩,?_⟩,marked_tip p q hu,marked_tip p q hv⟩
  · intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    obtain ⟨z,rfl⟩ := hm b hb
    exact ⟨z,(hf z).symm⟩
  · simp [hp.1.1,hf]
  · simp [hp.1.2.1,hf]
  · apply (List.isChain_map _).mpr
    apply List.isChain_iff_getElem.mpr
    intro i hi
    obtain ⟨a,ha⟩ := hm w[i] (List.getElem_mem _)
    obtain ⟨b,hb⟩ := hm w[i+1] (List.getElem_mem _)
    have e := hp.1.2.2.getElem i hi
    rw [← ha,← hb] at e ⊢
    rw [hf,hf]
    exact (p.labels q _ _).mp e
  · apply hp.2.map_on
    intro r hr t ht e
    obtain ⟨i,rfl⟩ := hm r hr
    obtain ⟨j,rfl⟩ := hm t ht
    rw [hf,hf] at e
    exact congrArg l (k.injective e)

lemma lift_map (p : Data K l d) (k : X ↪ W) : ∃ f : V → W, ∀ x, f (l x) = k x := by
  classical
  obtain ⟨a,_⟩ := p.core.1
  refine ⟨fun v => if h : Marked l v then k h.choose else k a,fun x => ?_⟩
  have h : Marked l (l x) := ⟨x,rfl⟩
  simp [h]

lemma map_ends {u v : V} {w : List V} (f : V → W) (h : Ends w u v) :
    Ends (w.map f) (f u) (f v) := by
  rcases h with ⟨h,k⟩|⟨h,k⟩ <;> simp [Ends,h,k]

lemma Data.boundary (p : Data K l d) (q : Data J k d)
    (h : Endpoint K.Adj l L (l a)) : Endpoint J.Adj k L (k a) := by
  obtain ⟨f,hf⟩ := lift_map p k
  obtain ⟨w,v,h,e⟩ := h
  exact ⟨_,f v,long_transfer p q f hf h,by rw [← hf];exact map_ends f e⟩

lemma Data.retained (p : Data K l d) (q : Data J k d)
    (h : Retained K.Adj l L (l a)) : Retained J.Adj k L (k a) := by
  obtain ⟨f,hf⟩ := lift_map q l
  intro w hw hi
  apply h _ (long_transfer q p f hf hw)
  have he : Interior (w.map f) = (Interior w).map f := by
    simp [Interior]
  rw [he]
  exact List.mem_map.mpr ⟨_,hi,hf a⟩

lemma Data.eligible (p : Data K l d) (q : Data J k d)
    (h : Eligible K.Adj l L (l a) (l b) (d a b)) :
    Eligible J.Adj k L (k a) (k b) (d a b) := by
  obtain ⟨hn,ha,hb,h⟩ := h
  refine ⟨fun e => hn (congrArg l (k.injective e)),p.retained q ha,p.retained q hb,?_⟩
  rcases h with h|⟨e,h⟩
  · exact Or.inl h
  refine Or.inr ⟨e,?_⟩
  intro w hw he hl
  obtain ⟨f,hf⟩ := lift_map q l
  apply h _ (long_transfer q p f hf hw)
  · rw [← hf,← hf]
    exact map_ends f he
  simp [hl]

lemma forest_short [Fintype V] [Fintype X] (hL : 2 ≤ L) (p : Data K l d)
    (h : Eligible K.Adj l L (l a) (l b) (d a b)) :
    (forest K l L).Reachable (l a) (l b) ∧ (forest K l L).dist (l a) (l b) = d a b :=
  shortest_iff.mp (eligible_distance_in_forest K l hL p.core (p.metric _ _) h)

end CuttableEncodingProof
