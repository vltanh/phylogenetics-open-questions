module

public import LevelOneTriples.KSupports

set_option autoImplicit false

@[expose] public section

namespace LevelOneTriples

open Finset Relation

variable {G : Network} {X : Finset Taxon} {u v w x y z : Vertex}

variable {C D : List Vertex} {e : Vertex × Vertex}

variable {t a b r : Vertex}

variable {k : ℕ} {R : Finset Vertex}

variable {i j o : Fin k} {f p : Bool → Fin k → Vertex} {b₀ : Bool}

lemma saturating (hr : Fin k → Vertex) (hR : (∑ v ∈ R, (G.indeg v - 1)) ≤ k)
    (hm : ∀ i, hr i ∈ R ∧ Reticulation G (hr i)) (hin : Function.Injective hr) :
    ∀ v ∈ R, Reticulation G v → (∃ i, v = hr i) ∧ G.indeg v = 2 := by
  classical
  let S := R.filter (Reticulation G)
  have he : univ.image hr ⊆ S := by
    intro v hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    exact mem_filter.mpr (hm i)
  have hc : (univ.image hr).card = k := by
    simp [card_image_of_injective _ hin]
  have hb : (∑ v ∈ S, (G.indeg v - 1)) ≤ k :=
    le_trans (sum_le_sum_of_subset (filter_subset _ _)) hR
  have bound (s : Finset Vertex) (hs : s ⊆ S) :
      s.card ≤ ∑ v ∈ s, (G.indeg v - 1) := by
    calc
      _ = ∑ _v ∈ s, 1 := by simp
      _ ≤ _ := sum_le_sum fun v hv => by
        have := (mem_filter.mp (hs hv)).2.2
        omega
  have eq := eq_of_subset_of_card_le he (by rw [hc]; exact (bound S (Subset.refl _)).trans hb)
  intro v hv hv'
  have hs : v ∈ S := mem_filter.mpr ⟨hv,hv'⟩
  obtain ⟨i,_,e⟩ := mem_image.mp (show v ∈ univ.image hr by rw [eq]; exact hs)
  refine ⟨⟨i,e.symm⟩,?_⟩
  have hm₁ := bound (S.erase v) (erase_subset _ _)
  have hm₂ := card_erase_add_one hs
  have hm₃ := sum_erase_add _ (fun v => G.indeg v - 1) hs
  rw [show S.card = k by rw [← eq,hc]] at hm₂
  have hv₂ := hv'.2
  omega

lemma Supports.not_opposite (s : Supports G t o p f) (h : Rooted G X) (b : Bool)
    (i j : Fin k) : ¬ Reach G (f b i) (markV (!b) j) :=
  (s.top b i j).blocked h (s.arc b i) ((s.path b i).chain (s.tip b i).2.1)

lemma Supports.ne (s : Supports G t o p f) (h : Rooted G X) (b : Bool)
    (i j : Fin k) : f b i ≠ f (!b) j := by
  intro e
  exact s.not_opposite h b i j (e.symm ▸ ((s.path (!b) j).chain (s.tip (!b) j).2.1))

lemma Supports.cover (s : Supports G t o p f) (h : Rooted G X) {ℓ : ℕ} (hl : LevelAtMost G ℓ) :
    ∃ R : Finset Vertex, (∑ v ∈ R, (G.indeg v - 1)) ≤ ℓ ∧
      ∀ b i, Covered G R t (f b i) := by
  have hd (b : Bool) (i : Fin k) := (s.main b i).chain (s.tip b o).2.2.1
  obtain ⟨C,hC⟩ := h.fan (s.arc false o) (s.arc true o) (s.ne h false o o)
    (hd false o) (hd true o)
  obtain ⟨R,hR,hk⟩ := hl C hC.valid
  have hl' := hR.pin h (s.arc false o) hC.root (cycle_endpoints hC.left).2
  have hr' := hR.pin h (s.arc true o) hC.root (cycle_endpoints hC.right).2
  refine ⟨R,hk,?_⟩
  rintro (_|_) i
  · exact hr'.move h (s.arc true o) (s.arc false i) (s.ne h true o i) (hd true o) (hd false i)
  exact hl'.move h (s.arc false o) (s.arc true i) (s.ne h false o i) (hd false o) (hd true i)

lemma Supports.merge (s : Supports G t o p f) (h : Rooted G X)
    (hc : ∀ b i, Covered G R t (f b i)) (b : Bool) (i : Fin k) :
    ∃ r ∈ R, Reticulation G r ∧ Descendant G r (p b i) ∧ Reach G r (dropV i) := by
  have hn : ¬ Reach G (f (!b) i) (p b i) := by
    intro hp
    have hn' := s.not_opposite h (!b) i i
    rw [Bool.not_not] at hn'
    exact hn' (hp.chain (s.tip b i).2.1)
  obtain ⟨r,hr,hret,hp,_,hd⟩ := (hc b i).via h (s.arc b i) (s.arc (!b) i) (s.ne h b i i)
    (s.path b i) hn (s.tip b i).2.2.1 ((s.path (!b) i).chain (s.tip (!b) i).2.2.1)
  exact ⟨r,hr,hret,hp,hd⟩

structure Packed (G : Network) (t : Vertex) (o : Fin k) (p f : Bool → Fin k → Vertex)
    (R : Finset Vertex) (σ : Fin k → Vertex) : Prop extends Supports G t o p f where
  cov : ∀ b i, Covered G R t (f b i)
  full : ∀ v ∈ R, Reticulation G v → ∃ i, v = σ i
  degree : ∀ i, G.indeg (σ i) = 2
  desc : ∀ b i, Descendant G (σ i) (p b i)
  ends : ∀ i, Reach G (σ i) (dropV i)

lemma Supports.pack (s : Supports G t o p f) (h : Rooted G X) (hl : LevelAtMost G k) :
    ∃ R σ, Packed G t o p f R σ := by
  obtain ⟨R,hR,hc⟩ := s.cover h hl
  choose σ hσ using s.merge h hc false
  have inj : Function.Injective σ := by
    intro i j e
    by_contra hij
    exact s.sep false i j hij ((hσ i).2.2.1.2.chain (e.symm ▸ (hσ j).2.2.2))
  have all := saturating σ hR (fun i => ⟨(hσ i).1,(hσ i).2.1⟩) inj
  refine ⟨R,σ,s,hc,fun v hv hr => (all v hv hr).1,
    fun i => (all _ (hσ i).1 (hσ i).2.1).2,?_,fun i => (hσ i).2.2.2⟩
  intro b i
  obtain ⟨r,hr,hret,hp,hd⟩ := s.merge h hc b i
  obtain ⟨j,rfl⟩ := (all r hr hret).1
  have e : j = i := by
    by_contra hn
    exact s.sep false j i hn ((hσ j).2.2.1.2.chain hd)
  exact e ▸ hp

/-- `lem:packed` -/
theorem forcing_lower (G : Network) (X O : Finset Taxon) (k ℓ : ℕ) (hk : 2 ≤ k)
    (h : Rooted G X) (hl : LevelAtMost G ℓ) (g : KForces G k O) : k ≤ ℓ := by
  let o : Fin k := ⟨0,by omega⟩
  obtain ⟨t,p,f,s⟩ := g.supports h hk o
  obtain ⟨R,hR,hc⟩ := s.cover h hl
  choose σ hσ using s.merge h hc false
  have inj : Function.Injective σ := by
    intro i j e
    by_contra hij
    exact s.sep false i j hij ((hσ i).2.2.1.2.chain (e.symm ▸ (hσ j).2.2.2))
  have sub : univ.image σ ⊆ R := by
    intro v hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    exact (hσ i).1
  calc
    k = ∑ _v ∈ univ.image σ, 1 := by simp [card_image_of_injective _ inj]
    _ ≤ ∑ v ∈ univ.image σ, (G.indeg v - 1) := by
      refine sum_le_sum ?_
      intro v hv
      obtain ⟨i,_,rfl⟩ := mem_image.mp hv
      have := (hσ i).2.1.2
      omega
    _ ≤ ∑ v ∈ R, (G.indeg v - 1) := sum_le_sum_of_subset sub
    _ ≤ ℓ := hR

end LevelOneTriples
