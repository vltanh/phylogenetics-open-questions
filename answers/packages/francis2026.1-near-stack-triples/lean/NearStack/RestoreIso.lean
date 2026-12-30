module

public import NearStack.RestoreEdges

set_option autoImplicit false

@[expose] public section

namespace NearStackProof

open NearStack Finset Relation

open Restore

lemma restore_cherry {N M K L : Network} {a b p p' : ℤ}
    (hN : N.Normal) (hM : M.Normal) (h : Ordinary N a b p) (h' : Ordinary M a b p')
    (hk : Trim N K {p,b} b) (hl : Trim M L {p',b} b)
    (iso : K.Isomorphic L) : N.Isomorphic M := by
  obtain ⟨f,hf,fix,his⟩ := iso
  obtain ⟨kn,hp,hb⟩ := ordinary_nodes h hk
  obtain ⟨ln,hp',hb'⟩ := ordinary_nodes h' hl
  obtain ⟨f₁,h₁,k₁,e₁⟩ := extend hf hb hb'
  obtain ⟨F,hF,k₂,fp⟩ := extend h₁ hp hp'
  rw [← kn,← ln] at hF
  have fb : F b = b := (k₂ _ (mem_insert_self ..)).trans e₁
  have keep (x : ℤ) (hx : x ∈ K.nodes) : F x = f x :=
    (k₂ _ (mem_insert_of_mem hx)).trans (k₁ _ hx)
  have fresh := leaf_fixed hk fb fix keep
  have fa := fresh a h.la
  refine ⟨F,hF,fresh,?_⟩
  intro u hu v hv
  have sub : K.nodes ⊆ N.nodes := by rw [hk.nodes]; exact sdiff_subset
  have hu' := rel_iff sub hF hf keep his hu hv
  have ha := head_node h.pa
  have hp₁ := tail_node h.pa
  have hb₁ := head_node h.pb
  have ua := rel_iff sub hF hf keep his hu ha
  rw [fa] at ua
  rw [ordinary_arcs hN h hk,ordinary_arcs hM h' hl]
  simp only [hu',ua,marked hF hu hp₁ fp,marked hF hv hp₁ fp,
    Ne,marked hF hv ha fa,marked hF hv hb₁ fb]

lemma restore_fork {N M K L : Network} {a b p g r c p' g' r' c' : ℤ}
    (hN : N.Normal) (hM : M.Normal) (h : CutFork N a b p g r c) (h' : CutFork M a b p' g' r' c')
    (hk : Trim N K {p,g,r,b} b) (hl : Trim M L {p',g',r',b} b)
    (f : ℤ → ℤ) (hf : Set.BijOn f ↑K.nodes ↑L.nodes) (fix : ∀ x ∈ K.leaves, f x = x)
    (his : ∀ u ∈ K.nodes, ∀ v ∈ K.nodes, rel K.arcs u v ↔ rel L.arcs (f u) (f v))
    (hc : f c = c') : N.Isomorphic M := by
  obtain ⟨kn,hp,hg,hr,hb⟩ := fork_nodes h hk
  obtain ⟨ln,hp',hg',hr',hb'⟩ := fork_nodes h' hl
  obtain ⟨f₁,h₁,k₁,e₁⟩ := extend hf hb hb'
  obtain ⟨f₂,h₂,k₂,e₂⟩ := extend h₁ hr hr'
  obtain ⟨f₃,h₃,k₃,e₃⟩ := extend h₂ hg hg'
  obtain ⟨F,hF,k₄,fp⟩ := extend h₃ hp hp'
  rw [← kn,← ln] at hF
  have fg : F g = g' := (k₄ _ (mem_insert_self ..)).trans e₃
  have fr : F r = r' :=
    (k₄ _ (mem_insert_of_mem (mem_insert_self ..))).trans ((k₃ _ (mem_insert_self ..)).trans e₂)
  have fb : F b = b :=
    (k₄ _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self ..)))).trans
      ((k₃ _ (mem_insert_of_mem (mem_insert_self ..))).trans ((k₂ _ (mem_insert_self ..)).trans e₁))
  have keep (x : ℤ) (hx : x ∈ K.nodes) : F x = f x :=
    (k₄ _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hx)))).trans
      ((k₃ _ (mem_insert_of_mem (mem_insert_of_mem hx))).trans
        ((k₂ _ (mem_insert_of_mem hx)).trans (k₁ _ hx)))
  have fresh := leaf_fixed hk fb fix keep
  have fa := fresh a h.la
  have hc₁ := head_node h.gc
  have hc₂ : c ∈ K.nodes := by
    rw [hk.nodes,mem_sdiff]
    have ne := h.distinct
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil] at ne
    simp only [mem_insert,mem_singleton]
    grind
  have fc := (keep c hc₂).trans hc
  refine ⟨F,hF,fresh,?_⟩
  intro u hu v hv
  have sub : K.nodes ⊆ N.nodes := by rw [hk.nodes]; exact sdiff_subset
  have hu' := rel_iff sub hF hf keep his hu hv
  have ha := head_node h.pa
  have hp₁ := tail_node h.pa
  have hb₁ := head_node h.rb
  have hr₁ := tail_node h.rb
  have hg₁ := tail_node h.gc
  have ua := rel_iff sub hF hf keep his hu ha
  have uc := rel_iff sub hF hf keep his hu hc₁
  rw [fa] at ua
  rw [fc] at uc
  rw [fork_arcs hN h hk,fork_arcs hM h' hl]
  simp only [hu',ua,uc,marked hF hu hp₁ fp,marked hF hv hp₁ fp,marked hF hu hg₁ fg,
    marked hF hv hg₁ fg,marked hF hu hr₁ fr,marked hF hv hr₁ fr,Ne,
    marked hF hv ha fa,marked hF hv hc₁ fc,marked hF hv hb₁ fb]

end NearStackProof
