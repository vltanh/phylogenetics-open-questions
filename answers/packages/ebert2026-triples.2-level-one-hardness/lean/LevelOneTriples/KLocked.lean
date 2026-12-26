module

public import LevelOneTriples.KPack

set_option autoImplicit false

@[expose] public section

namespace LevelOneTriples

open Finset Relation

variable {G : Network} {X : Finset Taxon} {u v w x y z : Vertex}

variable {C D : List Vertex} {e : Vertex × Vertex}

variable {t a b r : Vertex}

variable {k : ℕ} {R : Finset Vertex}

variable {i j o : Fin k} {f p : Bool → Fin k → Vertex} {b₀ : Bool}

variable {σ : Fin k → Vertex}

lemma Packed.under_drop (s : Packed G t o p f R σ) (hd : Reach G (σ j) (dropV i)) : j = i := by
  by_contra hn
  exact s.sep false j i hn ((s.desc false j).2.chain hd)

lemma Packed.not_mark (s : Packed G t o p f R σ) (h : Rooted G X) (b : Bool)
    (i j : Fin k) : ¬ Reach G (σ i) (markV b j) := by
  intro hm
  have hn := s.toSupports.not_opposite h (!b) i j
  rw [Bool.not_not] at hn
  exact hn ((s.path (!b) i).chain ((s.desc (!b) i).2.chain hm))

lemma Packed.not_parent (s : Packed G t o p f R σ) (h : Rooted G X)
    (hx : Arc G x (σ i)) (j : Fin k) : ¬ Reach G (σ j) x := by
  intro hm
  have e := s.under_drop (hm.chain (hx.below.chain (s.ends i)))
  subst j
  exact (h.ends hx).2.2 hm

lemma Packed.unique (s : Packed G t o p f R σ) (h : Rooted G X)
    (b : Bool) (i : Fin k) (hi : Reach G (f b i) x) (hn : ∀ j, ¬ Reach G (σ j) x) :
    branch G t (f b i) x := by
  refine ⟨s.arc b i,hi,?_⟩
  intro u tu ux
  by_contra hu
  obtain ⟨v,hv,hr,_,_,vx⟩ := (s.cov b i).merge h (s.arc b i) tu (Ne.symm hu) hi ux
  obtain ⟨j,rfl⟩ := s.full _ hv hr
  exact hn j vx

lemma Packed.lane (s : Packed G t o p f R σ) (h : Rooted G X) (b : Bool) (i : Fin k) :
    f b i = f b o :=
  (s.unique h b o ((s.path b o).chain (s.tip b o).2.1) (fun j => s.not_mark h b j o)).2.2
    _ (s.arc b i) ((s.main b i).chain (s.tip b o).2.1)

lemma Packed.route (s : Packed G t o p f R σ) (h : Rooted G X) (b : Bool) (i : Fin k) :
    Reach G (f b o) (p b i) := by
  rw [← s.lane h b i]
  exact s.path b i

lemma Packed.mark (s : Packed G t o p f R σ) (h : Rooted G X) (b : Bool) (i : Fin k) :
    branch G t (f b o) (markV b i) :=
  s.unique h b o ((s.route h b i).chain (s.tip b i).2.1) (fun j => s.not_mark h b j i)

lemma Packed.exterior (s : Packed G t o p f R σ) (h : Rooted G X)
    (b : Bool) (i : Fin k) (vx : Reach G v (markV b i)) (nv : ¬ Reach G t v) :
    Reach G v t := by
  by_contra hn
  have ta := s.arc b o
  have ax := (s.mark h b i).2.1
  have hv := h.start vx (h.finish ax (h.ends ta).2.1)
  obtain ⟨w,u,j,wu,wj,ne,ut,jv,nt,_⟩ := h.diverge (h.ends ta).1 hv nv hn
  obtain ⟨D,r,hD,ha,ht,hp,_⟩ := h.peak_step wu wj ne ut nt ta ax (jv.chain vx)
  have hr := s.cov b o D hD.valid ht ha _ .refl hD.valid r hp
  obtain ⟨ℓ,rfl⟩ := s.full _ hr (hp.retic h hD.valid)
  exact s.not_mark h b ℓ i (hD.between _ hp.1).2

lemma Packed.parents (s : Packed G t o p f R σ) (h : Rooted G X) (b : Bool) (i : Fin k) :
    ∃ u, branch G t (f b o) u ∧ Arc G u (σ i) := by
  obtain ⟨u,pu,ur⟩ := (s.desc b i).2.last (s.desc b i).1.symm
  exact ⟨u,s.unique h b o ((s.route h b i).chain pu) (s.not_parent h ur),ur⟩

lemma Packed.parent_cases (s : Packed G t o p f R σ) (h : Rooted G X)
    (he : Arc G v (σ i)) : branch G t (f false o) v ∨ branch G t (f true o) v := by
  obtain ⟨x,hx,ex⟩ := s.parents h false i
  obtain ⟨y,hy,ey⟩ := s.parents h true i
  have hne : x ≠ y := by
    rintro rfl
    exact s.toSupports.ne h false o o (hy.2.2 _ hx.1 hx.2.1)
  obtain ⟨p',q',_,e⟩ := card_eq_two.mp (s.degree i)
  have either (u : Vertex) (hu : Arc G u (σ i)) :
      (u,σ i) = p' ∨ (u,σ i) = q' := by
    rw [← mem_singleton (a := q'),← mem_insert,← e]
    exact mem_filter.mpr ⟨hu,rfl⟩
  have hx' := either _ ex
  have hy' := either _ ey
  have hv' := either _ he
  have hv : v = x ∨ v = y := by grind
  rcases hv with rfl|rfl
  · exact .inl hx
  exact .inr hy

lemma Packed.on_drop (s : Packed G t o p f R σ) (h : Rooted G X)
    (tv : Arc G t v) (vd : Reach G v (dropV i)) :
    v = f false o ∨ v = f true o := by
  by_cases hv : v = f false o
  · exact .inl hv
  have ad := (s.route h false i).chain (s.tip false i).2.2.1
  obtain ⟨r,hr,hret,_,vr,rd⟩ := (s.cov false o).merge h (s.arc false o) tv (Ne.symm hv) ad vd
  obtain ⟨j,rfl⟩ := s.full _ hr hret
  have e := s.under_drop rd
  subst j
  by_cases e' : v = σ i
  · subst v
    rcases s.parent_cases h tv with h₁|h₁ <;> exact False.elim ((h.ends h₁.1).2.2 h₁.2.1)
  obtain ⟨u,vu,ur⟩ := vr.last e'
  rcases s.parent_cases h ur with h₁|h₁
  · exact .inl (h₁.2.2 _ tv vu)
  exact .inr (h₁.2.2 _ tv vu)

end LevelOneTriples
