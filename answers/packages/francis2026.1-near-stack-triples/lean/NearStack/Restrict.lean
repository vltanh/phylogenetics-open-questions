module

public import NearStack.ReduceDefs
public import NearStack.Switch

@[expose] public section

namespace NearStackProof
open NearStack Relation Finset

variable {N K : Network} {D : Finset ℤ} {A B : Finset Arc} {b x y z v : ℤ}

namespace Trim

private lemma copy_switch (hN : N.Normal) (hK : K.Normal) (ha : N.Switching A)
    (P : ℤ → Prop) (same : ∀ y, P y → ∀ x, rel N.arcs x y ↔ rel K.arcs x y) :
    ∃ B, K.Switching B ∧ ∀ y, P y → ∀ x, rel A x y ↔ rel B x y := by
  obtain ⟨B,hb,he⟩ := switch_choose hK (fun x y => P y → rel A x y) (by
    intro y hy hn
    obtain ⟨p,e⟩ := predecessor hK hy hn
    by_cases h : P y
    · have a := (same y h p).mpr e
      obtain ⟨q,_,c⟩ := (switch_root hN ha (head_node a)).cases_tail.resolve_left
        (head_nonroot hN a)
      exact ⟨q,(same y h q).mp (ha.1 c),fun _ => c⟩
    exact ⟨p,e,fun k => (h k).elim⟩)
  refine ⟨B,hb,fun y h x => ⟨?_,fun e => he x y e h⟩⟩
  intro e
  have a := (same y h x).mp (ha.1 e)
  obtain ⟨q,_,c⟩ := (switch_root hK hb (head_node a)).cases_tail.resolve_left
    (head_nonroot hK a)
  exact switch_parent hN ha (he q y c h) e ▸ c

private lemma same_parents (hc : Cut N D b) (ht : Trim N K D b)
    (y : ℤ) (h : y ∉ D ∧ N.inDegree y = 2) (x : ℤ) :
    rel N.arcs x y ↔ rel K.arcs x y := by
  rw [ht.edges]
  constructor
  · intro e
    refine ⟨?_,h.1,.inl e⟩
    intro hx
    exact (by decide : (1 : ℕ) ≠ 2) ((hc.front hx h.1 e).2.1.symm.trans h.2)
  · rintro ⟨_,_,e | ⟨u,hu,_,f⟩⟩
    · exact e
    exact ((by decide : (1 : ℕ) ≠ 2) ((hc.front hu h.1 f).2.1.symm.trans h.2)).elim

private lemma same_retained (ht : Trim N K D b)
    (ha : N.Switching A) (hb : K.Switching B)
    (same : ∀ y, y ∉ D ∧ N.inDegree y = 2 → ∀ x, rel A x y ↔ rel B x y)
    (hx : x ∉ D) (hy : y ∉ D) (e : rel N.arcs x y) :
    rel A x y ↔ rel B x y := by
  by_cases h : N.inDegree y = 2
  · exact same y ⟨hy,h⟩ x
  have f := (ht.edges x y).mpr ⟨hx,hy,.inl e⟩
  exact iff_of_true (ha.2.1 (x,y) e h)
    (hb.2.1 (x,y) f ((ht.degree y hy).symm ▸ h))

private lemma expand_reach (hc : Cut N D b) (ht : Trim N K D b)
    (ha : N.Switching A) (hb : K.Switching B)
    (same : ∀ y, y ∉ D ∧ N.inDegree y = 2 → ∀ x, rel A x y ↔ rel B x y)
    (p : ReflTransGen (rel B) x y) : ReflTransGen (rel A) x y := by
  induction p with
  | refl => exact .refl
  | @tail u w _ e ih =>
    obtain ⟨hu,hw,f | ⟨r,hr,f,g⟩⟩ := (ht.edges u w).mp (hb.1 e)
    · exact ih.tail ((ht.same_retained ha hb same hu hw f).mpr e)
    have h := hc.front hr hw g
    exact (ih.tail (switch_keep ha f h.1)).tail (switch_keep ha g h.2.1)

private lemma contract_reach (hc : Cut N D b) (ht : Trim N K D b)
    (ha : N.Switching A) (hb : K.Switching B)
    (same : ∀ y, y ∉ D ∧ N.inDegree y = 2 → ∀ x, rel A x y ↔ rel B x y)
    (hx : x ∉ D) (hy : y ∉ D) (p : ReflTransGen (rel A) x y) :
    ReflTransGen (rel B) x y := by
  suffices ∀ w, ReflTransGen (rel A) x w →
      (w ∉ D → ReflTransGen (rel B) x w) ∧
      (w ∈ D → ∀ t, t ∉ D → rel A w t → ReflTransGen (rel B) x t)
    from (this y p).1 hy
  intro w pw
  induction pw with
  | refl => exact ⟨fun _ => .refl,fun h => (hx h).elim⟩
  | @tail u w _ e ih =>
    have a : rel N.arcs u w := ha.1 e
    constructor
    · intro hw
      by_cases hu : u ∈ D
      · exact ih.2 hu w hw e
      exact (ih.1 hu).tail ((ht.same_retained ha hb same hu hw a).mp e)
    · intro hw t ht' f
      have c : rel N.arcs w t := ha.1 f
      have h := hc.front hw ht' c
      have hu := h.2.2.1 u a
      have d := (ht.edges u t).mpr ⟨hu,ht',.inr ⟨w,hw,a,c⟩⟩
      exact (ih.1 hu).tail (switch_keep hb d ((ht.degree t ht').trans h.2.1))

private lemma leave (hc : Cut N D b) (ha : N.Switching A)
    (hv : v ∈ D) (hx : x ∉ D) (p : ReflTransGen (rel A) v x) :
    ∃ u, u ∉ D ∧ rel A v u ∧ ReflTransGen (rel A) u x := by
  obtain ⟨u,e,h⟩ := p.cases_head.resolve_left (by rintro rfl; contradiction)
  refine ⟨u,?_,e,h⟩
  intro hu
  apply hx
  suffices ∀ w, ReflTransGen (rel A) u w → w ∈ D ∧ ∃ r ∈ D, rel A r w
    from (this _ h).1
  intro w hw
  induction hw with
  | refl => exact ⟨hu,v,hv,e⟩
  | @tail t w _ f ih =>
    obtain ⟨ht,r,hr,g⟩ := ih
    refine ⟨?_,t,ht,f⟩
    by_contra hw
    exact (hc.front ht hw (ha.1 f)).2.2.1 r (ha.1 g) hr

private lemma keep_witness (hc : Cut N D b) (ha : N.Switching A)
    (hx : x ∉ D) (hy : y ∉ D) (p : ReflTransGen (rel A) v x)
    (q : ReflTransGen (rel A) v y) (r : ¬ ReflTransGen (rel A) v z) :
    ∃ w, w ∉ D ∧ ReflTransGen (rel A) w x ∧ ReflTransGen (rel A) w y ∧
      ¬ ReflTransGen (rel A) w z := by
  by_cases hv : v ∈ D
  · obtain ⟨u,hu,e,h⟩ := leave hc ha hv hx p
    obtain ⟨t,ht,f,k⟩ := leave hc ha hv hy q
    obtain rfl := (hc.front hv hu (ha.1 e)).2.2.2.1 t ht (ha.1 f)
    exact ⟨u,hu,h,k,fun c => r (.head e c)⟩
  exact ⟨v,hv,p,q,r⟩

end Trim

lemma trim_triples {N K : Network} {D : Finset ℤ} {b : ℤ}
    (hN : N.Normal) (hc : Cut N D b) (ht : Trim N K D b) (x y z : ℤ) :
    K.HasTriple x y z ↔ N.HasTriple x y z ∧ x ≠ b ∧ y ≠ b ∧ z ≠ b := by
  have labels (v : ℤ) : v ∈ K.leaves ↔ v ≠ b ∧ v ∈ N.leaves := by
    rw [ht.leaves,mem_erase]
  constructor
  · rintro ⟨ne₁,ne₂,ne₃,lx,ly,lz,B,v,hb,p,q,r⟩
    obtain ⟨nx,ax⟩ := (labels x).mp lx
    obtain ⟨ny,ay⟩ := (labels y).mp ly
    obtain ⟨nz,az⟩ := (labels z).mp lz
    obtain ⟨A,ha,h⟩ := Trim.copy_switch ht.normal hN hb
      (fun y => y ∉ D ∧ N.inDegree y = 2) (fun y h x => (ht.same_parents hc y h x).symm)
    have same := fun y h' x => (h y h' x).symm
    have hv : v ∉ D := by
      rcases p.cases_head with rfl | ⟨u,e,_⟩
      · exact fun h' => nx ((hc.labels _ ax).mp h')
      exact ((ht.edges v u).mp (hb.1 e)).1
    have hz : z ∉ D := fun h' => nz ((hc.labels z az).mp h')
    exact ⟨⟨ne₁,ne₂,ne₃,ax,ay,az,A,v,ha,ht.expand_reach hc ha hb same p,
      ht.expand_reach hc ha hb same q,fun t =>
        r (ht.contract_reach hc ha hb same hv hz t)⟩,nx,ny,nz⟩
  · rintro ⟨⟨ne₁,ne₂,ne₃,lx,ly,lz,A,v,ha,p,q,r⟩,nx,ny,nz⟩
    obtain ⟨B,hb,same⟩ := Trim.copy_switch hN ht.normal ha
      (fun y => y ∉ D ∧ N.inDegree y = 2) (Trim.same_parents hc ht)
    have hx : x ∉ D := fun h => nx ((hc.labels x lx).mp h)
    have hy : y ∉ D := fun h => ny ((hc.labels y ly).mp h)
    obtain ⟨w,hw,p',q',r'⟩ := Trim.keep_witness hc ha hx hy p q r
    exact ⟨ne₁,ne₂,ne₃,(labels x).mpr ⟨nx,lx⟩,(labels y).mpr ⟨ny,ly⟩,
      (labels z).mpr ⟨nz,lz⟩,B,w,hb,ht.contract_reach hc ha hb same hw hx p',
      ht.contract_reach hc ha hb same hw hy q',fun t => r' (ht.expand_reach hc ha hb same t)⟩

end NearStackProof
