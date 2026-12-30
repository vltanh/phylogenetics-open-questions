module

public import WangNetworkSpine.Width

set_option autoImplicit false

@[expose] public section

namespace WangNetworkSpineChallenge
noncomputable section
open Finset
open scoped Classical

variable {n m k h r : ℕ} {M : Matrix n m} {P Q R C : Sites m}
  {F S U T A B : Finset (Sites m)} {x y : Fin m}

variable {N : Network n m} {a b c d v w : Fin N.size} {E : Finset (Fin N.size)}

lemma gain_on_path (p : Plain N a v) (d : x ∈ N.state v) (u : x ∉ N.state a) :
    ∃ w, Plain N a w ∧ gains N w x := by
  induction p with
  | refl => exact (u d).elim
  | @up i j p t k ih =>
    by_cases f : x ∈ N.state i
    · exact ih f
    · exact ⟨j,p.up t k,k,d,i,t,f⟩

lemma high_pair (sh : shared S) (p : P ∈ S) (g : x ∈ P) (D : Sites m) :
    ∃ Q ∈ S, x ∈ Q ∧ Q ≠ D ∧ Q ∉ residue (residue S) := by
  obtain ⟨Q,q,j⟩ := peak_above p (ne_empty_iff_nonempty.mpr ⟨x,g⟩)
  by_cases u : Q = D
  · subst D
    obtain ⟨R,r,k,l⟩ := sh Q (peak_sub q) x (j g)
    by_cases a : R ∈ peak S
    · exact ⟨R,r,l,k,fun t => (mem_sdiff.mp (residue_sub t)).2 a⟩
    have f : R ∈ residue S := mem_sdiff.mpr ⟨r,a⟩
    obtain ⟨V,v,b⟩ := peak_above f (ne_empty_iff_nonempty.mpr ⟨x,l⟩)
    exact ⟨V,residue_sub (peak_sub v),b l,fun t => (mem_sdiff.mp (peak_sub v)).2 (t.symm ▸ q),
      fun t => (mem_sdiff.mp t).2 v⟩
  · exact ⟨Q,peak_sub q,j g,u,fun t => (mem_sdiff.mp (residue_sub t)).2 q⟩

lemma last_gain (h : Realizes N M) (e : Live N C E S) (p : (peak S).Nonempty) :
    ∃ a P, P ∈ S ∧ (∃ x ∈ P, gains N a x) ∧
      ∀ Q ∈ S, ∀ y ∈ Q, ∀ v, gains N v y → v ≤ a := by
  let G := univ.filter fun v => ∃ P ∈ S, ∃ x ∈ P, gains N v x
  obtain ⟨Q,q⟩ := p
  obtain ⟨x,b⟩ := ne_empty_iff_nonempty.mp (peak_iff.mp q).2.1
  obtain ⟨v,t,_⟩ := e _ (peak_sub q)
  obtain ⟨w,_,g⟩ := gain_earlier h (mem_inter.mp (t.ge b)).1
  obtain ⟨a,l,f⟩ := G.exists_max_image id ⟨w,mem_filter.mpr
    ⟨mem_univ _,Q,peak_sub q,x,b,g⟩⟩
  obtain ⟨P,d,r⟩ := (mem_filter.mp l).2
  exact ⟨a,P,d,r,fun R i y j u t => f _ (mem_filter.mpr ⟨mem_univ _,R,i,y,j,t⟩)⟩

lemma Live.spend (h : Realizes N M) (e : Live N C E S) (sh : shared S) (p : (peak S).Nonempty) :
    ∃ u ∈ E, Live N C (E.erase u) (residue (residue S)) := by
  obtain ⟨a,P,b,⟨x,d,g⟩,l⟩ := last_gain h e p
  obtain ⟨Q,q,j,z,o⟩ := high_pair sh b d (N.state a ∩ C)
  obtain ⟨v,t,i⟩ := e _ q
  obtain ⟨u,u',c,f⟩ := arrive h t (ne_empty_iff_nonempty.mpr ⟨x,j⟩)
  obtain ⟨w,s,y⟩ := gain_earlier h (mem_inter.mp (c.ge j)).1
  have r : a < u := lt_of_le_of_ne ((gain_uniq h g y).le.trans s)
    (fun k => z (by rw [k,c]))
  have k : u ∈ retics N := f.resolve_right fun ⟨x,j,gg⟩ => r.not_ge (l _ q _ j u gg)
  refine ⟨u,i _ k u',?_⟩
  intro R eR
  have rS := residue_sub (residue_sub eR)
  obtain ⟨v,y,i⟩ := e _ rS
  refine ⟨v,y,fun w g' a' => mem_erase.mpr ⟨?_,i w g' a'⟩⟩
  rintro rfl
  have sm : Q ⊆ R := c.ge.trans ((inter_subset_inter_right (a'.mono h)).trans y.le)
  have lg : R ⊆ Q := by
    intro z m
    have u := mem_inter.mp (y.ge m)
    apply c.le
    refine mem_inter.mpr ⟨?_,u.2⟩
    by_contra i
    obtain ⟨w,p,g⟩ := gain_on_path a' u.1 i
    exact (r.trans_le (p.small h)).not_ge (l _ rS _ m w g)
  exact o ((Subset.antisymm lg sm) ▸ eR)

lemma schedule_bill (h : Realizes N M) (e : Live N C E S) (t : Schedule S r k) :
    r ≤ E.card ∧ 2*k + 3*r^2 ≤ (12*cost N + 6*E.card + 3)*r := by
  induction t generalizing C E with
  | stop => simp
  | cut p _ ih => exact ih (e.cut p)
  | pay sh p _ ih =>
    obtain ⟨u,s,j⟩ := e.spend h sh p
    obtain ⟨l,t⟩ := ih j
    have a := card_erase_add_one s
    have b := layer_cost h e sh
    refine ⟨by omega,?_⟩
    rw [←a]
    nlinarith

/-- `thm:round` Charging distinct events reduces the marker budget at every subsequent round. -/
theorem Proof.schedule_lower {n m : ℕ} (M : Matrix n m) (r k : ℕ)
    (t : Schedule (projections M univ) r k) (N : Network n m) (h : Realizes N M) :
    r ≤ cost N ∧ 2*k + 3*r^2 ≤ (18*cost N + 3)*r := by
  rw [show 18*cost N + 3 = 12*cost N + 6*(retics N).card + 3 by unfold cost retics; ring]
  refine schedule_bill (C := univ) (E := retics N) h ?_ t
  intro P p
  obtain ⟨i,d⟩ := profile_iff.mp p
  exact ⟨N.leaf i,by rw [input_state h,d],fun _ g _ => g⟩

end
end WangNetworkSpineChallenge
