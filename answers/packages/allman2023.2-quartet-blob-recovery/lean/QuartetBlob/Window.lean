module

public import QuartetBlob.ChartDefs
public import QuartetBlob.Lift

set_option autoImplicit false

@[expose] public section

namespace QuartetBlobProof

open QuartetBlob

variable {n : ℕ}

open Finset

variable {t a b c cap k : ℕ} {P : Drawing}

lemma choose_lift (d : ℕ) (l : t ≤ 2*d+1) (r : 2*d ≤ t+1) :
    ∃ w : Switch, lift w t = d := by
  by_cases h : t / 2 = d
  · exact ⟨fun _ => false,by simp [lift,h]⟩
  exact ⟨fun _ => true,by simp [lift,show t%2=1 by omega]; omega⟩

variable [NeZero n]

lemma possible_at (t i : ℕ) (l : t ≤ 2*i+1) (r : 2*i ≤ t+1) : possible n t (pos n i) := by
  obtain ⟨w,eq⟩ := choose_lift _ l r
  exact ⟨w,by rw [eq]⟩

lemma middle_covered {x : Gap n} (ac : a ≤ c) (cb : c ≤ b) (bn : b < 2*n)
    (p : possible n a x) (q : possible n b x) :
    possible n c x ∨ (x = pos n 0 ∧ a ≤ 1 ∧ b+1 = 2*n) := by
  obtain ⟨u,hu⟩ := p
  obtain ⟨v,hv⟩ := q
  have m := lifting u a
  have z := lifting v b
  have hx := pos_values (lift u a) (show lift u a ≤ n by omega)
  have hy := pos_values (lift v b) (show lift v b ≤ n by omega)
  by_cases eq : lift u a = lift v b
  · left
    rw [←hu]
    exact possible_at _ _ (by omega) (by omega)
  by_cases acb : a=b
  · exact Or.inl ((show a=c by omega) ▸ (show possible n a x from ⟨u,hu⟩))
  have xy := congrArg Fin.val (hu.trans hv.symm)
  have f : lift u a = 0 := by omega
  right
  refine ⟨by rw [←hu,f],by omega,by omega⟩

lemma on_wall {x : Gap n} (bn : b < 2*n)
    (t : ℕ) (lo : a ≤ t) (hi : t ≤ b) (p : possible n t x)
    (r : ℕ) (rn : r < 2*n) (out : r ≤ a ∨ b ≤ r) (q : possible n r x) :
    possible n a x ∨ possible n b x := by
  rcases out with g|g
  · rcases middle_covered g lo (hi.trans_lt bn) q p with m|⟨_,_,z⟩
    · exact Or.inl m
    exact Or.inr ((show t=b by omega) ▸ p)
  rcases middle_covered hi g rn p q with m|⟨hx,z,_⟩
  · exact Or.inr m
  rw [hx]
  exact Or.inl (possible_at _ _ (by omega) (by omega))

lemma wall_iff {e : Key n} : e ∈ wall n a b ↔
    nontrivial e ∧ ∀ x, x = e.1 ∨ x = e.2 → possible n a x ∨ possible n b x := by
  classical
  simp [wall]

lemma seen {e : Key n} (h : e ∈ imageSet n P) (p : ℕ → Prop)
    (bounds : ∀ d ∈ P, p d.1 ∧ p d.2) : Visible n p e := by
  obtain ⟨w,hw⟩ := mem_imageSet.mp h
  obtain ⟨⟨d,hd,eq⟩,_⟩ := mem_imageAt.mp hw
  obtain ⟨lo,hi⟩ := bounds d hd
  subst e
  simp only [Visible,face,key,min_def,max_def]
  split_ifs <;> intro x hx <;> rcases hx with rfl|rfl
  all_goals first | exact ⟨d.1,lo,w,rfl⟩ | exact ⟨d.2,hi,w,rfl⟩

lemma common {e : Key n} (r : Region cap a b P k) (bn : b < 2*n)
    (h : e ∈ imageSet n P) (v : Visible n (fun t => t < 2*n ∧ (t ≤ a ∨ b ≤ t)) e) :
    e ∈ wall n a b := by
  have u : Visible n (fun t => a ≤ t ∧ t ≤ b) e := by
    apply seen h
    intro d hd
    obtain ⟨l,lt,m,_⟩ := (segment_bounds r).2 d hd
    exact ⟨⟨l,lt.le.trans m⟩,l.trans lt.le,m⟩
  refine wall_iff.mpr ⟨nontriv_support _ _ h,?_⟩
  intro x hx
  obtain ⟨t,⟨lo,hi⟩,p⟩ := u _ hx
  obtain ⟨z,⟨zn,out⟩,q⟩ := v _ hx
  exact on_wall bn t lo hi p z zn out q

end QuartetBlobProof
