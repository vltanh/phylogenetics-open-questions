module

public import BlockCover.Sheets

set_option autoImplicit false

@[expose] public section

namespace BlockCover
open Finset Relation

noncomputable section
open scoped Classical
open Network
namespace Triple

variable {B X Y Z : Network} {x y z m n l : ℕ} {c : Bool} {p q r : Prop}
variable (d : Triple B x X y Y z Z) (t : Table B x y z c)
include d t

lemma upper (a : Supply X m) (b : Supply Y n) (h : Supply Z l) :
    Plan (triple B x X y Y z Z) false (Fin m × Fin n × Fin l) ∧
    Supply (triple B x X y Y z Z) (price c m n l) := by
  obtain ⟨f,s,u⟩ := a.plan
  obtain ⟨g,v,w⟩ := b.plan
  obtain ⟨k,r,o⟩ := h.plan
  constructor
  · obtain ⟨O,q,_,e⟩ := t.universal
    choose p m₀ p₀ using fun a : Fin m × Fin n × Fin l => d.build q (s a.1)
      (v a.2.1) (r a.2.2)
    refine ⟨p,m₀,?_⟩
    intro M hM
    obtain ⟨T,U,V,K,mT,mU,mV,mK,rfl⟩ := d.include_cases hM
    obtain ⟨i,hi⟩ := u _ mU
    obtain ⟨j,hj⟩ := w _ mV
    obtain ⟨l,hl⟩ := o _ mK
    exact ⟨(i,j,l),p₀ (i,j,l) _ _ _ _ mT mU mV mK false
      (e _ mT) (fun _ => hi) (fun _ => hj) (fun _ => hl)⟩
  obtain ⟨A,inst,F,card,all,left,right,hybrid,lh,rh⟩ := sheet c a.pos b.pos h.pos
  choose D q hit using t.pick
  choose p m₀ p₀ using fun i => d.build (q (F i).turn) (s (F i).i) (v (F i).j) (r (F i).k)
  refine supply_of d.binary (Nat.add_pos_left h.pos _) ⟨p,m₀,?_⟩ card
  intro M hM
  obtain ⟨T,U,V,K,mT,mU,mV,mK,rfl⟩ := d.include_cases hM
  obtain ⟨i,hi⟩ := u _ mU
  obtain ⟨j,hj⟩ := w _ mV
  obtain ⟨l,hl⟩ := o _ mK
  suffices ∃ a, Serves c x y z T (F a).turn ∧ (x ∈ T.leaves → (F a).i = i) ∧
      (y ∈ T.leaves → (F a).j = j) ∧ (z ∈ T.leaves → (F a).k = l) by
    obtain ⟨a,e,i₀,j₀,l₀⟩ := this
    exact ⟨a,p₀ a _ _ _ _ mT mU mV mK true (hit _ _ mT e) (fun m => by rwa [i₀ m])
      (fun m => by rwa [j₀ m]) (fun m => by rwa [l₀ m])⟩
  by_cases i' : x ∈ T.leaves
  · by_cases j' : y ∈ T.leaves
    · obtain ⟨a,f,g,k,e⟩ := all i j l
      exact ⟨a,by rcases e with e|e <;> simp [e,Serves,i',j'],fun _ => f,fun _ => g,fun _ => k⟩
    by_cases l' : z ∈ T.leaves
    · obtain ⟨a,f,k,e⟩ := lh i l
      exact ⟨a,by rcases e with e|e <;> simp [e,Serves,i',j',l'],fun _ => f,by simp [j'],
        fun _ => k⟩
    obtain ⟨a,f,e⟩ := left i
    exact ⟨a,by simp [e,Serves,i'],fun _ => f,by simp [j'],by simp [l']⟩
  by_cases j' : y ∈ T.leaves
  · by_cases l' : z ∈ T.leaves
    · obtain ⟨a,g,k,e⟩ := rh j l
      exact ⟨a,by rcases e with e|⟨e,rfl⟩ <;> simp [e,Serves,i',j',l'],by simp [i'],
        fun _ => g,fun _ => k⟩
    obtain ⟨a,g,e⟩ := right j
    exact ⟨a,by simp [e,Serves,j'],by simp [i'],fun _ => g,by simp [l']⟩
  have l' : z ∈ T.leaves := by
    obtain ⟨a,e⟩ := (mT.binary d.top).clean.leaves
    have p := mT.leaves e
    rw [t.labels,mem_insert,mem_insert,mem_singleton] at p
    grind
  obtain ⟨a,k,e⟩ := hybrid l
  exact ⟨a,by rcases e with e|e <;> simp [e,Serves,i',j',l'],by simp [i'],by simp [j'],
    fun _ => k⟩

end Triple
end
end BlockCover
