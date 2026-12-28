module

public import CuttableEncoding.Tree

set_option autoImplicit false

@[expose] public section

namespace CuttableEncodingProof

open CuttableEncoding

open SimpleGraph

variable {V : Type} {G : SimpleGraph V} {a b c v i j k x : V}

def Tip (G : SimpleGraph V) (a : V) : Prop :=
  ∀ i j, G.Adj a i → G.Adj a j → i = j

def Thin (G : SimpleGraph V) : Prop :=
  ∀ v i j k, G.Adj v i → G.Adj v j → G.Adj v k →
    i ≠ j → i ≠ k → j ≠ k → Degree G.Adj v 3

structure Fork (G : SimpleGraph V) (v a b c : V) : Prop where
  ra : G.Reachable v a
  rb : G.Reachable v b
  rc : G.Reachable v c
  va : v ≠ a
  vb : v ≠ b
  vc : v ≠ c
  ab : G.dist a b = G.dist v a + G.dist v b
  ac : G.dist a c = G.dist v a + G.dist v c
  bc : G.dist b c = G.dist v b + G.dist v c

lemma Fork.swap (m : Fork G v a b c) : Fork G v b a c :=
  ⟨m.rb,m.ra,m.rc,m.vb,m.va,m.vc,by rw [dist_comm,m.ab,add_comm],m.bc,m.ac⟩

lemma Fork.turn (m : Fork G v a b c) : Fork G v b c a :=
  ⟨m.rb,m.rc,m.ra,m.vb,m.vc,m.va,m.bc,by rw [dist_comm,m.ab,add_comm],
   by rw [dist_comm,m.ac,add_comm]⟩

lemma Fork.ne (m : Fork G v a b c) : a ≠ b := by
  intro h
  have he := m.ab
  rw [h,dist_self] at he
  have := m.rb.pos_dist_of_ne m.vb
  omega

lemma dir_ne (ha : Toward G v a i) (hb : Toward G v b j)
    (h : G.dist a b = G.dist v a + G.dist v b) : i ≠ j := by
  rintro rfl
  exact (same_dir_shorter ha hb).ne h

lemma Fork.degree (m : Fork G v a b c) (small : Thin G) : Degree G.Adj v 3 := by
  obtain ⟨i,hi⟩ := exists_toward m.ra m.va
  obtain ⟨j,hj⟩ := exists_toward m.rb m.vb
  obtain ⟨k,hk⟩ := exists_toward m.rc m.vc
  exact small v i j k hi.1 hj.1 hk.1 (dir_ne hi hj m.ab) (dir_ne hi hk m.ac)
    (dir_ne hj hk m.bc)

lemma Fork.hit (m : Fork G v a b c) (small : Thin G) (hx : G.Reachable v x) (hne : v ≠ x) :
    G.dist x a < G.dist v x + G.dist v a ∨
    G.dist x b < G.dist v x + G.dist v b ∨
    G.dist x c < G.dist v x + G.dist v c := by
  classical
  obtain ⟨i,hi⟩ := exists_toward m.ra m.va
  obtain ⟨j,hj⟩ := exists_toward m.rb m.vb
  obtain ⟨k,hk⟩ := exists_toward m.rc m.vc
  obtain ⟨u,hu⟩ := exists_toward hx hne
  obtain ⟨s,hs,he⟩ := m.degree small
  have sub : ({i,j,k} : Finset V) ⊆ s := by
    simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff,hs]
    exact ⟨hi.1,hj.1,hk.1⟩
  have heq := Finset.eq_of_subset_of_card_le sub (by
    rw [he];simp [dir_ne hi hj m.ab,dir_ne hi hk m.ac,dir_ne hj hk m.bc])
  have h : u ∈ ({i,j,k} : Finset V) := heq.symm ▸ (hs u).mpr hu.1
  simp only [Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl
  · exact Or.inl (same_dir_shorter hu hi)
  · exact Or.inr (Or.inl (same_dir_shorter hu hj))
  · exact Or.inr (Or.inr (same_dir_shorter hu hk))

lemma fork_other (acy : G.IsAcyclic)
    (ra : G.Reachable v a) (rb : G.Reachable v b) (rx : G.Reachable v x)
    (va : v ≠ a) (vb : v ≠ b)
    (hab : G.dist a b = G.dist v a + G.dist v b)
    (hax : G.dist a x ≠ G.dist v a + G.dist v x) :
    G.dist b x = G.dist v b + G.dist v x := by
  have vx : v ≠ x := by rintro rfl; simp [dist_comm (G := G) (u := a)] at hax
  obtain ⟨i,hi⟩ := exists_toward ra va
  obtain ⟨j,hj⟩ := exists_toward rb vb
  obtain ⟨k,hk⟩ := exists_toward rx vx
  have e : i = k := by_contradiction fun hn => hax (different_dirs acy hi hk hn)
  exact different_dirs acy hj hk (by rw [← e]; exact (dir_ne hi hj hab).symm)

lemma median_exists [Fintype V] (acy : G.IsAcyclic)
    (la : Tip G a) (lb : Tip G b) (lc : Tip G c)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (rab : G.Reachable a b) (rac : G.Reachable a c) :
    ∃ v, Fork G v a b c := by
  classical
  let S := Finset.univ.filter (fun v => G.Reachable v a)
  have ha : a ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,.refl _⟩
  obtain ⟨v,hv,hmin⟩ := Finset.exists_min_image S
    (fun v => G.dist v a + G.dist v b + G.dist v c) ⟨a,ha⟩
  have ra := (Finset.mem_filter.mp hv).2
  have rb := ra.trans rab
  have rc := ra.trans rac
  have unique (i : V) (h : G.Adj v i) :
      ¬ ((G.dist v a = G.dist i a + 1 ∧ G.dist v b = G.dist i b + 1) ∨
        (G.dist v a = G.dist i a + 1 ∧ G.dist v c = G.dist i c + 1) ∨
        (G.dist v b = G.dist i b + 1 ∧ G.dist v c = G.dist i c + 1)) := by
    have hle := hmin i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.reachable.symm.trans ra⟩)
    have pa := h.reachable.symm.dist_triangle_left a
    have pb := h.reachable.symm.dist_triangle_left b
    have pc := h.reachable.symm.dist_triangle_left c
    have he := dist_eq_one_iff_adj.mpr h.symm
    omega
  have va : v ≠ a := by
    rintro rfl
    obtain ⟨i,hi⟩ := exists_toward rb ab
    obtain ⟨j,hj⟩ := exists_toward rc ac
    have e := la i j hi.1 hj.1
    exact unique i hi.1 (Or.inr (Or.inr ⟨hi.2.2,e ▸ hj.2.2⟩))
  have vb : v ≠ b := by
    rintro rfl
    obtain ⟨i,hi⟩ := exists_toward ra ab.symm
    obtain ⟨j,hj⟩ := exists_toward rc bc
    have e := lb i j hi.1 hj.1
    exact unique i hi.1 (Or.inr (Or.inl ⟨hi.2.2,e ▸ hj.2.2⟩))
  have vc : v ≠ c := by
    rintro rfl
    obtain ⟨i,hi⟩ := exists_toward ra ac.symm
    obtain ⟨j,hj⟩ := exists_toward rb bc.symm
    have e := lc i j hi.1 hj.1
    exact unique i hi.1 (Or.inl ⟨hi.2.2,e ▸ hj.2.2⟩)
  obtain ⟨i,hi⟩ := exists_toward ra va
  obtain ⟨j,hj⟩ := exists_toward rb vb
  obtain ⟨k,hk⟩ := exists_toward rc vc
  refine ⟨v,ra,rb,rc,va,vb,vc,different_dirs acy hi hj ?_,different_dirs acy hi hk ?_,
    different_dirs acy hj hk ?_⟩
  · rintro rfl
    exact unique i hi.1 (Or.inl ⟨hi.2.2,hj.2.2⟩)
  · rintro rfl
    exact unique i hi.1 (Or.inr (Or.inl ⟨hi.2.2,hk.2.2⟩))
  · rintro rfl
    exact unique j hj.1 (Or.inr (Or.inr ⟨hj.2.2,hk.2.2⟩))

end CuttableEncodingProof
