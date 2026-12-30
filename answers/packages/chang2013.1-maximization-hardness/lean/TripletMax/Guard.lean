module

public import TripletMax.Order

@[expose] public section

namespace TripletMax

open Finset
variable {t g : Tree} {A B X V : Clade} {e : ℕ × ℕ} {z : ℕ}
variable {E : Edges} {L : List ℕ} {x y b : ℕ}

theorem forcing_split (s : z ∉ V) (a : x ∈ V) (d : y ∈ V) (neq : x ≠ y)
    (ht : On (insert z V) t) (m : OrderModel t L)
    (xz : depth t {z,x} = 0) (yz : depth t {z,y} = 0) :
    ∃ R, orderOn V R ∧ OrderModel t (z::R) := by
  have fresh (u : ℕ) (hu : u ∈ V) : z ≠ u := fun h => s (h ▸ hu)
  have base := ht.2.symm.subset
  have live := base (mem_insert_self z V)
  rw [m.2 z live x (base (mem_insert_of_mem a)) (fresh _ a)] at xz
  rw [m.2 z live y (base (mem_insert_of_mem d)) (fresh _ d)] at yz
  obtain ⟨nd,e⟩ := m.1
  rw [ht.2] at e
  cases L with
  | nil => exact False.elim (by simpa using e.symm)
  | cons h R =>
    have start : h = z := by
      by_contra bad
      rw [earlier,List.idxOf_cons_ne _ bad] at xz yz
      have ex : h = x := by
        by_contra nh
        rw [List.idxOf_cons_ne _ nh] at xz
        omega
      have ey : h ≠ y := fun f => neq (ex.symm.trans f)
      rw [List.idxOf_cons_ne _ ey] at yz
      omega
    subst h
    obtain ⟨nz,n⟩ := List.nodup_cons.mp nd
    have u := congrArg (fun U => Finset.erase U z) e
    exact ⟨R,⟨n,by simpa [nz,s] using u⟩,m⟩

theorem tag_of_edge (s : z ∉ V) (g : GraphOn V E) (h : e ∈ E) :
    Tagged (insert z V) e z := by
  obtain ⟨u,v,d⟩ := g _ h
  exact ⟨mem_insert_of_mem u,mem_insert_of_mem v,d,mem_insert_self _ _,
    fun q => s (q ▸ u),fun q => s (q ▸ v)⟩

theorem price_guard (ht : On X t) (u v : ℕ) (hu : u ∈ X) (hv : v ∈ X)
    (ne : u ≠ v) (b : ℕ) :
    linear 1 b t (pairGene X u v) ≤ bonus X.card b ∧
    (linear 1 b t (pairGene X u v) = bonus X.card b →
      depthSum t = peak X.card ∧ depth t {u,v} = 0) := by
  have bound := (depth_order ht.1).1
  rw [ht.2] at bound
  obtain ⟨a,d⟩ := pair_bound ht u v hu hv ne
  have le := Nat.mul_le_mul_left b a
  simp only [linear,one_mul,bonus]
  omega

theorem price_edge (ht : On X t) (a : Tagged X e z) (b : ℕ) :
    linear 1 b t (branchGene X e z) ≤ ordinary X.card b + b := by
  have bound := (depth_order ht.1).1
  rw [ht.2] at bound
  obtain ⟨u,d⟩ := branch_bound a ht
  have le : duplications t (branchGene X e z) ≤ X.card - 3 + 1 := by
    unfold topPair at u
    split at u <;> omega
  have h := Nat.mul_le_mul_left b le
  rw [Nat.mul_add,Nat.mul_one] at h
  simp only [linear,ordinary,one_mul]
  omega

theorem price_edges (s : z ∉ V) (g : GraphOn V E) (ht : On (insert z V) t) (b : ℕ) :
    utility 1 b t (E.map (fun e => branchGene (insert z V) e z)) ≤
      E.length * (ordinary (insert z V).card b + b) := by
  induction E with
  | nil => simp [utility]
  | cons e E ih =>
    have a := price_edge ht (tag_of_edge s g (List.mem_cons_self ..)) b
    have d := ih (fun _ f => g _ (List.mem_cons_of_mem _ f))
    simp only [utility,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul] at d ⊢
    omega

theorem profile_sum (t : Tree) (X : Clade) (E : Edges) (z x y b : ℕ) :
    utility 1 b t (guarded X E z x y b) =
      utility 1 b t (E.map (fun e => branchGene X e z)) +
      repeatCount E.length X.card b *
        (linear 1 b t (pairGene X z x) + linear 1 b t (pairGene X z y)) := by
  simp [utility,guarded,List.sum_replicate,nsmul_eq_mul,Nat.mul_add]

theorem binding {m n l a d k : ℕ} (cap : k ≤ m*n)
    (hl : l ≤ m*(ordinary n b+b)) (ha : a ≤ bonus n b) (hd : d ≤ bonus n b)
    (pass : benchmark m n b ≤ l + repeatCount m n b * (a+d) + k) :
    a = bonus n b ∧ d = bonus n b := by
  by_contra bad
  have loss : a+d+1 ≤ bonus n b + bonus n b := by omega
  have le := Nat.mul_le_mul_left (repeatCount m n b) loss
  rw [Nat.mul_add _ (a+d),Nat.mul_one] at le
  have large : k+m*b < repeatCount m n b := by
    rw [repeatCount,Nat.mul_add]; omega
  rw [Nat.mul_add] at hl
  rw [benchmark] at pass
  omega

/-- `lem:guard` Passing the threshold forces a maximum-depth order starting at the marker. -/
theorem require_order (s : z ∉ V) (a : x ∈ V) (d : y ∈ V) (neq : x ≠ y)
    (ht : On (insert z V) t) (g : GraphOn V E) (b k : ℕ)
    (cap : k ≤ E.length*(insert z V).card)
    (pass : benchmark E.length (insert z V).card b ≤
      utility 1 b t (guarded (insert z V) E z x y b) + k) :
    depthSum t = peak (insert z V).card ∧ ∃ L, orderOn V L ∧ OrderModel t (z::L) := by
  rw [profile_sum] at pass
  have guard (u : ℕ) (h : u ∈ V) := price_guard ht z u (mem_insert_self _ _)
    (mem_insert_of_mem h) (fun f => s (f ▸ h)) b
  obtain ⟨ex,ey⟩ := binding cap (price_edges s g ht b) (guard _ a).1 (guard _ d).1 pass
  obtain ⟨eq,hx⟩ := (guard _ a).2 ex
  obtain ⟨π,m⟩ := (depth_order ht.1).2 (by rw [ht.2]; exact eq)
  exact ⟨eq,forcing_split s a d neq ht m hx ((guard _ d).2 ey).2⟩

theorem first_depth (s : z ∉ V) (a : x ∈ V) (ht : On (insert z V) t)
    (m : OrderModel t (z::L)) : depth t {z,x} = 0 := by
  have base := ht.2.symm.subset
  rw [m.2 z (base (mem_insert_self _ _)) x (base (mem_insert_of_mem a))
    (fun f => s (f ▸ a))]
  simp [earlier]

theorem fixed_edge (ht : On X t) (m : OrderModel t (z::L))
    (eq : depthSum t = peak X.card) (a : Tagged X e z) (b : ℕ) :
    linear 1 b t (branchGene X e z) + (1 + earlier L e.1 e.2) = ordinary X.card b := by
  have base := ht.2.symm.subset
  obtain ⟨u,v,n,zh,xz,yz⟩ := a
  have root : lca t {z,e.1} = [] := by
    apply List.length_eq_zero_iff.mp
    change depth t {z,e.1} = 0
    rw [m.2 z (base zh) e.1 (base u) (Ne.symm xz)]
    simp [earlier]
  have spanRoot := root_mono ht.1 (by simp) (B := leaves (wedge e z))
    (by simp [wedge,leaves,pair_leaves,insert_subset_iff]) root
  have dep : depth t {e.1,e.2} = 1 + earlier L e.1 e.2 := by
    rw [m.2 _ (base u) _ (base v) n,earlier,earlier,List.idxOf_cons_ne _ (Ne.symm xz),
      List.idxOf_cons_ne _ (Ne.symm yz)]
    omega
  have zero : topPair t e = 0 := by
    have nz : lca t {e.1,e.2} ≠ [] := by
      intro bad
      rw [depth,bad,List.length_nil] at dep
      omega
    simp [topPair,nz]
  obtain ⟨du,co⟩ := branch_equal ⟨u,v,n,zh,xz,yz⟩ ht spanRoot
  rw [linear,du,zero,one_mul,add_zero,ordinary]
  omega

theorem fixed_edges (s : z ∉ V) (g : GraphOn V E) (ht : On (insert z V) t)
    (m : OrderModel t (z::L)) (eq : depthSum t = peak (insert z V).card) (b : ℕ) :
    utility 1 b t (E.map (fun e => branchGene (insert z V) e z)) + sumPosition E L =
      E.length * ordinary (insert z V).card b := by
  induction E with
  | nil => simp [utility,sumPosition]
  | cons e E ih =>
    have a := fixed_edge ht m eq (tag_of_edge s g (List.mem_cons_self ..)) b
    have d := ih (fun _ f => g _ (List.mem_cons_of_mem _ f))
    simp only [utility,sumPosition,List.map_cons,List.sum_cons,List.length_cons,
      Nat.succ_mul] at d ⊢
    omega

/-- `lem:guard` The deficit equals the sum of first endpoint positions. -/
theorem fixed_profile (s : z ∉ V) (a : x ∈ V) (d : y ∈ V) (g : GraphOn V E)
    (ht : On (insert z V) t) (m : OrderModel t (z::L))
    (eq : depthSum t = peak (insert z V).card) (b : ℕ) :
    utility 1 b t (guarded (insert z V) E z x y b) + sumPosition E L =
      benchmark E.length (insert z V).card b := by
  have guard (u : ℕ) (h : u ∈ V) :
      linear 1 b t (pairGene (insert z V) z u) = bonus (insert z V).card b := by
    obtain ⟨du,co⟩ := pair_equal ht z u (mem_insert_self _ _) (mem_insert_of_mem h)
      (fun f => s (f ▸ h)) (first_depth s h ht m)
    rw [linear,du,co,eq,one_mul,bonus]
  rw [profile_sum,guard _ a,guard _ d,benchmark]
  have h := fixed_edges s g ht m eq b
  omega

theorem guarded_profile (s : z ∉ V) (a : x ∈ V) (d : y ∈ V) (g : GraphOn V E)
    (b : ℕ) : ∀ t ∈ guarded (insert z V) E z x y b, On (insert z V) t := by
  intro t h
  simp only [guarded,List.mem_append,List.mem_map,List.mem_replicate] at h
  rcases h with ((⟨e,he,rfl⟩|⟨_,rfl⟩)|⟨_,rfl⟩)
  · exact branch_on (tag_of_edge s g he)
  · exact terminal_on _ _ (mem_insert_self _ _) (mem_insert_of_mem a) (fun f => s (f ▸ a))
  · exact terminal_on _ _ (mem_insert_self _ _) (mem_insert_of_mem d) (fun f => s (f ▸ d))

/-- `thm:cover` Minimum sum vertex cover threshold on complete gene trees. -/
theorem complete_decision (V : Clade) (E : Edges) (z x y : ℕ)
    (s : z ∉ V) (a : x ∈ V) (d : y ∈ V) (neq : x ≠ y) (g : GraphOn V E)
    (c : Goal) (hc : MainCost c) (k : ℕ) (cap : k ≤ E.length*(insert z V).card) :
    let X := insert z V
    let b := dupWeight c
    let P := guarded X E z x y b
    (∃ t, On X t ∧ benchmark E.length X.card b ≤ total c t P + debit c P + k) ↔
      EarlyCover V E k := by
  obtain ⟨ok,dc⟩ : c ≠ .RF ∧ dcWeight c = 1 := by
    rcases hc with rfl|rfl|rfl <;> decide
  dsimp only
  constructor
  · rintro ⟨t,ht,h⟩
    rw [reconciliation_identity _ _ _ ht.1 ok,dc] at h
    obtain ⟨eq,L,H,m⟩ := require_order s a d neq ht g _ k cap h
    have bound := fixed_profile s a d g ht m eq (dupWeight c)
    exact ⟨L,H,by omega⟩
  · rintro ⟨L,⟨nd,e⟩,h⟩
    have o : orderOn (insert z V) (z::L) := by
      refine ⟨List.nodup_cons.mpr ⟨?_,nd⟩,by simp [e]⟩
      exact fun f => s (e ▸ List.mem_toFinset.mpr f)
    obtain ⟨t,ht,eq,m⟩ := order_exists o (by simp)
    refine ⟨t,ht,?_⟩
    rw [reconciliation_identity _ _ _ ht.1 ok,dc]
    have bound := fixed_profile s a d g ht m eq (dupWeight c)
    omega

end TripletMax
