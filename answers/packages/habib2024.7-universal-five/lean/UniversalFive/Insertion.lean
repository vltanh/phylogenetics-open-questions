module
public import UniversalFive.Fibres
@[expose] public noncomputable section
namespace UniversalFive
open scoped Classical
open Finset

variable {n : ℕ} {T S : Profile n} {X Y Z : Finset (Fin n)} {a b x : Fin n}

theorem no_quartet (ht : binary T) (s : X.card ≤ 3) : trim T X = fun _ _ _ _ => False := by
  funext i j k l
  apply propext
  constructor
  · rintro ⟨a,b,c,d,q⟩
    have sub : ({i,j,k,l} : Finset (Fin n)) ⊆ X :=
      insert_subset a (insert_subset b (insert_subset c (singleton_subset_iff.mpr d)))
    have w := (card_le_card sub).trans s
    obtain ⟨ij,ik,il,jk,jl,kl⟩ := ht.dist q
    simp [ij,ik,il,jk,jl,kl] at w
  tauto

theorem tiny_bag (ht : binary T) (s : Y.card ≤ 3) : (bag T X Y).card = 1 := by
  apply card_eq_one.mpr
  refine ⟨trim T Y,?_⟩
  ext P
  rw [mem_singleton,in_bag]
  constructor
  · rintro ⟨S,hs,_,rfl⟩
    rw [no_quartet ht s,no_quartet hs s]
  exact fun e => ⟨T,ht,rfl,e⟩

theorem insert_step (ht : binary T) (ha : a ∈ X) (hb : b ∈ X) (ab : a ≠ b)
    (hx : x ∉ X) (size : 3 ≤ X.card) (c : Cherry T X a b) :
    (bag T X (insert x X)).card = (bag T (X.erase b) (insert x (X.erase b))).card + 2 := by
  let Y := insert x X
  let F := bag T X Y
  let A := F.filter fun P => Cherry P Y a b
  let B := F.filter fun P => Cherry P Y a x
  let C := F.filter fun P => Cherry P Y b x
  have ay : a ∈ Y := mem_insert_of_mem ha
  have by' : b ∈ Y := mem_insert_of_mem hb
  have xy : x ∈ Y := mem_insert_self _ _
  have la : A.card = (bag T (X.erase b) (insert x (X.erase b))).card := by
    have z := keep_cherry ht (mem_erase.mpr ⟨ab,ha⟩) (notMem_erase b X)
      (by rwa [insert_erase hb] : x ∉ insert b (X.erase b)) (by rwa [insert_erase hb])
    rwa [insert_erase hb] at z
  have lb : B.card = 1 := fixed_cherry ht ha hx
  have lc : C.card = 1 := fixed_cherry ht hb hx
  have union : F = (A ∪ B) ∪ C := by
    ext P
    simp only [A,B,C,mem_union,mem_filter]
    constructor
    · intro hp
      obtain ⟨P,t,e,rfl⟩ := in_bag.mp hp
      have w := pull ht t e.symm c ha hb
      rcases options t w hx with u|u|u
      · exact Or.inl (Or.inl ⟨hp,(trim_cherry ay by').mpr u⟩)
      · exact Or.inl (Or.inr ⟨hp,(trim_cherry ay xy).mpr u⟩)
      exact Or.inr ⟨hp,(trim_cherry by' xy).mpr u⟩
    tauto
  obtain ⟨d,hd,da,db⟩ : ∃ d ∈ X, d ≠ a ∧ d ≠ b := by
    by_contra! bad
    have s : X ⊆ ({a,b} : Finset (Fin n)) := by
      intro d hd
      simp only [mem_insert,mem_singleton]
      exact or_iff_not_imp_left.mpr (bad d hd)
    have e := card_le_card s
    rw [card_pair ab] at e
    omega
  have dy : d ∈ Y := mem_insert_of_mem hd
  have q : distinct a b x d := by unfold distinct; grind
  have dj : Disjoint A B := by
    apply disjoint_left.mpr
    intro P i j
    obtain ⟨f,u⟩ := mem_filter.mp i
    have v := (mem_filter.mp j).2
    obtain ⟨P,t,_,rfl⟩ := in_bag.mp f
    exact t.thin ((trim_cherry ay by').mp u xy dy q)
      ((trim_cherry ay xy).mp v by' dy (by unfold distinct at *; grind))
  have ek : Disjoint (A ∪ B) C := by
    apply disjoint_left.mpr
    intro P i j
    obtain ⟨f,w⟩ := mem_filter.mp j
    obtain ⟨P,t,_,rfl⟩ := in_bag.mp f
    have v := (trim_cherry by' xy).mp w ay dy (by unfold distinct at *; grind)
    rcases mem_union.mp i with a|b
    · exact t.thin v (t.left ((trim_cherry ay by').mp (mem_filter.mp a).2 xy dy q))
    exact t.thin (t.left v) (t.left ((trim_cherry ay xy).mp (mem_filter.mp b).2 by' dy
      (by unfold distinct at *; grind)))
  change F.card = _
  rw [union,card_union_of_disjoint ek,card_union_of_disjoint dj,la,lb,lc]

theorem insertion (ht : binary T) (hx : x ∉ X) (size : 2 ≤ X.card) :
    (bag T X (insert x X)).card = 2*X.card-3 := by
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    by_cases s : X.card = 2
    · rw [tiny_bag ht ((card_insert_le _ _).trans (by omega)),s]
    obtain ⟨a,ha,b,hb,ab,c⟩ := find_cherry ht (by omega : 1 < X.card)
    have w := ih _ (erase_ssubset hb) (fun k => hx (mem_erase.mp k).2)
      (by rw [card_erase_of_mem hb]; omega)
    rw [insert_step ht ha hb ab hx (by omega) c,w,card_erase_of_mem hb]
    omega

theorem fibres (sub : X ⊆ Y) (hx : x ∉ Y) (sz : 2 ≤ Y.card) :
    (bag T X (insert x Y)).card = (bag T X Y).card * (2*Y.card-3) := by
  let F := bag T X (insert x Y)
  let G := bag T X Y
  let f (P : Profile n) := trim P Y
  have yu : Y ⊆ insert x Y := subset_insert _ _
  have maps (P) (e : P ∈ F) : f P ∈ G := by
    obtain ⟨S,h,u,rfl⟩ := in_bag.mp e
    exact in_bag.mpr ⟨S,h,u,trim_trim yu S⟩
  have size (P) (e : P ∈ G) : (F.filter fun Q => f Q = P).card = 2*Y.card-3 := by
    obtain ⟨S,h,u,rfl⟩ := in_bag.mp e
    rw [← insertion h hx sz]
    congr 1
    ext Q
    rw [mem_filter,in_bag,in_bag]
    constructor
    · rintro ⟨⟨R,t,_,rfl⟩,eq⟩
      exact ⟨R,t,by simpa only [f,trim_trim yu] using eq,rfl⟩
    rintro ⟨R,t,eq,rfl⟩
    have w := congrArg (fun P => trim P X) eq
    exact ⟨⟨R,t,by simpa only [trim_trim sub,u] using w,rfl⟩,
      (trim_trim yu R).trans eq⟩
  have card := card_eq_sum_card_fiberwise (s := F) (t := G) (f := f) maps
  rw [card,sum_congr rfl size]
  simp [G]

theorem uc_step {k : ℕ} (hk : 2 ≤ k) :
    unrootedCount (k+1) = unrootedCount k * (2*k-3) := by
  rcases hk.eq_or_lt with e|w
  · subst k; simp [unrootedCount]
  unfold unrootedCount
  rw [show k+1-3 = (k-3)+1 by omega,prod_range_succ,show 2*(k-3)+3 = 2*k-3 by omega]

theorem card_extension (ht : binary T) (sub : X ⊆ Y) (sz : 2 ≤ X.card) :
    (bag T X Y).card * unrootedCount X.card = unrootedCount Y.card := by
  induction Y using Finset.strongInductionOn with
  | _ Y ih =>
    by_cases eq : Y ⊆ X
    · rw [Subset.antisymm eq sub,single_bag ht];simp
    obtain ⟨x,hx,w⟩ := not_subset.mp eq
    have s : X ⊆ Y.erase x := fun i e => mem_erase.mpr ⟨by rintro rfl; contradiction,sub e⟩
    have sk := sz.trans (card_le_card s)
    have g := ih _ (erase_ssubset hx) s
    have e := fibres (T := T) s (notMem_erase x Y) sk
    have cs := card_insert_of_notMem (notMem_erase x Y)
    rw [insert_erase hx] at e cs
    rw [e,mul_right_comm,g]
    exact (uc_step sk).symm.trans (congrArg unrootedCount cs.symm)

theorem bag_total (ht : binary T) (sz : 2 ≤ n) :
    (bag T ∅ univ).card = unrootedCount n := by
  obtain ⟨Y,sub,q⟩ := exists_subset_card_eq (show 2 ≤ (univ : Finset (Fin n)).card by simpa using sz)
  have eq : bag T ∅ univ = bag T Y univ := by
    ext P
    rw [in_bag,in_bag]
    have e (S : Profile n) (h : binary S) :
        trim S ∅ = trim T ∅ ∧ trim S Y = trim T Y := by
      rw [no_quartet h (by simp : (∅ : Finset (Fin n)).card ≤ 3),
        no_quartet ht (by simp : (∅ : Finset (Fin n)).card ≤ 3),
        no_quartet h (by omega : Y.card ≤ 3),no_quartet ht (by omega : Y.card ≤ 3)]
      trivial
    exact ⟨by rintro ⟨S,h,_,p⟩; exact ⟨S,h,(e _ h).2,p⟩,
      by rintro ⟨S,h,_,p⟩; exact ⟨S,h,(e _ h).1,p⟩⟩
  rw [eq]
  have a := card_extension ht sub q.ge
  rw [q,show unrootedCount 2 = 1 by simp [unrootedCount],mul_one,card_univ,Fintype.card_fin] at a
  exact a

end UniversalFive
