module
public import UniversalFive.Replace
@[expose] public noncomputable section
namespace UniversalFive
open scoped Classical
open Finset

variable {n : ℕ} {T S P Q : Profile n} {X Y Z : Finset (Fin n)} {a b x : Fin n}

def trim (T : Profile n) (X : Finset (Fin n)) : Profile n :=
  fun a b c d => a ∈ X ∧ b ∈ X ∧ c ∈ X ∧ d ∈ X ∧ T a b c d

theorem trim_eq (ht : binary T) (hs : binary S) :
    trim T X = trim S X ↔ Match T S X := by
  constructor
  · intro h a b c d ha hb hc hd q
    have z : trim T X a b c d := ⟨ha,hb,hc,hd,q⟩
    rw [h] at z
    exact z.2.2.2.2
  intro w
  have t := w.reverse ht hs
  funext i j k l
  apply propext
  constructor <;> rintro ⟨a,b,c,d,q⟩
  · exact ⟨a,b,c,d,w a b c d q⟩
  exact ⟨a,b,c,d,t a b c d q⟩

theorem trim_trim (s : X ⊆ Y) (T : Profile n) : trim (trim T Y) X = trim T X := by
  funext a b c d
  apply propext
  constructor
  · rintro ⟨i,j,k,l,_,_,_,_,q⟩
    exact ⟨i,j,k,l,q⟩
  rintro ⟨i,j,k,l,q⟩
  exact ⟨i,j,k,l,s i,s j,s k,s l,q⟩

def bag (T : Profile n) (X Y : Finset (Fin n)) :=
  (univ : Finset (Profile n)).filter fun P =>
    ∃ S, binary S ∧ trim S X = trim T X ∧ P = trim S Y

theorem in_bag :
    P ∈ bag T X Y ↔ ∃ S, binary S ∧ trim S X = trim T X ∧ P = trim S Y := by
  simp only [bag,mem_filter,mem_univ,true_and]

theorem single_bag (h : binary T) : bag T X X = {trim T X} := by
  ext P
  rw [in_bag,mem_singleton]
  constructor
  · rintro ⟨S,_,u,rfl⟩
    exact u
  exact fun e => ⟨T,h,rfl,e⟩

theorem trim_cherry (ha : a ∈ X) (hb : b ∈ X) :
    Cherry (trim T X) X a b ↔ Cherry T X a b :=
  ⟨fun c _ _ i j d => (c i j d).2.2.2.2,fun c _ _ i j d => ⟨ha,hb,i,j,c i j d⟩⟩

theorem attach (h : binary T) (_ha : a ∈ X) (hb : b ∉ X) :
    ∃ S, binary S ∧ trim S X = trim T X ∧ Cherry S (insert b X) a b := by
  obtain ⟨D,u⟩ := represent h X
  refine ⟨(double D a b).tree,(double D a b).binary_tree,?_,double_cherry D a b _⟩
  exact ((trim_eq (double D a b).binary_tree D.binary_tree).mpr
    (double_agree D a hb)).trans ((trim_eq h D.binary_tree).mpr u).symm

theorem fixed_cherry (ht : binary T) (ha : a ∈ X) (hx : x ∉ X) :
    ((bag T X (insert x X)).filter fun P => Cherry P (insert x X) a x).card = 1 := by
  obtain ⟨S,hs,eq,c⟩ := attach ht ha hx
  apply card_eq_one.mpr
  refine ⟨trim S (insert x X),?_⟩
  ext Q
  rw [mem_filter,mem_singleton,in_bag]
  have v (P : Profile n) := trim_cherry (T := P) (mem_insert_of_mem ha) (mem_insert_self x X)
  constructor
  · rintro ⟨⟨P,hp,q,rfl⟩,u⟩
    exact (trim_eq hp hs).mpr (restore hp hs ha hx ((v P).mp u) c
      ((trim_eq hp hs).mp (q.trans eq.symm)))
  rintro rfl
  exact ⟨⟨S,hs,eq,rfl⟩,(v S).mpr c⟩

theorem pull {U V : Profile n} (hs : binary U) (ht : binary V) (eq : trim U X = trim V X)
    (c : Cherry U X a b) (ha : a ∈ X) (hb : b ∈ X) : Cherry V X a b :=
  fun _ _ i j d => (trim_eq hs ht).mp eq ha hb i j (c i j d)

theorem keep_cherry (ht : binary T) (ha : a ∈ X) (hb : b ∉ X) (hx : x ∉ insert b X)
    (c : Cherry T (insert b X) a b) :
    ((bag T (insert b X) (insert x (insert b X))).filter
      fun P => Cherry P (insert x (insert b X)) a b).card =
    (bag T X (insert x X)).card := by
  let Z := insert x (insert b X)
  have sub : insert x X ⊆ Z := insert_subset_insert x (subset_insert _ _)
  have sub' : X ⊆ insert b X := subset_insert _ _
  have sub'' : X ⊆ insert x X := subset_insert _ _
  have swap : insert b (insert x X) = Z := insert_comm _ _ _
  have bn : b ∉ insert x X := by simp at hx; simp [Ne.symm hx.1,hb]
  have cv (D : Profile n) := trim_cherry (T := D)
    (show a ∈ Z from mem_insert_of_mem (mem_insert_of_mem ha))
    (mem_insert_of_mem (mem_insert_self b X))
  apply card_bij (fun P _ => trim P (insert x X))
  · intro P h
    obtain ⟨S,hs,eq,rfl⟩ := in_bag.mp (mem_filter.mp h).1
    exact in_bag.mpr ⟨S,hs,by
      simpa only [trim_trim sub'] using congrArg (fun R => trim R X) eq,
      trim_trim sub _⟩
  · intro P ip Q iq same
    obtain ⟨ph,ch⟩ := mem_filter.mp ip
    obtain ⟨qh,dh⟩ := mem_filter.mp iq
    obtain ⟨P,hp,_,rfl⟩ := in_bag.mp ph
    obtain ⟨Q,hq,_,rfl⟩ := in_bag.mp qh
    change trim (trim P Z) (insert x X) = trim (trim Q Z) (insert x X) at same
    rw [trim_trim sub,trim_trim sub] at same
    have v := (cv P).mp ch
    have w := (cv Q).mp dh
    change Cherry P Z a b at v
    change Cherry Q Z a b at w
    rw [← swap] at v w
    change trim P Z = trim Q Z
    rw [← swap]
    exact (trim_eq hp hq).mpr (restore hp hq (sub'' ha) bn v w ((trim_eq hp hq).mp same))
  · intro P ph
    obtain ⟨P,hp,eq,rfl⟩ := in_bag.mp ph
    obtain ⟨Q,hq,eq',v⟩ := attach hp (sub'' ha) bn
    rw [swap] at v
    have res : trim Q X = trim T X := by
      have e := congrArg (fun R => trim R X) eq'
      simpa only [trim_trim sub'',eq] using e
    have eqb : trim Q (insert b X) = trim T (insert b X) :=
      (trim_eq hq ht).mpr (restore hq ht ha hb (v.sub (subset_insert _ _)) c
        ((trim_eq hq ht).mp res))
    exact ⟨trim Q Z,mem_filter.mpr ⟨in_bag.mpr ⟨Q,hq,eqb,rfl⟩,(cv Q).mpr v⟩,
      (trim_trim sub _).trans eq'⟩

end UniversalFive
