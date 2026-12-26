module
public import UniversalFive.Asymptotic
@[expose] public noncomputable section
namespace UniversalFive
open scoped Classical
open Finset

variable {n : ℕ} {T : Profile n} {X Y Z : Finset (Fin n)} {r x : Fin n}

def Across (T : Profile n) (r : Fin n) (X Y : Finset (Fin n)) :=
  ∀ ⦃a b c⦄, a ∈ X → b ∈ X → c ∈ Y → a ≠ b → T a b c r

theorem split_at (h : binary T) (u : Clade T r X) (s : Y ⊆ X) (v : 1 < Y.card)
    (m : x ∈ Y) : ∃ A B, Y = A ∪ B ∧ Disjoint A B ∧ x ∈ A ∧ B.Nonempty ∧
      Across T r A B ∧ Across T r B A := by
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    obtain ⟨A,B,ca,cb,na,nb,d,e⟩ := divide h u (v.trans_le (card_le_card s))
    have sa : A ⊂ X := by
      obtain ⟨b,hb⟩ := nb
      rw [e]
      exact (ssubset_iff_of_subset subset_union_left).mpr
        ⟨b,mem_union_right _ hb,disjoint_right.mp d hb⟩
    have sb : B ⊂ X := by
      obtain ⟨a,ha⟩ := na
      rw [e]
      exact (ssubset_iff_of_subset subset_union_right).mpr
        ⟨a,mem_union_left _ ha,disjoint_left.mp d ha⟩
    by_cases f : Y ⊆ A
    · exact ih A sa ca f
    by_cases g : Y ⊆ B
    · exact ih B sb cb g
    obtain ⟨a,ay,ab⟩ := not_subset.mp g
    obtain ⟨b,by',ba⟩ := not_subset.mp f
    rw [e] at s
    have w : Y = (Y ∩ A) ∪ (Y ∩ B) := by
      rw [← inter_union_distrib_left,inter_eq_left.mpr s]
    have dj : Disjoint (Y ∩ A) (Y ∩ B) := d.mono inter_subset_right inter_subset_right
    have cross {A B : Finset (Fin n)} (c : Clade T r A) (d : Disjoint A B) :
        Across T r (Y ∩ A) (Y ∩ B) := by
      intro i j k hi hj hk ij
      obtain ⟨ky,kb⟩ := mem_inter.mp hk
      exact c.2 (mem_inter.mp hi).2 (mem_inter.mp hj).2 (disjoint_right.mp d kb) ij
        (by intro eq; subst k; exact u.1 (by rw [e]; exact s ky))
    rcases mem_union.mp (s m) with j|j
    · exact ⟨_,_,w,dj,mem_inter.mpr ⟨m,j⟩,⟨b,mem_inter.mpr
        ⟨by',(mem_union.mp (s by')).resolve_left ba⟩⟩,cross ca d,cross cb d.symm⟩
    exact ⟨_,_,w.trans (union_comm _ _),dj.symm,mem_inter.mpr ⟨m,j⟩,⟨a,mem_inter.mpr
        ⟨ay,(mem_union.mp (s ay)).resolve_right ab⟩⟩,cross cb d.symm,cross ca d⟩

def Run (T : Profile n) (r : Fin n) (R : Fin n → Fin n → Prop) (X : Finset (Fin n)) :=
  ∀ ⦃a b c⦄, a ∈ X → b ∈ X → c ∈ X → a ≠ b → R a c → R b c → T a b c r

def Cap (T : Profile n) (r : Fin n) (R : Fin n → Fin n → Prop)
    (X : Finset (Fin n)) (p : ℕ) := ∀ A ⊆ X, Run T r R A → A.card ≤ p+1

variable {p q : ℕ} {R : Fin n → Fin n → Prop}

theorem Cap.sub (c : Cap T r R X p) (s : Y ⊆ X) : Cap T r R Y p :=
  fun A u => c A (u.trans s)

theorem Cap.drop (c : Cap T r R X (p+1)) (s : Y ⊆ X) (xy : x ∈ X) (ne : x ∉ Y)
    (far : ∀ a ∈ Y, R a x) (asym : ∀ i j, R i j → ¬R j i)
    (sep : ∀ a ∈ Y, ∀ b ∈ Y, a ≠ b → T a b x r) :
    Cap T r R Y p := by
  intro A ay run
  have nr : x ∉ A := mt (@ay x) ne
  have nx : ¬ R x x := fun v => asym _ _ v v
  have h : Run T r R (insert x A) := by
    intro i j k hi hj hk ij ik jk
    simp only [mem_insert] at hi hj hk
    rcases hk with e|hk
    · subst k
      exact sep i (ay (hi.resolve_left (by rintro rfl; contradiction)))
        j (ay (hj.resolve_left (by rintro rfl; contradiction))) ij
    have ki := asym _ _ (far _ (ay hk))
    exact run (hi.resolve_left (by rintro rfl; contradiction))
      (hj.resolve_left (by rintro rfl; contradiction)) hk ij ik jk
  have le := c _ (insert_subset xy (ay.trans s)) h
  rw [card_insert_of_notMem nr] at le
  omega

theorem Cap.zero (c : Cap T r R X 0) (irr : ∀ a, ¬R a a) : X.card ≤ 1 := by
  by_contra! big
  obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp big
  have le := c {a,b} (insert_subset ha (singleton_subset_iff.mpr hb)) (by
    intro x y z hx hy hz xy xz yz
    have xx := irr x
    have yy := irr y
    simp only [mem_insert,mem_singleton] at hx hy hz
    grind)
  rw [card_pair ne] at le
  omega

theorem delannoy_pos (p q : ℕ) : 0 < delannoy p q := by
  induction p generalizing q with
  | zero => simp [delannoy]
  | succ p ih =>
    cases q with
    | zero => simp [delannoy]
    | succ q => rw [delannoy]; have := ih q; omega

theorem run_bound (ht : binary T) (nr : r ∉ X)
    (u : Cap T r (· < ·) X p) (v : Cap T r (· > ·) X q) :
    X.card ≤ delannoy p q := by
  induction p generalizing X q with
  | zero => rw [delannoy]; exact u.zero (fun a => lt_irrefl _)
  | succ p ih =>
    induction q generalizing X with
    | zero => rw [delannoy]; exact v.zero (fun a => lt_irrefl _)
    | succ q jh =>
      by_cases sm : X.card ≤ 1
      · exact sm.trans (delannoy_pos _ _)
      have pos := card_pos.mp (by omega : 0 < X.card)
      obtain ⟨x,hx,minx⟩ := exists_min_image X (fun a => a) pos
      obtain ⟨y,hy,maxy⟩ := exists_max_image X (fun a => a) pos
      have root : Clade T r (univ.erase r) := by
        refine ⟨by simp,?_⟩
        intro _ _ c _ _ hc _ cr
        exact (hc (mem_erase.mpr ⟨cr,mem_univ c⟩)).elim
      have sub : X ⊆ univ.erase r := by
        intro i hi
        exact mem_erase.mpr ⟨by rintro rfl; contradiction,mem_univ i⟩
      obtain ⟨A,B,e,d,xa,⟨z,zb⟩,ab,ba⟩ := split_at ht root sub (by omega) hx
      have asub : A ⊆ X := e ▸ subset_union_left
      have bsub : B ⊆ X := e ▸ subset_union_right
      have sz : X.card = A.card + B.card := by rw [e,card_union_of_disjoint d]
      have vb := v.drop bsub hx (disjoint_left.mp d xa)
        (fun i hi => lt_of_le_of_ne (minx _ (bsub hi))
          (by rintro rfl; exact disjoint_left.mp d xa hi))
        (fun _ _ h => not_lt_of_gt h) (fun _ i _ j => ba i j xa)
      rw [delannoy]
      rcases mem_union.mp (e ▸ hy : y ∈ A ∪ B) with ya|yb
      · have ub := u.drop bsub hy (disjoint_left.mp d ya)
          (fun i hi => lt_of_le_of_ne (maxy _ (bsub hi))
            (by rintro rfl; exact disjoint_left.mp d ya hi))
          (fun _ _ h => not_lt_of_gt h) (fun _ i _ j => ba i j ya)
        have sb := ih (mt (@bsub r) nr) ub vb
        let U := A.filter (· < z)
        let V := A.filter fun i => ¬ i < z
        have us : U ⊆ A := filter_subset _ _
        have vs : V ⊆ A := filter_subset _ _
        have uc := u.drop (us.trans asub) (bsub zb) (mt (@us z) (disjoint_right.mp d zb))
          (fun _ i => (mem_filter.mp i).2)
          (fun _ _ h => not_lt_of_gt h) (fun _ i _ j => ab (us i) (us j) zb)
        have vc := v.drop (vs.trans asub) (bsub zb) (mt (@vs z) (disjoint_right.mp d zb))
          (fun i hi => lt_of_le_of_ne (le_of_not_gt (mem_filter.mp hi).2)
            (by rintro rfl; exact disjoint_right.mp d zb (vs hi)))
          (fun _ _ h => not_lt_of_gt h) (fun _ i _ j => ab (vs i) (vs j) zb)
        have su := ih (mt (fun hr => asub (us hr)) nr) uc (v.sub (us.trans asub))
        have sv := jh (mt (fun hr => asub (vs hr)) nr) (u.sub (vs.trans asub)) vc
        have split : U.card+V.card=A.card := card_filter_add_card_filter_not _
        omega
      · have ua := u.drop asub hy (disjoint_right.mp d yb)
          (fun i hi => lt_of_le_of_ne (maxy _ (asub hi))
            (by rintro rfl; exact disjoint_right.mp d yb hi))
          (fun _ _ h => not_lt_of_gt h) (fun _ i _ j => ab i j yb)
        have sa := ih (mt (@asub r) nr) ua (v.sub asub)
        have sb := jh (mt (@bsub r) nr) (u.sub bsub) vb
        omega

end UniversalFive
