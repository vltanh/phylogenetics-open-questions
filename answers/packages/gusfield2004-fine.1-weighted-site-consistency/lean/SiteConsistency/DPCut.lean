module
public import SiteConsistency.DPBase
@[expose] public noncomputable section
namespace SiteConsistency.DP

theorem feasible_mono {B : Finset Span} {a b c d : Nat} {H : Finset Span}
    (member : H∈feasible B a b) (left : c≤a) (right : b≤d) : H∈feasible B c d :=
  feasible_of_subset member (Finset.Subset.refl _) (fun _ he =>
    ⟨left.trans (feasible_bounds member he).1,(feasible_bounds member he).2.trans right⟩)

theorem available_disjoint (B : Finset Span) (ok : ∀ e∈B,valid e) (a k b : Nat) :
    Disjoint (available B a k) (available B (k+1) b) := by
  rw [Finset.disjoint_left]
  intro e hL hR
  have he := Finset.mem_filter.mp hL
  have hr := Finset.mem_filter.mp hR
  have good := ok e he.1
  unfold valid at good
  omega

theorem split_disjoint {B : Finset Span} (ok : ∀ e∈B,valid e) {a k b : Nat} {L R : Finset Span}
    (left : L∈feasible B a k) (right : R∈feasible B (k+1) b) : Disjoint L R :=
  (available_disjoint B ok a k b).mono ((feasible_iff _ _ _ _).mp left).1 ((feasible_iff _ _ _ _).mp right).1

theorem union_feasible {B : Finset Span} {a k b : Nat} {L R : Finset Span}
    (ak : a≤k) (kb : k<b) (left : L∈feasible B a k) (right : R∈feasible B (k+1) b) :
    L∪R∈feasible B a b := by
  rw [feasible_iff]
  refine ⟨?_,?_⟩
  · intro e he
    rcases Finset.mem_union.mp he with he | he
    · have hb := feasible_bounds left he
      exact Finset.mem_filter.mpr ⟨feasible_subset left he,hb.1,by omega⟩
    · have hb := feasible_bounds right he
      exact Finset.mem_filter.mpr ⟨feasible_subset right he,by omega,hb.2⟩
  · intro e he f hf
    rcases Finset.mem_union.mp he with he | he <;> rcases Finset.mem_union.mp hf with hf | hf
    · exact feasible_laminar left e he f hf
    · exact Or.inl (by have hL := feasible_bounds left he; have hR := feasible_bounds right hf; omega)
    · exact Or.inr (Or.inl (by have hR := feasible_bounds right he; have hL := feasible_bounds left hf; omega))
    · exact feasible_laminar right e he f hf

theorem skip_absent {B : Finset Span} {a b : Nat} {H : Finset Span}
    (member : H∈feasible B (a+1) b) : (a,b)∉H := by
  intro he
  have bounds := feasible_bounds member he
  omega

theorem split_absent {B : Finset Span} {a k b : Nat} {L R : Finset Span}
    (ak : a≤k) (kb : k<b) (left : L∈feasible B a k) (right : R∈feasible B (k+1) b) :
    (a,b)∉L∪R := by
  intro he
  rcases Finset.mem_union.mp he with he | he
  · have bounds := feasible_bounds left he; omega
  · have bounds := feasible_bounds right he; omega

theorem anchored_le {B : Finset Span} {a k b j : Nat} {L R : Finset Span}
    (ak : a≤k) (left : L∈feasible B a k) (right : R∈feasible B (k+1) b)
    (member : (a,j)∈L∪R) : j≤k := by
  rcases Finset.mem_union.mp member with he | he
  · exact (feasible_bounds left he).2
  · have bounds := feasible_bounds right he; omega

theorem decompose (B : Finset Span) (ok : ∀ e∈B,valid e) (a b : Nat) (H : Finset Span)
    (member : H∈feasible B a b) (absent : (a,b)∉H) :
    H∈feasible B (a+1) b ∨ ∃ k∈ends B a b,∃ L R : Finset Span,
      L∈feasible B a k ∧ R∈feasible B (k+1) b ∧ H=L∪R := by
  classical
  let roots := H.filter (fun e => e.1=a)
  by_cases has : roots.Nonempty
  · let ks := roots.image Prod.snd
    have hasK : ks.Nonempty := has.image Prod.snd
    let k := ks.max' hasK
    obtain ⟨e,he,heq⟩ := Finset.mem_image.mp (Finset.max'_mem ks hasK)
    obtain ⟨heH,hea⟩ := Finset.mem_filter.mp he
    have rootH : (a,k)∈H := by
      have eq : e=(a,k) := Prod.ext hea heq
      simpa only [eq] using heH
    have rootB : (a,k)∈B := feasible_subset member rootH
    have ak : a≤k := ok _ rootB
    have kb : k<b := by
      have upper := (feasible_bounds member rootH).2
      have ne : k≠b := by intro same; exact absent (same ▸ rootH)
      omega
    have hk : k∈ends B a b := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr kb,rootB⟩
    have maximal (f : Span) (hf : f∈H) (fa : f.1=a) : f.2≤k := by
      exact Finset.le_max' ks _ (Finset.mem_image.mpr ⟨f,Finset.mem_filter.mpr ⟨hf,fa⟩,rfl⟩)
    have dichotomy (f : Span) (hf : f∈H) : f.2≤k ∨ k<f.1 :=
      cut_dichotomy a k f (feasible_bounds member hf).1 (feasible_laminar member _ rootH _ hf) (maximal f hf)
    let L := H.filter (fun f => f.2≤k)
    let R := H.filter (fun f => k<f.1)
    refine Or.inr ⟨k,hk,L,R,?_,?_,?_⟩
    · exact feasible_of_subset member (Finset.filter_subset _ _) (fun f hf =>
        ⟨(feasible_bounds member (Finset.mem_filter.mp hf).1).1,(Finset.mem_filter.mp hf).2⟩)
    · exact feasible_of_subset member (Finset.filter_subset _ _) (fun f hf =>
        ⟨by have h := (Finset.mem_filter.mp hf).2; omega,(feasible_bounds member (Finset.mem_filter.mp hf).1).2⟩)
    · ext f
      simp only [L,R,Finset.mem_union,Finset.mem_filter]
      constructor
      · intro hf
        rcases dichotomy f hf with hL | hR
        · exact Or.inl ⟨hf,hL⟩
        · exact Or.inr ⟨hf,hR⟩
      · rintro (⟨hf,_⟩|⟨hf,_⟩) <;> exact hf
  · apply Or.inl
    apply feasible_of_subset member (Finset.Subset.refl _)
    intro e he
    have heBound := feasible_bounds member he
    have ne : e.1≠a := by
      intro equal
      exact has ⟨e,Finset.mem_filter.mpr ⟨he,equal⟩⟩
    exact ⟨by omega,heBound.2⟩

end SiteConsistency.DP
