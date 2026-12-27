module
public import GridSampling.Capacity

/-! The first Ala match bounds displacement and excludes Trp matches. -/
@[expose] public noncomputable section
namespace GridSampling
open Letter

theorem first_pair {c : Col} {z : Alignment} (h : c ∈ z) :
    ∃ l r, z = l ++ c::r ∧ c ∉ l := by
  induction z with
  | nil => simp at h
  | cons a z ih =>
    by_cases e : c = a
    · exact ⟨[],z,by simp [e]⟩
    obtain ⟨l,r,rfl,hn⟩ := ih (by simpa [e] using h)
    exact ⟨a::l,r,by simp [hn,e]⟩

theorem locate_A {u v s t : List Letter} {n : ℕ} (hu : A ∉ u) (hv : A ∉ v)
    (h : s ++ A::t = u ++ List.replicate n A ++ v) :
    ∃ i k, s = u ++ List.replicate i A ∧ t = List.replicate k A ++ v ∧ i+1+k=n := by
  rw [List.append_assoc] at h
  have lead : ∃ q, s = u ++ q ∧ List.replicate n A ++ v = q ++ A::t := by
    rcases List.append_eq_append_iff.mp h with ⟨_ | ⟨a,b⟩, he, hf⟩ | ex
    · exact ⟨[],by simpa using he.symm,by simpa using hf.symm⟩
    · simp at hf
      exact (hu (by simp [he,←hf.1])).elim
    exact ex
  obtain ⟨q,hs,hq⟩ := lead
  have trail : ∃ r, t = r ++ v ∧ q ++ A::r = List.replicate n A := by
    rcases List.append_eq_append_iff.mp hq with ⟨p,_,hp⟩ | ⟨_ | ⟨a,b⟩, he,hf⟩
    · exact (hv (by simp [hp])).elim
    · exact (hv (by rw [←List.nil_append v,←hf]; simp)).elim
    simp at hf
    exact ⟨b,hf.2,by rw [he,hf.1]⟩
  obtain ⟨r,ht,hr⟩ := trail
  obtain ⟨hl,h1,h2⟩ := List.append_eq_replicate_iff.mp hr
  rw [List.length_cons,List.replicate_succ] at h2
  exact ⟨q.length,r.length,by rw [hs]; exact congrArg _ h1,
    by rw [ht]; exact congrArg (· ++ v) (List.cons.inj h2).2,by simp at hl; omega⟩

theorem offset_bound {z : Alignment} {u v : List Letter} {j : ℕ} (hu : Guard u) (hv : Guard v)
    (hl : Ls z = u ++ pamWord j true ++ v) (hr : Rs z = u ++ pamWord j false ++ v)
    (ha : pair A A ∈ z) :
    hits z B B = 0 ∧ hits z A A ≤ 4*j + (z.length - (Ls z).length) := by
  obtain ⟨l,r,rfl,hn⟩ := first_pair ha
  have cua := (guard_AB hu).1
  have cvb := (guard_AB hv).2
  have cub := (guard_AB hu).2
  have cva := (guard_AB hv).1
  have ua := List.count_eq_zero.mp cua
  have va := List.count_eq_zero.mp cva
  rw [left_app,show Ls (pair A A::r) = A::Ls r by simp [Ls,pair]] at hl
  rw [right_app,show Rs (pair A A::r) = A::Rs r by simp [Rs,pair]] at hr
  obtain ⟨i,k,hl1,hl2,hik⟩ := locate_A (n:=5*j) ua
    (v:=List.replicate j B ++ v) (by simp [va]) (by simpa [pamWord] using hl)
  obtain ⟨a,b,hr1,hr2,_⟩ := locate_A (n:=5*j) (u:=u ++ List.replicate j B)
    (by simp [ua]) va (by simpa [pamWord] using hr)
  have pl := caps l
  have pr := caps r
  rw [hl1] at pl
  rw [hl2,hr2] at pr
  simp [List.count_replicate,cub,cva,cvb] at pl pr
  have ll : (Rs l).length ≤ l.length := List.length_filterMap_le _ _
  have rr : (Ls r).length ≤ r.length := List.length_filterMap_le _ _
  rw [hr1] at ll
  simp only [List.length_append,List.length_replicate] at ll
  have zero : hits l A A = 0 := List.count_eq_zero.mpr hn
  rw [show hits (l++pair A A::r) B B = hits l B B + hits r B B by simp [hits,pair],
      show hits (l++pair A A::r) A A = hits l A A + (hits r A A+1) by simp [hits,pair]]
  rw [left_app,show Ls (pair A A::r) = A::Ls r by simp [Ls,pair], hl1]
  simp only [List.length_append,List.length_cons,List.length_replicate]
  omega

theorem pam_upper_raw {z : Alignment} {u v : List Letter} {j : ℕ} (hu : Guard u) (hv : Guard v)
    (hl : Ls z = u ++ pamWord j true ++ v) (hr : Rs z = u ++ pamWord j false ++ v) :
    raw true z ≤ base true u + base true v + 44*j + 6*min j (z.length - (Ls z).length) := by
  have hp := caps z
  have hc := raw_cap true z
  rw [hl,hr] at hp hc
  obtain ⟨ua,ub⟩ := guard_AB hu
  obtain ⟨va,vb⟩ := guard_AB hv
  simp [pamWord,ua,ub,va,vb,List.count_replicate] at hp
  have ob : ∀ w : ℕ, base true (List.replicate w A) = 0 ∧ base true (List.replicate w B) = 0 := by
    intro w
    simp [base,credit]
  simp [bonus,pamWord,(ob _).1,(ob _).2] at hc
  by_cases h : pair A A ∈ z
  · have off := offset_bound hu hv hl hr h
    omega
  have zero : hits z A A = 0 := List.count_eq_zero.mpr h
  omega

theorem pam_upper {z : Alignment} {u v : List Letter} {j : ℕ} (hu : Guard u) (hv : Guard v)
    (hl : Ls z = u ++ pamWord j true ++ v) (hr : Rs z = u ++ pamWord j false ++ v)
    (good : (none,none) ∉ z) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    net true x y z false false ≤ (base true u:ℝ) + base true v +
      max (44*(j:ℝ)) (50*(j:ℝ)-2*j*x-2*y) := by
  let g := z.length - (Ls z).length
  have rawB : (raw true z:ℝ) ≤ (base true u:ℝ) + base true v + 44*j + 6*(min j g:ℕ) :=
    by exact_mod_cast pam_upper_raw hu hv hl hr
  have hm := le_max_left (44*(j:ℝ)) (50*(j:ℝ)-2*j*x-2*y)
  have hm' := le_max_right (44*(j:ℝ)) (50*(j:ℝ)-2*j*x-2*y)
  by_cases h : (Ls z).length < z.length
  · have same : (Ls z).length = (Rs z).length := by
      rw [hl,hr]
      simp [pamWord]; omega
    have fee : 2*(g:ℝ)*x + 2*y ≤ gapScore x y .aligned z := fee_lower z x y hy good same h
    change (raw true z:ℝ) - gapScore x y .aligned z ≤ _
    rcases le_total j g with h'|h'
    · rw [min_eq_left h'] at rawB
      have : (j:ℝ) ≤ g := by exact_mod_cast h'
      nlinarith
    rw [min_eq_right h'] at rawB
    have : (g:ℝ) ≤ j := by exact_mod_cast h'
    rcases le_total x 3 with h''|h'' <;> nlinarith
  have hz : g = 0 := Nat.sub_eq_zero_of_le (le_of_not_gt h)
  rw [hz,min_zero,Nat.cast_zero] at rawB
  linarith [net_le hx hy true z false false]
end GridSampling
