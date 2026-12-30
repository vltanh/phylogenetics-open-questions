module

public import OrientedBlocks.Cuts

set_option autoImplicit false

@[expose] public section

noncomputable section
namespace OrientedBlocks
open Finset
open scoped Classical
open Filter Topology

variable {σ : Type} {em : Emissions σ}

theorem word_positive [Fintype σ] (he : validEmissions em) (x : List σ) :
    0 < wordWeight em x := by
  induction x with
  | nil => simp [wordWeight]
  | cons x xs h => exact mul_pos (he.1 x) h

theorem shared_nonneg [Fintype σ] (he : validEmissions em) (p : WordPair σ) :
    0 ≤ sharedWord em p := by
  obtain ⟨u,v⟩ := p
  induction u generalizing v with
  | nil => simp [sharedWord]
  | cons x xs h =>
    cases v with
    | nil => simp [sharedWord]
    | cons y ys => exact mul_nonneg (he.2.2.1 x y) (h ys)

theorem word_sum [Fintype σ] (he : validEmissions em) (n : ℕ) :
    HasSum (fun u : List σ => if u.length = n then wordWeight em u else 0) 1 := by
  induction n with
  | zero => exact (hasSum_ite_eq ([] : List σ) (1:ℝ)).congr_fun (by rintro (_|_); all_goals simp [wordWeight])
  | succ n ih =>
    let f : σ × List σ → List σ := fun t => t.1 :: t.2
    have inj : Function.Injective f := by
      rintro ⟨x,xs⟩ ⟨y,ys⟩
      simp [f]
    have ha : HasSum em.letter 1 := by simpa only [he.2.1] using hasSum_fintype em.letter
    have hn (x : List σ) : 0 ≤ if x.length = n then wordWeight em x else 0 :=
      ite_nonneg (word_positive he x).le le_rfl
    have h := product_sum (fun x => (he.1 x).le) hn ha ih
    rw [one_mul] at h
    apply (inj.hasSum_iff ?_).mp
    · refine h.congr_fun ?_
      rintro ⟨x,xs⟩
      simp [f,wordWeight]
    · rintro (_|⟨x,xs⟩) hx
      · simp
      · exact (hx ⟨(x,xs),rfl⟩).elim

private theorem pair_sum [Fintype σ] (f : WordPair σ → ℝ) (g : σ × σ → ℝ)
    (hf : ∀ t, 0 ≤ f t) (hg : ∀ t, 0 ≤ g t) (he : ∑ t, g t = 1)
    (h0 : f ([],[]) = 1)
    (hs : ∀ x y xs ys, f (x::xs,y::ys) = g (x,y) * f (xs,ys)) (n : ℕ) :
    HasSum (fun p : WordPair σ => if p.1.length = n ∧ p.2.length = n then f p else 0) 1 := by
  induction n with
  | zero =>
    refine (hasSum_ite_eq (([],[]) : WordPair σ) (1:ℝ)).congr_fun (fun p => ?_)
    by_cases h : p = ([],[])
    · simp [h,h0]
    · have hn : ¬ (p.1 = [] ∧ p.2 = []) := fun z => h (Prod.ext z.1 z.2)
      simp [hn,h]
  | succ n ih =>
    let join : (σ × σ) × WordPair σ → WordPair σ :=
      fun t => (t.1.1::t.2.1,t.1.2::t.2.2)
    have inj : Function.Injective join := by
      rintro ⟨⟨x,y⟩,⟨xs,ys⟩⟩ ⟨⟨a,b⟩,⟨as,bs⟩⟩
      simp only [join,Prod.mk.injEq,List.cons.injEq]
      tauto
    have ha : HasSum g 1 := by simpa only [he] using hasSum_fintype g
    have hn (p : WordPair σ) : 0 ≤ if p.1.length = n ∧ p.2.length = n then f p else 0 :=
      ite_nonneg (hf p) le_rfl
    have h := product_sum hg hn ha ih
    rw [one_mul] at h
    apply (inj.hasSum_iff ?_).mp
    · refine h.congr_fun ?_
      rintro ⟨⟨x,y⟩,⟨xs,ys⟩⟩
      simp [join,hs]
    · rintro ⟨_|⟨x,xs⟩,_|⟨y,ys⟩⟩ hp <;> simp
      exact (hp ⟨((x,y),(xs,ys)),rfl⟩).elim

theorem shared_sum [Fintype σ] (he : validEmissions em) (n : ℕ) :
    HasSum (fun p : WordPair σ => if p.1.length = n ∧ p.2.length = n then sharedWord em p else 0)
      1 := by
  refine pair_sum _ (fun t => em.shared t.1 t.2) (shared_nonneg he)
    (fun t => he.2.2.1 _ _) ?_ (by simp [sharedWord]) (fun _ _ _ _ => rfl) n
  rw [Fintype.sum_prod_type]
  simp_rw [he.2.2.2.1,he.2.1]

theorem independent_sum [Fintype σ] (he : validEmissions em) (n : ℕ) :
    HasSum (fun p : WordPair σ =>
      if p.1.length = n ∧ p.2.length = n then independentWord em p else 0) 1 := by
  have hn (x : List σ) : 0 ≤ if x.length = n then wordWeight em x else 0 :=
    ite_nonneg (word_positive he x).le le_rfl
  have h := product_sum hn hn (word_sum he n) (word_sum he n)
  rw [one_mul] at h
  apply h.congr_fun
  intro p
  by_cases hp : p.1.length = n <;> simp [independentWord,hp]

theorem head_sum [DecidableEq σ] (f : WordPair σ → ℝ) (n : ℕ) (x y : σ) (g : ℝ)
    (hs : ∀ xs ys, f (x::xs,y::ys) = g * f (xs,ys))
    (h : HasSum (fun p : WordPair σ => if p.1.length = n ∧ p.2.length = n then f p else 0) 1) :
    HasSum (fun p : WordPair σ => if p.1.length = n+1 ∧ p.2.length = n+1 ∧
      p.1.head? = some x ∧ p.2.head? = some y then f p else 0) g := by
  let join : WordPair σ → WordPair σ := fun t => (x::t.1,y::t.2)
  have inj : Function.Injective join := by
    rintro ⟨xs,ys⟩ ⟨as,bs⟩
    simp [join]
  have hh := h.mul_left g
  rw [mul_one] at hh
  apply (inj.hasSum_iff ?_).mp
  · refine hh.congr_fun ?_
    rintro ⟨xs,ys⟩
    simp [join,hs]
  · rintro ⟨_|⟨a,xs⟩,_|⟨b,ys⟩⟩ hp <;> simp
    intro _ _ ha hb
    exact (hp ⟨(xs,ys),by simp [join,ha,hb]⟩).elim
end OrientedBlocks
