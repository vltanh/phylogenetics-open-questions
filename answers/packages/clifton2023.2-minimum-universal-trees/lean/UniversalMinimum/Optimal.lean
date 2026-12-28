module

public import UniversalMinimum.Profiles

@[expose] public section

namespace UniversalMinimum

theorem minimum_le {n : ℕ} {H : Tree} (h : Universal n H) : minimum n ≤ leaves H :=
  Nat.sInf_le ⟨H,h,rfl⟩

theorem minimum_attained (n : ℕ) : ∃ H, Universal n H ∧ leaves H = minimum n := by
  exact Nat.sInf_mem (s := {s : ℕ | ∃ H, Universal n H ∧ leaves H = s})
    ⟨_,host (fun _ => 2) n,host_universal _ _,rfl⟩

theorem selectBudget_eq (threshold : ℕ → ℕ) (n : ℕ) :
    selectBudget threshold n = some (minimum n) := by
  obtain ⟨H,u,size⟩ := minimum_attained n
  unfold selectBudget
  apply List.find?_eq_some_iff_getElem.mpr
  let m := minimum n
  have lim : m ≤ leaves (host threshold n) := minimum_le (host_universal threshold n)
  refine ⟨(succeeds_iff ..).mpr ⟨H,size,u⟩,m,by simp; omega,List.getElem_range _,?_⟩
  intro j jl
  rw [List.getElem_range]
  cases eq : succeeds n j with
  | false => rfl
  | true =>
    obtain ⟨K,ks,ku⟩ := (succeeds_iff ..).mp eq
    have comp := minimum_le ku
    omega

/-- Every output of the algorithm is an n-universal host with the globally
minimum number of leaves. At least one output exists, for every n. -/
theorem optimalHost_correct (threshold : ℕ → ℕ) (n : ℕ) :
    ∃ H : Tree, optimalHost threshold n = some H ∧ Universal n H ∧ leaves H = minimum n := by
  rw [optimalHost,selectBudget_eq]
  simp only [Option.bind_some]
  obtain ⟨V,u,size⟩ := minimum_attained n
  have nonempty : ∃ X ∈ frontier (patterns n) (minimum n), complete n X=true :=
    List.any_eq_true.mp ((succeeds_iff ..).mpr ⟨V,size,u⟩)
  cases eq : (frontier (patterns n) (minimum n)).find? (complete n) with
  | none =>
    obtain ⟨X,xm,xc⟩ := nonempty
    exact ((List.find?_eq_none.mp eq) X xm xc).elim
  | some H =>
    obtain ⟨hc,as,bs,decomp,_⟩ := List.find?_eq_some_iff_append.mp eq
    have hm : H ∈ frontier (patterns n) (minimum n) := by rw [decomp]; simp
    exact ⟨H,rfl,(complete_iff ..).mp hc,frontier_size _ hm⟩

end UniversalMinimum
