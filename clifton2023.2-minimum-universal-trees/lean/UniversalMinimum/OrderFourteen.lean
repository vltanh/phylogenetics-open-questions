module

public import UniversalMinimum.ShapeEnumeration
public import UniversalMinimum.Optimal
public import UniversalMinimum.OrderFourteenCertificate

@[expose] public section

namespace UniversalMinimum

def seedTen : Tree := (.node .leaf (.node (.node .leaf .leaf) (.node (.node .leaf (.node (.node .leaf .leaf) (.node .leaf (.node .leaf .leaf)))) (.node .leaf (.node (.node .leaf (.node .leaf .leaf)) (.node .leaf (.node (.node .leaf .leaf) (.node .leaf (.node .leaf .leaf)))))))))

def seedEleven : Tree := (.node .leaf (.node (.node .leaf (.node .leaf .leaf)) (.node .leaf (.node (.node .leaf (.node (.node .leaf .leaf) (.node .leaf (.node .leaf .leaf)))) (.node .leaf (.node (.node .leaf (.node .leaf .leaf)) (.node .leaf (.node (.node .leaf .leaf) (.node .leaf (.node .leaf .leaf))))))))))

def seeds (n : ℕ) : Tree :=
  if n=10 then seedTen
  else if n=11 then seedEleven
  else host (fun k => if k=7 then 6 else near k) n
where near (k : ℕ) := (704*k+999)/1000

private theorem seed_three : Universal 3 (seeds 3) := by
  simpa [seeds] using host_universal (fun k => if k=7 then 6 else seeds.near k) 3

private theorem seed_one : Universal 1 (seeds 1) := by
  simpa [seeds] using host_universal (fun k => if k=7 then 6 else seeds.near k) 1

private theorem seed_seven : Universal 7 (seeds 7) := by
  simpa [seeds] using host_universal (fun k => if k=7 then 6 else seeds.near k) 7

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem seed_ten : Universal 10 (seeds 10) := by
  have checked : (shapes 10).all (fun t => displays t seedTen)=true := by decide +kernel
  exact shape_universal (fun t m => by
    simpa [seeds] using (displays_iff ..).mp (List.all_eq_true.mp checked t m))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem seed_eleven : Universal 11 (seeds 11) := by
  have checked : (shapes 11).all (fun t => displays t seedEleven)=true := by decide +kernel
  exact shape_universal (fun t m => by
    simpa [seeds] using (displays_iff ..).mp (List.all_eq_true.mp checked t m))

private theorem spine_seeds {k : ℕ} (h : k ∈ slots 3) : UniversalUpTo k (seeds k) := by
  have form : slots 3=[1,3,1] := by decide +kernel
  simp only [form,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl
  · exact (universal_iff_up_to ..).mp seed_one
  · exact (universal_iff_up_to ..).mp seed_three
  · exact (universal_iff_up_to ..).mp seed_one

def order14Host : Tree := template seeds 14 11
def order15Host : Tree := template seeds 15 12

theorem order14_host : Universal 14 order14Host ∧ leaves order14Host = 34 := by
  refine ⟨template_universal _ _ _ (by decide) (fun _ h=>spine_seeds h)
      ((universal_iff_up_to ..).mp seed_ten) ((universal_iff_up_to ..).mp seed_seven),?_⟩
  decide +kernel

theorem order15_host : Universal 15 order15Host ∧ leaves order15Host = 36 := by
  refine ⟨template_universal _ _ _ (by decide) (fun _ h=>spine_seeds h)
      ((universal_iff_up_to ..).mp seed_eleven) ((universal_iff_up_to ..).mp seed_seven),?_⟩
  decide +kernel

theorem finite_upper : minimum 14 ≤ 34 ∧ minimum 15 ≤ 36 := by
  exact ⟨by simpa only [order14_host.2] using minimum_le order14_host.1,
    by simpa only [order15_host.2] using minimum_le order15_host.1⟩

theorem finite_results : minimum 14 = 34 ∧ minimum 15 ≤ 36 := by
  obtain ⟨T,u,size⟩ := minimum_attained 14
  have bound := Order14Certificate.obstruction T u
  rw [size] at bound
  exact ⟨Nat.le_antisymm finite_upper.1 bound,finite_upper.2⟩

def height : Tree → ℕ
  | .leaf => 0
  | .node a b => max (height a) (height b) + 1

theorem witness_heights : height order14Host = 13 ∧ height order15Host = 14 := by
  decide +kernel

end UniversalMinimum
