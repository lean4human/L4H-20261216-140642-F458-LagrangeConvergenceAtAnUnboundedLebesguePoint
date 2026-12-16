import Mathlib

namespace E671Estimate

open Filter
open scoped Topology

/-- A common punctured neighborhood keeps a finite list of moving nodes
inside the interval and distinct, provided any collision at zero splits. -/
theorem eventually_valid_nodes {ι : Type*} (S : Finset ι)
    (v : ℝ → ι → ℝ) {a b : ℝ}
    (hcont : ∀ i ∈ S, ContinuousAt (fun t ↦ v t i) 0)
    (hbound : ∀ i ∈ S, v 0 i ∈ Set.Ioo a b)
    (hsplit : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → v 0 i = v 0 j →
      ∀ t : ℝ, t ≠ 0 → v t i ≠ v t j) :
    ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ),
      (∀ i ∈ S, v t i ∈ Set.Ioo a b) ∧ Set.InjOn (v t) ↑S := by
  have hfilter : 𝓝[≠] (0 : ℝ) ≤ 𝓝 (0 : ℝ) := nhdsWithin_le_nhds
  have hstay : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), ∀ i ∈ S, v t i ∈ Set.Ioo a b := by
    refine (Filter.eventually_all_finset S).2 fun i hi ↦ ?_
    exact ((hcont i hi).tendsto.mono_left hfilter).eventually (isOpen_Ioo.mem_nhds (hbound i hi))
  have hsep : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), ∀ i ∈ S, ∀ j ∈ S, i ≠ j → v t i ≠ v t j := by
    refine (Filter.eventually_all_finset S).2 fun i hi ↦
      (Filter.eventually_all_finset S).2 fun j hj ↦ ?_
    by_cases h : i = j
    · exact .of_forall (fun _ hij ↦ False.elim (hij h))
    by_cases hzero : v 0 i = v 0 j
    · filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := {0}ᶜ)] with t ht _
      exact hsplit i hi j hj h hzero t ht
    · have hd : v 0 i - v 0 j ≠ 0 := sub_ne_zero.mpr hzero
      have hnhds : {w : ℝ | w ≠ 0} ∈ 𝓝 (v 0 i - v 0 j) := isOpen_ne.mem_nhds hd
      have ht := (((hcont i hi).sub (hcont j hj)).tendsto.mono_left hfilter).eventually hnhds
      filter_upwards [ht] with t ht _
      exact sub_ne_zero.mp ht
  filter_upwards [hstay,hsep] with t h₁ h₂
  exact ⟨h₁,fun i hi j hj heq ↦ not_not.mp (fun hn ↦ h₂ i hi j hj hn heq)⟩

end E671Estimate
