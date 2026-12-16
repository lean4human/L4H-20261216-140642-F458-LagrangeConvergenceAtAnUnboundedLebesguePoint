import RegularBasisLimits

namespace E671Estimate

open Filter
open scoped Topology

theorem eventual_basis_approximation {ι α : Type*} (S : Finset ι)
    (L : Filter α) (w : α → ι → ℝ) (w₀ : ι → ℝ)
    (h : ∀ i ∈ S, Tendsto (fun t ↦ w t i) L (𝓝 (w₀ i))) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ t in L, (∑ i ∈ S, |w t i - w₀ i|) < ε := by
  have hsum : Tendsto (fun t ↦ ∑ i ∈ S, |w t i - w₀ i|) L (𝓝 0) := by
    have hterms (i : ι) (hi : i ∈ S) : Tendsto (fun t ↦ |w t i - w₀ i|) L (𝓝 0) := by
      have hc : Tendsto (fun _ : α ↦ w₀ i) L (𝓝 (w₀ i)) := tendsto_const_nhds
      simpa using ((h i hi).sub hc).abs
    simpa using tendsto_finsetSum S hterms
  exact (tendsto_order.mp hsum).2 _ hε

theorem eventual_basis_mass {ι α : Type*} (S : Finset ι)
    (L : Filter α) (w : α → ι → ℝ) (w₀ : ι → ℝ)
    (h : ∀ i ∈ S, Tendsto (fun t ↦ w t i) L (𝓝 (w₀ i))) {A : ℝ}
    (hA : A < ∑ i ∈ S, |w₀ i|) :
    ∀ᶠ t in L, A < ∑ i ∈ S, |w t i| := by
  have hsum := tendsto_finsetSum S (fun i hi ↦ (h i hi).abs)
  exact (tendsto_order.mp hsum).1 _ hA

theorem simultaneous_row_approximation {ι α κ : Type*} (R : Finset κ)
    (L : Filter α) (s : κ → Finset ι)
    (w : κ → α → ι → ℝ) (w₀ : κ → ι → ℝ)
    (h : ∀ k ∈ R, ∀ i ∈ s k, Tendsto (fun t ↦ w k t i) L (𝓝 (w₀ k i)))
    (A : κ → ℝ) (hA : ∀ k ∈ R, A k < ∑ i ∈ s k, |w₀ k i|)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in L, ∀ k ∈ R, (∑ i ∈ s k, |w k t i - w₀ k i|) < ε ∧
      A k < ∑ i ∈ s k, |w k t i| := by
  refine (Filter.eventually_all_finset R).2 ?_
  intro k hk
  exact (eventual_basis_approximation (s k) L (w k) (w₀ k) (h k hk) hε).and
    (eventual_basis_mass (s k) L (w k) (w₀ k) (h k hk) (hA k hk))

end E671Estimate
