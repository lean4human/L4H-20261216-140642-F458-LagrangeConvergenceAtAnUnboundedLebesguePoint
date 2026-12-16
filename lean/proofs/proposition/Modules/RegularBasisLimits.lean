import CollisionBasis

namespace E671Estimate

open Filter
open scoped Topology

/-- A basis weight remains continuous if its own node stays away from the
other nodes at the limiting parameter. Other nodes may coalesce. -/
theorem regular_basis_continuous {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (v : ℝ → ι → ℝ) {i : ι} (hi : i ∈ S) (z : ℝ)
    (hcont : ∀ j ∈ S, ContinuousAt (fun t ↦ v t j) 0)
    (hsafe : ∀ j ∈ S.erase i, v 0 i ≠ v 0 j) :
    ContinuousAt (fun t ↦ (Lagrange.basis S (v t) i).eval z) 0 := by
  simp_rw [eval_basis_product]
  apply tendsto_finsetProd
  intro j hj
  have hc := hcont j (Finset.mem_of_mem_erase hj)
  exact (continuousAt_const.sub hc).div ((hcont i hi).sub hc)
    (sub_ne_zero.mpr (hsafe j hj))

/-- The node moving toward the evaluation point retains weight one even if
the two remote sample nodes coincide at the limiting parameter. -/
theorem nearby_basis_limit {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (v : ℝ → ι → ℝ) {i : ι} (hi : i ∈ S) {z : ℝ} (hz : v 0 i = z)
    (hcont : ∀ j ∈ S, ContinuousAt (fun t ↦ v t j) 0)
    (hsafe : ∀ j ∈ S.erase i, v 0 i ≠ v 0 j) :
    Tendsto (fun t ↦ (Lagrange.basis S (v t) i).eval z) (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
  have hval : (Lagrange.basis S (v 0) i).eval z = 1 := by
    rw [eval_basis_product]
    apply Finset.prod_eq_one
    intro j hj
    rw [← hz, div_self (sub_ne_zero.mpr (hsafe j hj))]
  rw [← hval]
  exact (regular_basis_continuous S v hi z hcont hsafe).tendsto.mono_left nhdsWithin_le_nhds

/-- An isolated node away from the evaluation point has limiting weight
zero if another node approaches the evaluation point. -/
theorem other_basis_limit {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (v : ℝ → ι → ℝ) {i j : ι} (hi : i ∈ S) (hj : j ∈ S.erase i)
    {z : ℝ} (hz : v 0 j = z) (hcont : ∀ k ∈ S, ContinuousAt (fun t ↦ v t k) 0)
    (hsafe : ∀ k ∈ S.erase i, v 0 i ≠ v 0 k) :
    Tendsto (fun t ↦ (Lagrange.basis S (v t) i).eval z) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
  have hval : (Lagrange.basis S (v 0) i).eval z = 0 := by
    rw [eval_basis_product]
    apply Finset.prod_eq_zero hj
    simp [hz]
  have hfilter : 𝓝[≠] (0 : ℝ) ≤ 𝓝 (0 : ℝ) := nhdsWithin_le_nhds
  simpa only [hval] using (regular_basis_continuous S v hi z hcont hsafe).tendsto.mono_left hfilter

end E671Estimate
