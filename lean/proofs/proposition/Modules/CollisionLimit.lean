import Mathlib

namespace E671Estimate

open Filter
open scoped Topology

/-- In the colliding pair row, the movement of the evaluation point's
nearby node cancels the simple pole from the two sample nodes. -/
theorem collision_coefficient_limit
    (z c r s u : ℝ) (hzc : z ≠ c) (hrs : r ≠ s)
    (P : ℝ → ℝ) (hP : ContinuousAt P 0) :
    Tendsto
      (fun t : ℝ ↦ ((z - (c + t*s)) / (t * (r-s))) *
        ((z - (z + t*u)) / ((c + t*r) - (z + t*u))) * P t)
      (𝓝[≠] (0 : ℝ)) (𝓝 ((u / (r-s)) * P 0)) := by
  let G := fun t : ℝ ↦ ((z - (c + t*s)) / ((c + t*r) - (z + t*u))) *
    (-(u / (r-s))) * P t
  have hG : ContinuousAt G 0 := by
    dsimp [G]
    refine ContinuousAt.mul (ContinuousAt.mul (ContinuousAt.div ?_ ?_ ?_) continuousAt_const) hP
    · fun_prop
    · fun_prop
    · simpa using sub_ne_zero.mpr hzc.symm
  have hG0 : G 0 = (u / (r-s)) * P 0 := by
    simp only [G, zero_mul, add_zero]
    have hratio : (z-c)/(c-z) = -1 := by
      apply (div_eq_iff (sub_ne_zero.mpr hzc.symm)).mpr
      ring
    rw [hratio]
    ring
  have hlimit : Tendsto G (𝓝[≠] (0 : ℝ)) (𝓝 ((u / (r-s)) * P 0)) := by
    rw [← hG0]
    exact hG.tendsto.mono_left nhdsWithin_le_nhds
  apply hlimit.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : t ≠ 0 := ht
  dsimp [G]
  have cancel : (z-(z + t*u))/(t * (r-s)) = -(u/(r-s)) := by
    field_simp [ht0, sub_ne_zero.mpr hrs]
    ring
  rw [← cancel]
  simp only [div_eq_mul_inv]
  ring

/-- The same nearby-node displacement makes the two colliding coefficients
converge to prescribed opposite values. -/
theorem tuned_collision_pair
    (z c r s A : ℝ) (hzc : z ≠ c) (hrs : r ≠ s) (P₁ P₂ : ℝ → ℝ)
    (h₁ : ContinuousAt P₁ 0) (h₂ : ContinuousAt P₂ 0)
    (hcommon : P₂ 0 = P₁ 0) (hprod : P₁ 0 ≠ 0) :
    ∃ u : ℝ, u = A * (r-s) / P₁ 0 ∧
      Tendsto (fun t : ℝ ↦ ((z - (c + t*s)) / (t * (r-s))) *
        ((z - (z + t*u)) / ((c + t*r) - (z + t*u))) * P₁ t)
        (𝓝[≠] (0 : ℝ)) (𝓝 A) ∧
      Tendsto (fun t : ℝ ↦ ((z - (c + t*r)) / (t * (s-r))) *
        ((z - (z + t*u)) / ((c + t*s) - (z + t*u))) * P₂ t)
        (𝓝[≠] (0 : ℝ)) (𝓝 (-A)) := by
  let u := A * (r-s) / P₁ 0
  refine ⟨u, rfl, ?_, ?_⟩
  · have ht := collision_coefficient_limit z c r s u hzc hrs P₁ h₁
    have hval : u / (r-s) * P₁ 0 = A := by
      dsimp [u]
      field_simp [hprod, sub_ne_zero.mpr hrs]
    simpa only [hval] using ht
  · have ht := collision_coefficient_limit z c s r u hzc hrs.symm P₂ h₂
    have hval : u / (s-r) * P₂ 0 = -A := by
      rw [hcommon]
      dsimp [u]
      field_simp [hprod, sub_ne_zero.mpr hrs.symm]
      ring
    simpa only [hval] using ht

end E671Estimate
