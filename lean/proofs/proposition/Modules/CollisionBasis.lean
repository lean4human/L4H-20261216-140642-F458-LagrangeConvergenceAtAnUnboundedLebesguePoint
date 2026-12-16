import CollisionLimit

namespace E671Estimate

open Filter
open scoped Topology

theorem eval_basis_product {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (v : ι → ℝ) (i : ι) (x : ℝ) :
    (Lagrange.basis S v i).eval x = ∏ j ∈ S.erase i, (x - v j) / (v i - v j) := by
  simp only [Lagrange.basis, Polynomial.eval_prod, Lagrange.basisDivisor,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X, div_eq_mul_inv]
  exact Finset.prod_congr rfl fun _ _ ↦ mul_comm _ _

private theorem eval_basis_two_factors {ι : Type*} [DecidableEq ι] (B : Finset ι)
    (v : ι → ℝ) (r s j : ι) (hrs : r ≠ s) (hrj : r ≠ j) (hsj : s ≠ j)
    (hr : r ∉ B) (hs : s ∉ B) (hj : j ∉ B) (z : ℝ) :
    (Lagrange.basis (insert r (insert s (insert j B))) v r).eval z =
      ((z-v s)/(v r-v s)) * ((z-v j)/(v r-v j)) *
        ∏ k ∈ B, (z-v k)/(v r-v k) := by
  have hr' : r ∉ insert s (insert j B) := by simp [hrs, hrj, hr]
  have hs' : s ∉ insert j B := by simp [hsj, hs]
  rw [eval_basis_product, Finset.erase_insert hr', Finset.prod_insert hs',
    Finset.prod_insert hj, mul_assoc]

/-- The tuning applies to the actual Lagrange basis when a row has three
designated nodes and all other nodes miss the two limiting locations. -/
theorem two_basis_coefficients {ι : Type*} [DecidableEq ι] (B : Finset ι)
    (r s j : ι) (hrs : r ≠ s) (hrj : r ≠ j) (hsj : s ≠ j)
    (hr : r ∉ B) (hs : s ∉ B) (hj : j ∉ B)
    (z c a b A : ℝ) (hzc : z ≠ c) (hab : a ≠ b)
    (other : ι → ℝ → ℝ) (hother : ∀ k ∈ B, ContinuousAt (other k) 0)
    (havoid : ∀ k ∈ B, other k 0 ≠ z ∧ other k 0 ≠ c) :
    ∃ u : ℝ, u = A * (a-b) / (∏ k ∈ B, (z-other k 0)/(c-other k 0)) ∧
      let S := insert r (insert s (insert j B))
      let nodes (t : ℝ) (k : ι) :=
        if k = r then c+t*a else if k = s then c+t*b else
          if k = j then z+t*u else other k t
      Tendsto (fun t : ℝ ↦ (Lagrange.basis S (nodes t) r).eval z)
          (𝓝[≠] (0 : ℝ)) (𝓝 A) ∧
        Tendsto (fun t : ℝ ↦ (Lagrange.basis S (nodes t) s).eval z)
          (𝓝[≠] (0 : ℝ)) (𝓝 (-A)) := by
  let P (d : ℝ) (t : ℝ) := ∏ k ∈ B, (z-other k t)/(c+t*d-other k t)
  have hP (d : ℝ) : ContinuousAt (P d) 0 := by
    apply tendsto_finsetProd
    intro k hk
    apply ContinuousAt.div (continuousAt_const.sub (hother k hk))
    · exact (by fun_prop : ContinuousAt (fun t : ℝ ↦ c+t*d) 0).sub (hother k hk)
    · simpa using sub_ne_zero.mpr (havoid k hk).2.symm
  have hcommon : P b 0 = P a 0 := by simp [P]
  have hprod : P a 0 ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr (fun k hk ↦ ?_)
    simp only [zero_mul, add_zero]
    exact div_ne_zero (sub_ne_zero.mpr (havoid k hk).1.symm)
      (sub_ne_zero.mpr (havoid k hk).2.symm)
  obtain ⟨u, hu, hA, hB⟩ := tuned_collision_pair z c a b A hzc hab (P a) (P b)
    (hP a) (hP b) hcommon hprod
  refine ⟨u, by simpa [P] using hu, ?_⟩
  dsimp only
  let v (t : ℝ) (k : ι) := if k = r then c+t*a else if k = s then c+t*b else
    if k = j then z+t*u else other k t
  have hvr (t : ℝ) : v t r = c+t*a := by simp [v]
  have hvs (t : ℝ) : v t s = c+t*b := by simp [v, hrs.symm]
  have hvj (t : ℝ) : v t j = z+t*u := by simp [v, hrj.symm, hsj.symm]
  have hvB (t : ℝ) (k : ι) (hk : k ∈ B) : v t k = other k t := by
    have hkr : k ≠ r := fun h ↦ hr (h ▸ hk)
    have hks : k ≠ s := fun h ↦ hs (h ▸ hk)
    have hkj : k ≠ j := fun h ↦ hj (h ▸ hk)
    simp [v, hkr, hks, hkj]
  change Tendsto (fun t ↦ (Lagrange.basis (insert r (insert s (insert j B))) (v t) r).eval z)
      _ _ ∧ Tendsto (fun t ↦ (Lagrange.basis (insert r (insert s (insert j B))) (v t) s).eval z) _ _
  constructor
  · apply hA.congr
    intro t
    rw [eval_basis_two_factors B (v t) r s j hrs hrj hsj hr hs hj, hvr, hvs, hvj]
    have heq : c+t*a-(c+t*b) = t*(a-b) := by ring
    rw [heq]
    unfold P
    congr 1
    exact Finset.prod_congr rfl (fun k hk ↦ by rw [hvB t k hk])
  · apply hB.congr
    intro t
    rw [Finset.insert_comm r s, eval_basis_two_factors B (v t) s r j hrs.symm hsj hrj hs hr hj,
      hvr, hvs, hvj]
    have heq : c+t*b-(c+t*a) = t*(b-a) := by ring
    rw [heq]
    unfold P
    congr 1
    exact Finset.prod_congr rfl (fun k hk ↦ by rw [hvB t k hk])

end E671Estimate
