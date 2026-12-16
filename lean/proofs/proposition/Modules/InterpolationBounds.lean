import Target

namespace E671Estimate

noncomputable def coefficient {n : ℕ} (row : Fin n → E671Interval)
    (x : E671Interval) (i : Fin n) : ℝ :=
  (Lagrange.basis Finset.univ (fun j ↦ (row j : ℝ)) i).eval x

theorem interpolate_by_coefficients {n : ℕ} (row : Fin n → E671Interval)
    (f : E671Interval → ℝ) (x : E671Interval) :
    e671Interpolate row f x = ∑ i, f (row i) * coefficient row x i := by
  simp [e671Interpolate, Lagrange.interpolate_apply, Polynomial.eval_finsetSum, coefficient]

theorem interpolation_difference_bound {n : ℕ} (row : Fin n → E671Interval)
    (f g : E671Interval → ℝ) (x : E671Interval) {E : ℝ}
    (hE : ∀ i, |f (row i) - g (row i)| ≤ E) :
    |e671Interpolate row f x - e671Interpolate row g x| ≤ E * e671Lebesgue row x := by
  rw [interpolate_by_coefficients, interpolate_by_coefficients, ← Finset.sum_sub_distrib]
  simp_rw [← sub_mul]
  calc
    _ ≤ ∑ i, |(f (row i) - g (row i)) * coefficient row x i| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, E * |coefficient row x i| := by
      refine Finset.sum_le_sum (fun i _ ↦ ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hE i) (abs_nonneg _)
    _ = _ := by rw [← Finset.mul_sum]; rfl

theorem reproduces_polynomial {n : ℕ} (row : Fin n → E671Interval)
    (h : StrictMono (fun i ↦ (row i : ℝ))) (q : Polynomial ℝ)
    (hq : q.degree < n) (x : E671Interval) :
    e671Interpolate row (fun y ↦ q.eval (y : ℝ)) x = q.eval (x : ℝ) := by
  have h' : q.degree < (Finset.univ : Finset (Fin n)).card := by simpa using hq
  exact congrArg (Polynomial.eval (x : ℝ)) (Lagrange.eq_interpolate h.injective.injOn h').symm

/-- A uniform polynomial error bound implies the pointwise Lebesgue error bound. -/
theorem interpolation_polynomial_error {n : ℕ} (row : Fin n → E671Interval)
    (hrow : StrictMono (fun i ↦ (row i : ℝ))) (q : Polynomial ℝ)
    (hq : q.degree < n) (f : E671Interval → ℝ) (x : E671Interval)
    {E : ℝ} (hE : ∀ y : E671Interval, |f y - q.eval (y : ℝ)| ≤ E) :
    |e671Interpolate row f x - f x| ≤ (1 + e671Lebesgue row x) * E := by
  have ht := interpolation_difference_bound row f (fun y ↦ q.eval (y : ℝ)) x (fun i ↦ hE (row i))
  rw [reproduces_polynomial row hrow q hq x] at ht
  calc
    _ = |(e671Interpolate row f x - q.eval (x : ℝ)) + (q.eval (x : ℝ) - f x)| := by
      congr 1
      ring
    _ ≤ |e671Interpolate row f x - q.eval (x : ℝ)| + |q.eval (x : ℝ) - f x| := abs_add_le _ _
    _ ≤ E * e671Lebesgue row x + E :=
      add_le_add ht (by simpa only [abs_sub_comm (q.eval (x : ℝ)) (f x)] using hE x)
    _ = _ := by ring

theorem lebesgue_at_node {n : ℕ} (row : Fin n → E671Interval)
    (h : StrictMono (fun i ↦ (row i : ℝ))) (i : Fin n) :
    e671Lebesgue row (row i) = 1 := by
  unfold e671Lebesgue
  rw [Finset.sum_eq_single i]
  · rw [Lagrange.eval_basis_self h.injective.injOn (Finset.mem_univ _), abs_one]
  · intro j _ hji
    rw [Lagrange.eval_basis_of_ne (v := fun k ↦ (row k : ℝ)) hji (Finset.mem_univ _),
      abs_zero]
  · simp

end E671Estimate
