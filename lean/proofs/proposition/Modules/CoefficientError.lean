import InterpolationBounds

namespace E671Estimate

open Finset

noncomputable def pairWeights {n : ℕ} (r s j : Fin n) (A : ℝ) (i : Fin n) : ℝ :=
  (if i = r then A else 0) - (if i = s then A else 0) + (if i = j then 1 else 0)

private theorem dot_pairWeights {n : ℕ} (r s j : Fin n) (A : ℝ) (f : Fin n → ℝ) :
    ∑ i, f i * pairWeights r s j A i = A * (f r - f s) + f j := by
  simp [pairWeights, mul_add, mul_sub, mul_ite, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

/-- Replacing the exact coefficients by the three main coefficients incurs
an error bounded by their total absolute deviation times the node bound. -/
theorem error_from_pair_coefficients {n : ℕ} (row : Fin n → E671Interval)
    (r s j : Fin n) (x : E671Interval)
    (f : E671Interval → ℝ) {A ε M W : ℝ} (hA : 0 ≤ A) (hM : 0 ≤ M)
    (hvalues : ∀ i, |f (row i)| ≤ M)
    (hmove : |f (row j) - f x| ≤ W)
    (hcoef : (∑ i, |coefficient row x i - pairWeights r s j A i|) ≤ ε) :
    |e671Interpolate row f x - f x| ≤ A * |f (row r) - f (row s)| + ε*M + W := by
  let rem := fun i : Fin n ↦ f (row i) * (coefficient row x i - pairWeights r s j A i)
  have hrem : |∑ i, rem i| ≤ ε*M := calc
    _ ≤ ∑ i, |rem i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, M * |coefficient row x i - pairWeights r s j A i| := by
      refine Finset.sum_le_sum (fun i _ ↦ ?_)
      dsimp [rem]
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hvalues i) (abs_nonneg _)
    _ = M * ∑ i, |coefficient row x i - pairWeights r s j A i| := (Finset.mul_sum ..).symm
    _ ≤ _ := by
      rw [mul_comm ε M]
      exact mul_le_mul_of_nonneg_left hcoef hM
  have hdecomp :
      e671Interpolate row f x - f x =
        A * (f (row r) - f (row s)) + ∑ i, rem i + (f (row j) - f x) := by
    have hsum := dot_pairWeights r s j A (fun i ↦ f (row i))
    rw [interpolate_by_coefficients]
    dsimp [rem]
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [hsum]
    ring
  rw [hdecomp]
  calc
    _ ≤ |A * (f (row r) - f (row s)) + ∑ i, rem i| + |f (row j) - f x| :=
      abs_add_le _ _
    _ ≤ (|A * (f (row r) - f (row s))| + |∑ i, rem i|) + |f (row j) - f x| :=
      add_le_add (abs_add_le _ _) le_rfl
    _ ≤ _ := by
      rw [abs_mul, abs_of_nonneg hA]
      exact add_le_add (add_le_add le_rfl hrem) hmove

end E671Estimate
