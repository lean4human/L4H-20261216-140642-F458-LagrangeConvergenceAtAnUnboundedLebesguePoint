import InterpolationBounds

namespace E671Estimate

open Filter

/-- Polynomial density makes the interpolation error small on every
sufficiently late row whose Lebesgue function is bounded at the given point. -/
theorem eventually_small_on_bounded_rows (rows : E671Rows)
    (hsort : ∀ n, StrictMono (fun i ↦ (rows n i : ℝ)))
    (f : E671Interval → ℝ) (hf : Continuous f) (x : E671Interval)
    {B : ℝ} (hB : 0 ≤ B) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, e671Lebesgue (rows n) x ≤ B →
      |e671Interpolate (rows n) f x - f x| < ε := by
  let δ := ε / (1 + B)
  have hpos : 0 < 1 + B := by linarith
  have hδ : 0 < δ := div_pos hε hpos
  let F : C(E671Interval, ℝ) := ⟨f, hf⟩
  obtain ⟨q,hq⟩ := exists_polynomial_near_continuousMap (-1) 1 F δ hδ
  let E := ‖q.toContinuousMapOn E671Interval - F‖
  have hE : 0 ≤ E := norm_nonneg _
  have hdist (y : E671Interval) : |f y - q.eval (y : ℝ)| ≤ E := by
    have he := ContinuousMap.norm_coe_le_norm (q.toContinuousMapOn E671Interval - F) y
    simpa [E, F, Real.norm_eq_abs, abs_sub_comm] using he
  filter_upwards [eventually_ge_atTop q.natDegree] with n hn hb
  have hdeg : q.degree < (↑(n+1) : WithBot ℕ) :=
    Polynomial.degree_le_natDegree.trans_lt (by exact_mod_cast (Nat.lt_succ_of_le hn))
  calc
    |e671Interpolate (rows n) f x - f x| ≤ (1 + e671Lebesgue (rows n) x) * E :=
      interpolation_polynomial_error (rows n) (hsort n) q hdeg f x hdist
    _ ≤ (1+B) * E := mul_le_mul_of_nonneg_right (by linarith) hE
    _ < (1+B) * δ := mul_lt_mul_of_pos_left hq hpos
    _ = ε := by
      dsimp [δ]
      field_simp [hpos.ne']

/-- A bound on the other rows reduces convergence to the rows selected for
the large Lebesgue values. -/
theorem converges_of_exceptional_error (rows : E671Rows)
    (hsort : ∀ n, StrictMono (fun i ↦ (rows n i : ℝ)))
    (f : E671Interval → ℝ) (hf : Continuous f) (x : E671Interval)
    {B : ℝ} (hB : 0 ≤ B)
    (hex : ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      B < e671Lebesgue (rows n) x →
        |e671Interpolate (rows n) f x - f x| < ε) :
    e671Converges rows f x := by
  rw [e671Converges, Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hex ε hε, eventually_small_on_bounded_rows rows hsort f hf x hB hε]
    with n hn hm
  rw [Real.dist_eq]
  exact (le_or_gt (e671Lebesgue (rows n) x) B).elim hm hn

end E671Estimate
