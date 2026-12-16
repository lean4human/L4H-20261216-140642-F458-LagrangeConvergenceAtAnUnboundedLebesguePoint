import BoundedRows

namespace E671Estimate

open Filter
open scoped Topology

/-- Convergence on all rows follows from the estimate on the exceptional
rows at each stage and a uniform bound on the remaining rows. -/
theorem converges_from_stage_estimates (rows : E671Rows)
    (hsort : ∀ n, StrictMono (fun i ↦ (rows n i : ℝ)))
    (f : E671Interval → ℝ) (hf : Continuous f) (x : E671Interval)
    (stage : ℕ → ℕ) (hstage : Tendsto stage atTop atTop)
    (selected : ℕ → ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hordinary : ∀ n, n ≠ selected (stage n) → e671Lebesgue (rows n) x ≤ B)
    (M : ℝ) (ω : ℕ → ℝ) (hω : Tendsto ω atTop (𝓝 0))
    (hex : ∀ n, n = selected (stage n) →
      |e671Interpolate (rows n) f x - f x| ≤
        3*M/((stage n : ℝ)+1) + ω (stage n)) :
    e671Converges rows f x := by
  apply converges_of_exceptional_error rows hsort f hf x hB
  intro ε hε
  have hfrac := (tendsto_const_div_atTop_nhds_zero_nat (3*M)).comp (tendsto_add_atTop_nat 1)
  have hstageErr : Tendsto (fun k : ℕ ↦ 3*M/((k : ℝ)+1) + ω k) atTop (𝓝 0) := by
    simpa [Function.comp_def] using hfrac.add hω
  filter_upwards [(tendsto_order.mp (hstageErr.comp hstage)).2 ε hε] with n hsmall hlarge
  have hn : n = selected (stage n) := by
    by_contra h
    exact hlarge.not_ge (hordinary n h)
  exact (hex n hn).trans_lt hsmall

theorem unbounded_from_stage_witnesses (rows : E671Rows) (x : E671Interval)
    (selected : ℕ → ℕ) (hindex : ∀ k, k ≤ selected k)
    (hstage : ∀ k : ℕ, (k : ℝ)+1 ≤ e671Lebesgue (rows (selected k)) x) :
    e671Unbounded rows x := by
  intro M N
  obtain ⟨j,hj⟩ := exists_nat_gt M
  let k := max N j
  have hNj : N ≤ k := le_max_left _ _
  have hjk : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_max_right N j
  have hMk : M < (k : ℝ)+1 := by linarith
  exact ⟨selected k, hNj.trans (hindex k), hMk.trans_le (hstage k)⟩

end E671Estimate
