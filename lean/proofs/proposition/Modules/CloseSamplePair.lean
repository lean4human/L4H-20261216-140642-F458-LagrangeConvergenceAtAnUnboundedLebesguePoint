import Mathlib

namespace E671Estimate

/-- Sorting exposes an adjacent gap at most the width divided by the number
of gaps, even when several sampled values coincide. -/
theorem close_pair {n : ℕ} (f : Fin (n+2) → ℝ) {lo hi : ℝ}
    (hlo : ∀ i, lo ≤ f i) (hhi : ∀ i, f i ≤ hi) :
    ∃ i j, i ≠ j ∧ |f i - f j| ≤ (hi - lo) / (n+1 : ℝ) := by
  classical
  let s := Tuple.sort f
  let a := f ∘ s
  have ha : Monotone a := Tuple.monotone_sort f
  let gap := (hi - lo) / (n+1 : ℝ)
  have htel : ∑ i : Fin (n+1), (a i.succ - a i.castSucc) =
      a (Fin.last (n+1)) - a 0 := by
    rw [Finset.sum_sub_distrib]
    have h₁ := Fin.sum_univ_succ a
    have h₂ := Fin.sum_univ_castSucc a
    linarith
  have hex : ∃ i : Fin (n+1), a i.succ - a i.castSucc ≤ gap := by
    by_contra! h
    have hsum : (∑ _ : Fin (n+1), gap) <
        ∑ i : Fin (n+1), (a i.succ - a i.castSucc) := by
      exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ ↦ h i)
    have hgap : (∑ _ : Fin (n+1), gap) = hi - lo := by
      have hn : (n : ℝ) + 1 ≠ 0 := by positivity
      simp [gap, mul_div_cancel₀, hn]
    have hlast : a (Fin.last (n+1)) ≤ hi := hhi _
    have hfirst : lo ≤ a 0 := hlo _
    rw [hgap, htel] at hsum
    linarith
  obtain ⟨i, hi⟩ := hex
  refine ⟨s i.succ, s i.castSucc, fun h ↦ Fin.castSucc_lt_succ.ne' (s.injective h), ?_⟩
  have horder : a i.castSucc ≤ a i.succ := ha Fin.castSucc_lt_succ.le
  change |a i.succ - a i.castSucc| ≤ gap
  rwa [abs_of_nonneg (sub_nonneg.mpr horder)]

/-- With a square number of gaps plus one, a pair remains close after
the stage's linear amplification. -/
theorem square_sample_bound (k : ℕ) (f : Fin ((k+1)^2+2) → ℝ)
    {M : ℝ} (hM : 0 ≤ M) (hf : ∀ i, |f i| ≤ M) :
    ∃ i j, i ≠ j ∧ ((k : ℝ)+1) * |f i-f j| ≤ 2*M/((k : ℝ)+1) := by
  obtain ⟨i,j,hij,hgap⟩ := close_pair (n := (k+1)^2) f
    (fun h ↦ (abs_le.mp (hf h)).1) (fun h ↦ (abs_le.mp (hf h)).2)
  have hp : 0 < (k : ℝ)+1 := by positivity
  have hg : |f i-f j| ≤ 2*M/(((k : ℝ)+1)^2+1) := by
    convert hgap using 1 <;> push_cast <;> ring
  refine ⟨i,j,hij,?_⟩
  apply (le_div_iff₀ hp).mpr
  have hb := (le_div_iff₀ (show 0 < ((k : ℝ)+1)^2+1 by positivity)).mp hg
  nlinarith [abs_nonneg (f i-f j)]

end E671Estimate
