import SortedCollisionBlock

namespace E671Estimate

noncomputable def coefficientDeviation {n : ℕ} (row : Fin n → E671Interval)
    (r s j : Fin n) (A x : ℝ) : ℝ :=
  ∑ i, |(Lagrange.basis Finset.univ (fun k ↦ (row k : ℝ)) i).eval x -
    pairWeights r s j A i|

theorem continuous_coefficientDeviation {n : ℕ} (row : Fin n → E671Interval)
    (r s j : Fin n) (A : ℝ) :
    Continuous (coefficientDeviation row r s j A) := by
  unfold coefficientDeviation
  exact continuous_finsetSum _ (fun i _ ↦ by fun_prop)

private theorem closed_interval_inside_open (U : Set ℝ) (hU : IsOpen U) {z : ℝ} (hz : z ∈ U) :
    ∃ l u : ℝ, l < z ∧ z < u ∧ Set.Icc l u ⊆ U := by
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hU z hz
  refine ⟨z-ε/2,z+ε/2,by linarith,by linarith,fun x hx ↦ hball ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  exact ⟨by linarith [hx.1],by linarith [hx.2]⟩

/-- One closed child interval preserves all of the finitely many ordinary
row bounds and the strict conditions on the selected row. -/
theorem collision_child_interval {κ : Type*} [Fintype κ] (sizes : κ → ℕ)
    (rows : (e : κ) → Fin (sizes e) → E671Interval) (e₀ : κ)
    (r s j : Fin (sizes e₀)) {a b z A ε ρ : ℝ}
    (hz : z ∈ Set.Ioo a b)
    (hDev : coefficientDeviation (rows e₀) r s j A z < ε)
    (hMass : A < lebesgueOnReal (rows e₀) z)
    (hNear : |(rows e₀ j : ℝ) - z| < ρ)
    (hCold : ∀ e, e ≠ e₀ → lebesgueOnReal (rows e) z < 2) :
    ∃ l u : ℝ, l < z ∧ z < u ∧ Set.Icc l u ⊆ Set.Ioo a b ∧
      ∀ x ∈ Set.Icc l u, coefficientDeviation (rows e₀) r s j A x < ε ∧
        A < lebesgueOnReal (rows e₀) x ∧ |(rows e₀ j : ℝ) - x| < ρ ∧
        ∀ e, e ≠ e₀ → lebesgueOnReal (rows e) x < 2 := by
  classical
  let good (e : κ) : Set ℝ :=
    if e = e₀ then Set.univ else lebesgueOnReal (rows e) ⁻¹' Set.Iio 2
  let U := Set.Ioo a b ∩ ((coefficientDeviation (rows e₀) r s j A) ⁻¹' Set.Iio ε) ∩
    (lebesgueOnReal (rows e₀) ⁻¹' Set.Ioi A) ∩
    ((fun x : ℝ ↦ |(rows e₀ j : ℝ)-x|) ⁻¹' Set.Iio ρ) ∩ ⋂ e, good e
  have hGood (e : κ) : IsOpen (good e) := by
    dsimp [good]
    split
    · exact isOpen_univ
    · exact isOpen_Iio.preimage (continuous_lebesgueOnReal (rows e))
  have hU : IsOpen U := by
    have hn : Continuous (fun x : ℝ ↦ |(rows e₀ j : ℝ)-x|) := by fun_prop
    have hd : IsOpen (coefficientDeviation (rows e₀) r s j A ⁻¹' Set.Iio ε) :=
      isOpen_Iio.preimage (continuous_coefficientDeviation (rows e₀) r s j A)
    have hm : IsOpen (lebesgueOnReal (rows e₀) ⁻¹' Set.Ioi A) :=
      isOpen_Ioi.preimage (continuous_lebesgueOnReal (rows e₀))
    exact (((isOpen_Ioo.inter hd).inter hm).inter (isOpen_Iio.preimage hn)).inter
      (isOpen_iInter_of_finite hGood)
  have hz' : z ∈ U := by
    refine ⟨⟨⟨⟨hz,hDev⟩,hMass⟩,hNear⟩,Set.mem_iInter.mpr ?_⟩
    intro e
    by_cases he : e = e₀
    · simp [good,he]
    · simpa [good,he] using hCold e he
  obtain ⟨l,u,hl,hu,hsub⟩ := closed_interval_inside_open U hU hz'
  refine ⟨l,u,hl,hu,fun x hx ↦ (hsub hx).1.1.1.1,?_⟩
  intro x hx
  obtain ⟨⟨⟨⟨_,hd⟩,hm⟩,hn⟩,hc⟩ := hsub hx
  refine ⟨hd,hm,hn,fun e he ↦ ?_⟩
  simpa [good,he] using Set.mem_iInter.mp hc e

end E671Estimate
