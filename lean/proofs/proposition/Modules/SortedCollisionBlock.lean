import CommonPerturbation
import SortRows

namespace E671Estimate

private theorem ideal_eq_pair {n : ℕ} {r s j : Fin n}
    (hrs : r ≠ s) (hrj : r ≠ j) (hsj : s ≠ j) (A : ℝ) (i : Fin n) :
    idealWeights r s j A i = pairWeights r s j A i := by
  by_cases h : i = r
  · subst i
    simp [idealWeights,pairWeights,hrs,hrj]
  by_cases h' : i = s
  · subst i
    simp [idealWeights,pairWeights,hrs.symm,hsj]
  by_cases h'' : i = j
  · subst i
    simp [idealWeights,pairWeights,hrj.symm,hsj.symm]
  · simp [idealWeights,pairWeights,h,h',h'']

/-- Sort the common-perturbation rows while retaining the correspondence
between the original positions, the sample nodes, and the basis weights. -/
theorem sorted_collision_block {κ : Type*} [Fintype κ] (sizes : κ → ℕ)
    (positions : (e : κ) → Fin (sizes e) → ℝ) (r s : (e : κ) → Fin (sizes e))
    (hrs : ∀ e, r e ≠ s e) (a b : κ → ℝ) (hab : ∀ e, a e ≠ b e)
    {A : ℝ} (hA : 0 ≤ A) (hot : (e : κ) → Fin (sizes e) → Bool)
    (hpair : ∀ e, positions e (r e) = positions e (s e))
    (hunique : ∀ e i j, i ≠ j → positions e i = positions e j →
      (i = r e ∧ j = s e) ∨ (i = s e ∧ j = r e))
    (hinside : ∀ e i, positions e i ∈ Set.Ioo (-1 : ℝ) 1)
    {ε ρ : ℝ} (hε : 0 < ε) (hρ : 0 < ρ) :
    ∃ (t : ℝ) (rows : (e : κ) → Fin (sizes e) → E671Interval)
      (p : (e : κ) → Equiv.Perm (Fin (sizes e))),
      t ≠ 0 ∧ ∀ e, StrictMono (fun i ↦ (rows e i : ℝ)) ∧
      (rows e ((p e).symm (r e)) : ℝ) = positions e (r e) + t * a e ∧
      (rows e ((p e).symm (s e)) : ℝ) = positions e (s e) + t * b e ∧
      ∀ j, j ≠ r e → j ≠ s e →
        let dev := ∑ i, |(Lagrange.basis Finset.univ (fun k ↦ (rows e k : ℝ)) i).eval
          (positions e j) - pairWeights ((p e).symm (r e)) ((p e).symm (s e)) ((p e).symm j) A i|
        (hot e j = true → dev < ε ∧ A < lebesgueOnReal (rows e) (positions e j) ∧
          |(rows e ((p e).symm j) : ℝ) - positions e j| < ρ) ∧
        (hot e j = false → lebesgueOnReal (rows e) (positions e j) = 1) := by
  obtain ⟨t, ht, he⟩ := common_perturbation sizes positions r s hrs a b hab hA hot
    hpair hunique hinside hε hρ
  let v (e : κ) := movingNodes (positions e) (r e) (s e) (a e) (b e) A (hot e) t
  have hex (e : κ) := sorted_row_of_nodes (v e)
    (fun i ↦ Set.Ioo_subset_Icc_self ((he e).1 i)) (he e).2.1
  choose rows p hsort hp using hex
  have hpoint (e : κ) (i : Fin (sizes e)) :
      (rows e ((p e).symm i) : ℝ) = v e i := by
    have h := congrFun (hp e) ((p e).symm i)
    simpa using h
  refine ⟨t,rows,p,ht,fun e ↦ ⟨hsort e,?_,?_,?_⟩⟩
  · rw [hpoint]
    simp [v,movingNodes]
  · rw [hpoint]
    simp [v,movingNodes,(hrs e).symm]
  · intro j hjr hjs
    have hDev :
        (∑ i, |(Lagrange.basis Finset.univ (fun k ↦ (rows e k : ℝ)) i).eval
          (positions e j) - pairWeights ((p e).symm (r e)) ((p e).symm (s e)) ((p e).symm j) A i|) =
          ∑ i, |(Lagrange.basis Finset.univ (v e) i).eval (positions e j) -
            idealWeights (r e) (s e) j A i| := by
      rw [hp e, coefficient_deviation_permuted]
      simp only [ideal_eq_pair (hrs e) hjr.symm hjs.symm]
    have hMass : lebesgueOnReal (rows e) (positions e j) =
        ∑ i, |(Lagrange.basis Finset.univ (v e) i).eval (positions e j)| := by
      unfold lebesgueOnReal
      rw [hp e, lebesgue_mass_permuted]
    dsimp only
    rw [hDev,hMass,hpoint]
    exact (he e).2.2 j hjr hjs

end E671Estimate
