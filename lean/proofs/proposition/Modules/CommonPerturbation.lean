import CollisionRows
import FiniteBasisApproximation

namespace E671Estimate

open Filter
open scoped Topology

noncomputable def idealWeights {ι : Type*} [DecidableEq ι] (r s j : ι) (A : ℝ) (i : ι) : ℝ :=
  if i = r then A else if i = s then -A else if i = j then 1 else 0

private theorem ideal_mass {ι : Type*} [Fintype ι] [DecidableEq ι]
    {r s j : ι} (hrs : r ≠ s) (hrj : r ≠ j) (hsj : s ≠ j) {A : ℝ} (hA : 0 ≤ A) :
    (∑ i, |idealWeights r s j A i|) = 2*A+1 := by
  have h (i : ι) : |idealWeights r s j A i| =
      (if i=r then A else 0) + (if i=s then A else 0) + (if i=j then 1 else 0) := by
    by_cases hi : i = r
    · subst i
      simp [idealWeights,hrs,hrj,abs_of_nonneg hA]
    by_cases hs : i = s
    · subst i
      simp [idealWeights,hi,hsj,abs_of_nonneg hA]
    by_cases hj : i = j
    · subst i
      simp [idealWeights,hrj.symm,hsj.symm]
    · simp [idealWeights,hi,hs,hj]
  simp_rw [h, Finset.sum_add_distrib]
  simp
  ring

/-- A single nonzero perturbation works for every row and every center.
At assigned centers the coefficients approach the prescribed vector.
At the other centers the Lebesgue function is one. -/
theorem common_perturbation {κ : Type*} [Fintype κ] (sizes : κ → ℕ)
    (positions : (e : κ) → Fin (sizes e) → ℝ) (r s : (e : κ) → Fin (sizes e))
    (hrs : ∀ e, r e ≠ s e) (a b : κ → ℝ) (hab : ∀ e, a e ≠ b e)
    {A : ℝ} (hA : 0 ≤ A) (hot : (e : κ) → Fin (sizes e) → Bool)
    (hpair : ∀ e, positions e (r e) = positions e (s e))
    (hunique : ∀ e i j, i ≠ j → positions e i = positions e j →
      (i = r e ∧ j = s e) ∨ (i = s e ∧ j = r e))
    (hinside : ∀ e i, positions e i ∈ Set.Ioo (-1 : ℝ) 1)
    {ε ρ : ℝ} (hε : 0 < ε) (hρ : 0 < ρ) :
    ∃ t : ℝ, t ≠ 0 ∧ ∀ e,
      let v := movingNodes (positions e) (r e) (s e) (a e) (b e) A (hot e) t
      (∀ i, v i ∈ Set.Ioo (-1 : ℝ) 1) ∧ Function.Injective v ∧
      ∀ j, j ≠ r e → j ≠ s e →
        let w := fun i ↦ (Lagrange.basis Finset.univ v i).eval (positions e j)
        (hot e j = true →
          (∑ i, |w i - idealWeights (r e) (s e) j A i|) < ε ∧
          A < (∑ i, |w i|) ∧ |v j - positions e j| < ρ) ∧
        (hot e j = false → (∑ i, |w i|) = 1) := by
  let L := 𝓝[≠] (0 : ℝ)
  let v (e : κ) := movingNodes (positions e) (r e) (s e) (a e) (b e) A (hot e)
  have hRow (e) : ∀ᶠ t : ℝ in L, (∀ i, v e t i ∈ Set.Ioo (-1 : ℝ) 1) ∧
      Function.Injective (v e t) :=
    movingNodes_eventually_valid (positions e) (r e) (s e) (hrs e) (a e) (b e) A (hab e)
      (hot e) (hpair e) (hunique e) (hinside e)
  have ht (e) : ∀ᶠ t : ℝ in L, ∀ j, j ≠ r e → j ≠ s e →
      let w := fun i ↦ (Lagrange.basis Finset.univ (v e t) i).eval (positions e j)
      (hot e j = true → (∑ i, |w i - idealWeights (r e) (s e) j A i|) < ε ∧
        A < (∑ i, |w i|) ∧ |v e t j - positions e j| < ρ) ∧
      (hot e j = false → (∑ i, |w i|) = 1) := by
    rw [Filter.eventually_all]
    intro j
    by_cases hjr : j = r e
    · exact .of_forall (fun _ h ↦ False.elim (h hjr))
    by_cases hjs : j = s e
    · exact .of_forall (fun _ _ h ↦ False.elim (h hjs))
    cases hj : hot e j with
    | false =>
      filter_upwards [hRow e] with t hValid _ _
      exact ⟨fun h ↦ by simp at h, fun _ ↦
        cold_mass (positions e) (r e) (s e) j hjr hjs (a e) (b e) A (hot e) hj t hValid.2⟩
    | true =>
      have hrj : r e ≠ j := fun h ↦ hjr h.symm
      have hsj : s e ≠ j := fun h ↦ hjs h.symm
      have hw (i : Fin (sizes e)) :
          Tendsto (fun t ↦ (Lagrange.basis Finset.univ (v e t) i).eval (positions e j))
            L (𝓝 (idealWeights (r e) (s e) j A i)) :=
        hot_vector_limits (positions e) (r e) (s e) j (hrs e) hrj hsj (a e) (b e)
          A (hab e) (hot e) hj (hpair e) (hunique e) i
      have he := eventual_basis_approximation Finset.univ L _ _ (fun i _ ↦ hw i) hε
      have hm : A < (∑ i, |idealWeights (r e) (s e) j A i|) := by
        rw [ideal_mass (hrs e) hrj hsj hA]
        linarith
      have hbig := eventual_basis_mass Finset.univ L _ _ (fun i _ ↦ hw i) hm
      have hv : Tendsto (fun t ↦ v e t j) L (𝓝 (positions e j)) := by
        have hh := (movingNodes_continuous (positions e) (r e) (s e) (a e) (b e) A (hot e) j).continuousAt
          (x := (0 : ℝ))
        simpa [v] using hh.tendsto.mono_left nhdsWithin_le_nhds
      have hclose := (Metric.tendsto_nhds.mp hv) ρ hρ
      filter_upwards [he,hbig,hclose] with t h₁ h₂ h₃ _ _
      exact ⟨fun _ ↦ ⟨h₁,h₂,by simpa [Real.dist_eq] using h₃⟩,fun h ↦ by simp at h⟩
  have hall := (Filter.eventually_all.2 (fun e ↦ (hRow e).and (ht e)))
  have hnonzero : ∀ᶠ t : ℝ in L, t ≠ 0 := self_mem_nhdsWithin
  obtain ⟨t, ht0, h⟩ := (hnonzero.and hall).exists
  exact ⟨t, ht0, fun e ↦ ⟨(h e).1.1,(h e).1.2,(h e).2⟩⟩

end E671Estimate
