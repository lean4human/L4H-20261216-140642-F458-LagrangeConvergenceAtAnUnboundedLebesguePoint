import CollisionBasis
import CoefficientError
import PaddingRows

namespace E671Estimate

theorem basis_permuted {n : ℕ} (v : Fin n → ℝ)
    (p : Equiv.Perm (Fin n)) (i : Fin n) (x : ℝ) :
    (Lagrange.basis Finset.univ (v ∘ p) i).eval x =
      (Lagrange.basis Finset.univ v (p i)).eval x := by
  have hmap : (Finset.univ.erase i).map p.toEmbedding = Finset.univ.erase (p i) := by
    ext j
    simp only [Finset.mem_map, Finset.mem_erase, Finset.mem_univ, and_true,
      Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨k,hk,rfl⟩ hki
      exact hk (p.injective hki)
    · intro hji
      exact ⟨p.symm j,fun h ↦ hji (by simpa only [p.apply_symm_apply] using congrArg p h),
        p.apply_symm_apply _⟩
  rw [eval_basis_product, eval_basis_product, ← hmap, Finset.prod_map]
  rfl

theorem lebesgue_mass_permuted {n : ℕ} (v : Fin n → ℝ)
    (p : Equiv.Perm (Fin n)) (x : ℝ) :
    (∑ i, |(Lagrange.basis Finset.univ (v ∘ p) i).eval x|) =
      ∑ i, |(Lagrange.basis Finset.univ v i).eval x| := by
  simp_rw [basis_permuted]
  exact p.sum_comp Finset.univ (fun i ↦ |(Lagrange.basis Finset.univ v i).eval x|)
    (fun _ _ ↦ Finset.mem_univ _)

theorem coefficient_deviation_permuted {n : ℕ} (v : Fin n → ℝ)
    (p : Equiv.Perm (Fin n)) (r s j : Fin n) (A x : ℝ) :
    (∑ i, |(Lagrange.basis Finset.univ (v ∘ p) i).eval x -
      pairWeights (p.symm r) (p.symm s) (p.symm j) A i|) =
      ∑ i, |(Lagrange.basis Finset.univ v i).eval x - pairWeights r s j A i| := by
  have h (i : Fin n) : pairWeights (p.symm r) (p.symm s) (p.symm j) A i =
      pairWeights r s j A (p i) := by
    simp only [pairWeights, Equiv.eq_symm_apply]
  simp_rw [basis_permuted, h]
  exact p.sum_comp Finset.univ
    (fun i ↦ |(Lagrange.basis Finset.univ v i).eval x - pairWeights r s j A i|)
    (fun _ _ ↦ Finset.mem_univ _)

/-- Reindex a row of distinct nodes in increasing order. The returned
permutation links each old label to its new place. -/
theorem sorted_row_of_nodes {n : ℕ} (v : Fin n → ℝ) (hv : ∀ i, v i ∈ E671Interval)
    (hd : Function.Injective v) :
    ∃ (row : Fin n → E671Interval) (p : Equiv.Perm (Fin n)),
      StrictMono (fun i ↦ (row i : ℝ)) ∧ (fun i ↦ (row i : ℝ)) = v ∘ p := by
  classical
  let p := Tuple.sort v
  let row := fun i ↦ (⟨v (p i), hv (p i)⟩ : E671Interval)
  exact ⟨row,p,(Tuple.monotone_sort v).strictMono_of_injective (hd.comp p.injective),rfl⟩

end E671Estimate
