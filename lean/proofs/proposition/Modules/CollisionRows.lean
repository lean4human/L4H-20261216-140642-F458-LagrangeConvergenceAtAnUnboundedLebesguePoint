import RegularBasisLimits
import PerturbedNodes

namespace E671Estimate

open Filter
open scoped Topology

section Rows

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def remaining (r s j : ι) : Finset ι :=
  ((Finset.univ.erase r).erase s).erase j

private theorem mem_remaining {r s j i : ι} :
    i ∈ remaining r s j ↔ i ≠ r ∧ i ≠ s ∧ i ≠ j := by
  simp [remaining, and_assoc, and_comm]

private theorem remaining_insert {r s j : ι} :
    insert r (insert s (insert j (remaining r s j))) = (Finset.univ : Finset ι) := by
  ext i
  simp only [Finset.mem_insert, Finset.mem_univ, iff_true, mem_remaining]
  tauto

noncomputable def displacement (positions : ι → ℝ) (r s j : ι) (a b A : ℝ) : ℝ :=
  A * (a-b) / ∏ k ∈ remaining r s j, (positions j - positions k) / (positions r - positions k)

/-- The first two columns are the common samples. Other nodes move only at
the centers assigned to this row. -/
noncomputable def movingNodes (positions : ι → ℝ) (r s : ι) (a b A : ℝ)
    (hot : ι → Bool) (t : ℝ) (i : ι) : ℝ :=
  positions i + t * (if i = r then a else if i = s then b else
    if hot i then displacement positions r s i a b A else 0)

@[simp] theorem movingNodes_zero (positions : ι → ℝ) (r s : ι) (a b A : ℝ)
    (hot : ι → Bool) (i : ι) : movingNodes positions r s a b A hot 0 i = positions i := by
  simp [movingNodes]

theorem movingNodes_continuous (positions : ι → ℝ) (r s : ι) (a b A : ℝ)
    (hot : ι → Bool) (i : ι) : Continuous (fun t ↦ movingNodes positions r s a b A hot t i) := by
  unfold movingNodes
  fun_prop

/-- All perturbed rows have valid nodes for a single sufficiently small
nonzero parameter. The only coincidence in the limiting row is the sample pair. -/
theorem movingNodes_eventually_valid (positions : ι → ℝ) (r s : ι) (hrs : r ≠ s)
    (a b A : ℝ) (hab : a ≠ b) (hot : ι → Bool)
    (hpair : positions r = positions s)
    (hunique : ∀ i j, i ≠ j → positions i = positions j → (i = r ∧ j = s) ∨ (i = s ∧ j = r))
    (hinside : ∀ i, positions i ∈ Set.Ioo (-1 : ℝ) 1) :
    ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ),
      (∀ i, movingNodes positions r s a b A hot t i ∈ Set.Ioo (-1 : ℝ) 1) ∧
        Function.Injective (movingNodes positions r s a b A hot t) := by
  let v := movingNodes positions r s a b A hot
  have hc : ∀ i ∈ (Finset.univ : Finset ι), ContinuousAt (fun t ↦ v t i) 0 :=
    fun i _ ↦ (movingNodes_continuous positions r s a b A hot i).continuousAt
  have hi : ∀ i ∈ (Finset.univ : Finset ι), v 0 i ∈ Set.Ioo (-1 : ℝ) 1 :=
    fun i _ ↦ by simpa [v] using hinside i
  have hs : ∀ i ∈ (Finset.univ : Finset ι), ∀ j ∈ (Finset.univ : Finset ι),
      i ≠ j → v 0 i = v 0 j → ∀ t : ℝ, t ≠ 0 → v t i ≠ v t j := by
    intro i _ j _ hij hzero t ht
    have hp : positions i = positions j := by simpa [v] using hzero
    have hd : t*a ≠ t*b := fun h ↦ hab (mul_left_cancel₀ ht h)
    have hv : v t r ≠ v t s := by
      simpa [v,movingNodes,hrs.symm,hpair] using hd
    rcases hunique i j hij hp with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact hv
    · exact hv.symm
  simpa [v,Set.injOn_univ] using eventually_valid_nodes Finset.univ v hc hi hs

theorem hot_pair_limits (positions : ι → ℝ) (r s j : ι)
    (hrs : r ≠ s) (hrj : r ≠ j) (hsj : s ≠ j) (a b A : ℝ) (hab : a ≠ b)
    (hot : ι → Bool) (hj : hot j = true)
    (hpair : positions r = positions s)
    (hunique : ∀ i j, i ≠ j → positions i = positions j → (i = r ∧ j = s) ∨ (i = s ∧ j = r)) :
    let v := movingNodes positions r s a b A hot
    Tendsto (fun t ↦ (Lagrange.basis Finset.univ (v t) r).eval (positions j))
      (𝓝[≠] (0 : ℝ)) (𝓝 A) ∧
    Tendsto (fun t ↦ (Lagrange.basis Finset.univ (v t) s).eval (positions j))
      (𝓝[≠] (0 : ℝ)) (𝓝 (-A)) := by
  let v := movingNodes positions r s a b A hot
  let B := remaining r s j
  have hJ : positions j ≠ positions r := by
    intro h
    rcases hunique j r hrj.symm h with ⟨h',_⟩ | ⟨h',_⟩
    · exact hrj h'.symm
    · exact hsj h'.symm
  have hother (k : ι) (_ : k ∈ B) : ContinuousAt (fun t ↦ v t k) 0 :=
    (movingNodes_continuous positions r s a b A hot k).continuousAt
  have havoid (k : ι) (hk : k ∈ B) : v 0 k ≠ positions j ∧ v 0 k ≠ positions r := by
    obtain ⟨hkr,hks,hkj⟩ := mem_remaining.mp hk
    simp only [v,movingNodes_zero]
    exact ⟨fun h ↦ (hunique k j hkj h).elim (fun hp ↦ hkr hp.1) (fun hp ↦ hks hp.1),
      fun h ↦ (hunique k r hkr h).elim (fun hp ↦ hkr hp.1) (fun hp ↦ hks hp.1)⟩
  obtain ⟨u,hu,hA,hB⟩ := two_basis_coefficients B r s j hrs hrj hsj
    (by simp [B,mem_remaining]) (by simp [B,mem_remaining]) (by simp [B,mem_remaining])
    (positions j) (positions r) a b A hJ hab (fun k t ↦ v t k) hother havoid
  have hU : u = displacement positions r s j a b A := by simpa [v,B,displacement] using hu
  have hn (t : ℝ) :
      (fun k ↦ if k = r then positions r+t*a else if k = s then positions r+t*b else
        if k = j then positions j+t*displacement positions r s j a b A else v t k) = v t := by
    funext k
    by_cases hkr : k = r
    · subst k
      simp [v,movingNodes]
    by_cases hks : k = s
    · subst k
      simp [v,movingNodes,hrs.symm,hpair]
    by_cases hkj : k = j
    · subst k
      simp [v,movingNodes,hrj.symm,hsj.symm,hj]
    · simp [hkr,hks,hkj]
  dsimp only at hA hB ⊢
  rw [hU] at hA hB
  have hset : insert r (insert s (insert j B)) = Finset.univ := remaining_insert
  simp only [hn, hset] at hA hB
  exact ⟨hA,hB⟩

/-- The full limiting vector has entries A, -A, and one at its three named
nodes, with all other entries zero. -/
theorem hot_vector_limits (positions : ι → ℝ) (r s j : ι)
    (hrs : r ≠ s) (hrj : r ≠ j) (hsj : s ≠ j) (a b A : ℝ) (hab : a ≠ b)
    (hot : ι → Bool) (hj : hot j = true)
    (hpair : positions r = positions s)
    (hunique : ∀ i j, i ≠ j → positions i = positions j → (i = r ∧ j = s) ∨ (i = s ∧ j = r)) :
    let v := movingNodes positions r s a b A hot
    ∀ i, Tendsto (fun t ↦ (Lagrange.basis Finset.univ (v t) i).eval (positions j))
      (𝓝[≠] (0 : ℝ)) (𝓝 (if i = r then A else if i = s then -A else if i = j then 1 else 0)) := by
  let v := movingNodes positions r s a b A hot
  have ⟨hA,hB⟩ := hot_pair_limits positions r s j hrs hrj hsj a b A hab hot hj hpair hunique
  have hcont (i : ι) (_ : i ∈ (Finset.univ : Finset ι)) : ContinuousAt (fun t ↦ v t i) 0 :=
    (movingNodes_continuous positions r s a b A hot i).continuousAt
  have hsafe (i : ι) (hir : i ≠ r) (his : i ≠ s) (k : ι)
      (hk : k ∈ Finset.univ.erase i) : v 0 i ≠ v 0 k := by
    intro h
    have h' : positions i = positions k := by simpa [v] using h
    have hne : i ≠ k := (Finset.mem_erase.mp hk).1.symm
    exact (hunique i k hne h').elim (fun h ↦ hir h.1) (fun h ↦ his h.1)
  dsimp only
  intro i
  rcases eq_or_ne i r with rfl | hir
  · simpa using hA
  rcases eq_or_ne i s with rfl | his
  · simpa [hrs.symm] using hB
  rcases eq_or_ne i j with heq | hij
  · subst i
    have h := nearby_basis_limit Finset.univ v (i := j) (Finset.mem_univ j)
      (movingNodes_zero positions r s a b A hot j) hcont (hsafe j hir his)
    simpa [v,hir,his] using h
  · have he : j ∈ (Finset.univ : Finset ι).erase i :=
      Finset.mem_erase.mpr ⟨hij.symm,Finset.mem_univ _⟩
    have h := other_basis_limit Finset.univ v (i := i) (Finset.mem_univ i) he
      (movingNodes_zero positions r s a b A hot j) hcont (hsafe i hir his)
    simpa [v,hir,his,hij] using h

/-- The unassigned row retains its target as a node, so its Lebesgue
function is one there whenever the perturbed nodes are distinct. -/
theorem cold_mass (positions : ι → ℝ) (r s j : ι)
    (hjr : j ≠ r) (hjs : j ≠ s) (a b A : ℝ) (hot : ι → Bool) (hj : hot j = false)
    (t : ℝ) (hd : Function.Injective (movingNodes positions r s a b A hot t)) :
    (∑ i, |(Lagrange.basis Finset.univ (movingNodes positions r s a b A hot t) i).eval
      (positions j)|) = 1 := by
  let v := movingNodes positions r s a b A hot t
  have hz : v j = positions j := by simp [v,movingNodes,hjr,hjs,hj]
  change (∑ i, |(Lagrange.basis Finset.univ v i).eval (positions j)|) = 1
  rw [← hz, Finset.sum_eq_single j]
  · rw [Lagrange.eval_basis_self hd.injOn (Finset.mem_univ _), abs_one]
  · intro i _ hne
    rw [Lagrange.eval_basis_of_ne (v := v) hne (Finset.mem_univ _), abs_zero]
  · simp

end Rows

end E671Estimate
