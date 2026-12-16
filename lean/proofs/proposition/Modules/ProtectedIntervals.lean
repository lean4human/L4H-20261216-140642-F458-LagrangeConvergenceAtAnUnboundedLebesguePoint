import StageLimits
import CloseSamplePair

namespace E671Estimate

open Filter
open scoped Topology

abbrev Samples (k : ℕ) := Fin ((k+1)^2+2)

/-- The data supplied by a stage construction. Each protected set has a
child for every sample pair. Its chosen row has large Lebesgue mass and
controlled error. All other rows at that stage have bounded mass. -/
structure ProtectedIntervals where
  rows : E671Rows
  sorted : ∀ n, StrictMono (fun i ↦ (rows n i : ℝ))
  stage : ℕ → ℕ
  stage_tends : Tendsto stage atTop atTop
  samples : (k : ℕ) → Samples k → E671Interval
  State : ℕ → Type
  initial : State 0
  child : (k : ℕ) → State k → (i j : Samples k) → i ≠ j → State (k+1)
  regions : (k : ℕ) → State k → Set E671Interval
  nonempty : ∀ k state, (regions k state).Nonempty
  closed : ∀ k state, IsClosed (regions k state)
  inside : ∀ x ∈ regions 0 initial, e671Interior x
  nested : ∀ k state i j h, regions (k+1) (child k state i j h) ⊆ regions k state
  selected : (k : ℕ) → (i j : Samples k) → i ≠ j → ℕ
  index_le : ∀ k i j h, k ≤ selected k i j h
  large : ∀ k state i j h, ∀ x ∈ regions (k+1) (child k state i j h),
    (k : ℝ)+1 ≤ e671Lebesgue (rows (selected k i j h)) x
  ordinary : ∀ k state i j h, ∀ x ∈ regions (k+1) (child k state i j h),
    ∀ n, stage n = k → n ≠ selected k i j h → e671Lebesgue (rows n) x ≤ 2
  error : ∀ k state i j h, ∀ x ∈ regions (k+1) (child k state i j h),
    ∀ (f : E671Interval → ℝ) (M : ℝ), (∀ z, |f z| ≤ M) →
      ∃ y : E671Interval, dist y x ≤ 1 / ((k : ℝ)+1) ∧
        |e671Interpolate (rows (selected k i j h)) f x - f x| ≤
          ((k : ℝ)+1) * |f (samples k i) - f (samples k j)| +
            M / ((k : ℝ)+1) + |f y - f x|

/-- The stage requirements suffice for the exact frozen target. The
convergence point is selected using the values of the given function. -/
theorem target_from_protected_intervals (D : ProtectedIntervals) :
    ∃ rows : E671Rows,
      (∀ n, StrictMono (fun i => (rows n i : ℝ))) ∧
      ∀ f : E671Interval → ℝ, Continuous f →
        ∃ x : E671Interval, e671Interior x ∧
          e671Unbounded rows x ∧ e671Converges rows f x := by
  refine ⟨D.rows, D.sorted, fun f hf ↦ ?_⟩
  let F : C(E671Interval, ℝ) := ⟨f, hf⟩
  let M := ‖F‖
  have hM : 0 ≤ M := norm_nonneg _
  have hvalue (z : E671Interval) : |f z| ≤ M := by
    simpa [F, M, Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm F z
  have hpairs (k : ℕ) := square_sample_bound k (fun i ↦ f (D.samples k i)) hM
    (fun i ↦ hvalue (D.samples k i))
  choose r s hrs hdiff using hpairs
  let path : (k : ℕ) → D.State k :=
    Nat.rec D.initial (fun k st ↦ D.child k st (r k) (s k) (hrs k))
  let region := fun k ↦ D.regions k (path k)
  have hcompact : IsCompact (region 0) :=
    (isCompact_univ : IsCompact (Set.univ : Set E671Interval)).of_isClosed_subset
      (D.closed _ _) (Set.subset_univ _)
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed region
    (fun k ↦ D.nested k (path k) (r k) (s k) (hrs k))
    (fun k ↦ D.nonempty k (path k)) hcompact (fun k ↦ D.closed k (path k))
  have hmem (k : ℕ) : x ∈ D.regions (k+1) (D.child k (path k) (r k) (s k) (hrs k)) :=
    Set.mem_iInter.mp hx (k+1)
  let sel := fun k ↦ D.selected k (r k) (s k) (hrs k)
  have herror (k : ℕ) := D.error k (path k) (r k) (s k) (hrs k) x (hmem k) f M hvalue
  choose y hnear herror using herror
  have hy : Tendsto y atTop (𝓝 x) := by
    have hd := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 1)
    have hd' : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ)+1)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using hd
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [(tendsto_order.mp hd').2 ε hε] with k hk
    exact (hnear k).trans_lt hk
  let ω := fun k ↦ |f (y k) - f x|
  have hω : Tendsto ω atTop (𝓝 0) := by
    have ht := (hf.continuousAt : ContinuousAt f x).tendsto.comp hy
    have hc : Tendsto (fun _ : ℕ ↦ f x) atTop (𝓝 (f x)) := tendsto_const_nhds
    simpa [ω, Function.comp_def] using (ht.sub hc).abs
  refine ⟨x, D.inside x (Set.mem_iInter.mp hx 0), ?_, ?_⟩
  · exact unbounded_from_stage_witnesses D.rows x sel
      (fun k ↦ D.index_le k (r k) (s k) (hrs k))
      (fun k ↦ D.large k (path k) (r k) (s k) (hrs k) x (hmem k))
  · apply converges_from_stage_estimates D.rows D.sorted f hf x D.stage D.stage_tends sel
      (by norm_num : 0 ≤ (2 : ℝ)) ?_ M ω hω
    · intro n hn
      let k := D.stage n
      change n = sel k at hn
      have h := herror k
      change |e671Interpolate (D.rows (sel k)) f x - f x| ≤
        ((k : ℝ)+1) * |f (D.samples k (r k)) - f (D.samples k (s k))| +
          M / ((k : ℝ)+1) + ω k at h
      rw [← hn] at h
      have hsum : (2*M/((k : ℝ)+1)) + M/((k : ℝ)+1) = 3*M/((k : ℝ)+1) := by
        rw [← add_div]
        ring
      change |e671Interpolate (D.rows n) f x - f x| ≤ 3*M/((k : ℝ)+1) + ω k
      linarith [hdiff k]
    · intro n hn
      let k := D.stage n
      exact D.ordinary k (path k) (r k) (s k) (hrs k) x (hmem k) n rfl hn

end E671Estimate
