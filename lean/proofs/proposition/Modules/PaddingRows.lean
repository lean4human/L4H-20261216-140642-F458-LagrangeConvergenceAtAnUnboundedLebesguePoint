import InterpolationBounds

namespace E671Estimate

/-- A finite set of prescribed nodes extends to any larger row, with the
added nodes chosen in any chosen nonempty open subinterval. -/
theorem complete_sorted_row (nodes : Finset ℝ) (m : ℕ) (hm : nodes.card ≤ m)
    (hnodes : ↑nodes ⊆ E671Interval) {a b : ℝ} (hab : a < b)
    (hinside : Set.Ioo a b ⊆ E671Interval) :
    ∃ row : Fin m → E671Interval, StrictMono (fun i ↦ (row i : ℝ)) ∧
      ↑nodes ⊆ Set.range (fun i ↦ (row i : ℝ)) := by
  classical
  have hinfinite := (Set.Ioo_infinite hab).sdiff nodes.finite_toSet
  obtain ⟨extra, hextra, hcard⟩ := hinfinite.exists_subset_card_eq (m - nodes.card)
  let combined := nodes ∪ extra
  have hdisjoint : Disjoint nodes extra := by
    refine Finset.disjoint_left.mpr (fun x h₁ h₂ ↦ ?_)
    exact (hextra h₂).2 h₁
  have hcombined : combined.card = m := by
    dsimp [combined]
    rw [Finset.card_union_of_disjoint hdisjoint, hcard]
    omega
  let e := combined.orderEmbOfFin hcombined
  have hmem (i : Fin m) : e i ∈ E671Interval := by
    have he : e i ∈ combined := combined.orderEmbOfFin_mem hcombined i
    rcases Finset.mem_union.mp he with hn | hh
    · exact hnodes hn
    · exact hinside (hextra hh).1
  refine ⟨fun i ↦ ⟨e i,hmem i⟩, e.strictMono, ?_⟩
  change ↑nodes ⊆ Set.range e
  rw [Finset.range_orderEmbOfFin]
  exact fun _ hx ↦ Finset.mem_union_left _ hx

noncomputable def lebesgueOnReal {m : ℕ} (row : Fin m → E671Interval) (x : ℝ) : ℝ :=
  ∑ i, |(Lagrange.basis Finset.univ (fun j ↦ (row j : ℝ)) i).eval x|

theorem continuous_lebesgueOnReal {m : ℕ} (row : Fin m → E671Interval) :
    Continuous (lebesgueOnReal row) := by
  unfold lebesgueOnReal
  exact continuous_finsetSum _ (fun i _ ↦ by fun_prop)

/-- Around a node lying in an open interval one can retain a nondegenerate
closed interval where the Lebesgue function stays below two. -/
theorem shrink_at_node {m : ℕ} (row : Fin m → E671Interval)
    (hsort : StrictMono (fun i ↦ (row i : ℝ))) (i : Fin m)
    {a b : ℝ} (hi : (row i : ℝ) ∈ Set.Ioo a b) :
    ∃ u v : ℝ, u < v ∧ Set.Icc u v ⊆ Set.Ioo a b ∧
      ∀ x ∈ Set.Icc u v, lebesgueOnReal row x < 2 := by
  let t : ℝ := row i
  let U : Set ℝ := Set.Ioo a b ∩ (lebesgueOnReal row) ⁻¹' Set.Iio 2
  have hopen : IsOpen U := isOpen_Ioo.inter (isOpen_Iio.preimage (continuous_lebesgueOnReal row))
  have hmass : lebesgueOnReal row t = 1 := lebesgue_at_node row hsort i
  have ht : t ∈ U := ⟨hi, by show lebesgueOnReal row t < 2; rw [hmass]; norm_num⟩
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hopen t ht
  have hsub : Set.Icc (t-ε/2) (t+ε/2) ⊆ U := by
    intro x hx
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
  exact ⟨t-ε/2,t+ε/2,by linarith,fun _ hx ↦ (hsub hx).1,fun _ hx ↦ (hsub hx).2⟩

end E671Estimate
