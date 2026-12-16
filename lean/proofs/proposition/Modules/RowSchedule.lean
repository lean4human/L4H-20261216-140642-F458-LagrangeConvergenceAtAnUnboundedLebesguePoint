import Mathlib

namespace E671Estimate

open Filter

/-- The end of the preceding block. A block begins with any padding needed
to reach the minimum row size, followed by its assigned rows. -/
def rowBoundary (minimum width : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => max (rowBoundary minimum width k) (minimum k) + width k

def firstAssigned (minimum width : ℕ → ℕ) (k : ℕ) : ℕ :=
  max (rowBoundary minimum width k) (minimum k)

private theorem boundary_strict (minimum width : ℕ → ℕ) (hw : ∀ k, 0 < width k) :
    StrictMono (rowBoundary minimum width) := by
  apply strictMono_nat_of_lt_succ
  intro k
  rw [rowBoundary]
  exact (le_max_left _ _).trans_lt (Nat.lt_add_of_pos_right (hw k))

private theorem row_lt_some_boundary (minimum width : ℕ → ℕ) (hw : ∀ k, 0 < width k)
    (n : ℕ) : ∃ k, n < rowBoundary minimum width (k+1) := by
  refine ⟨n, ?_⟩
  exact Nat.lt_of_succ_le ((boundary_strict minimum width hw).le_apply (x := n+1))

noncomputable def stageOf (minimum width : ℕ → ℕ) (hw : ∀ k, 0 < width k)
    (n : ℕ) : ℕ :=
  Nat.find (row_lt_some_boundary minimum width hw n)

theorem stage_bounds (minimum width : ℕ → ℕ) (hw : ∀ k, 0 < width k) (n : ℕ) :
    rowBoundary minimum width (stageOf minimum width hw n) ≤ n ∧
      n < rowBoundary minimum width (stageOf minimum width hw n + 1) := by
  let k := stageOf minimum width hw n
  have hnext : n < rowBoundary minimum width (k+1) :=
    Nat.find_spec (row_lt_some_boundary minimum width hw n)
  refine ⟨?_, hnext⟩
  by_contra! h
  change n < rowBoundary minimum width k at h
  have hk : k ≠ 0 := fun he ↦ by simpa [he, rowBoundary] using h
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hk
  have hprev : m < k := by omega
  have hno := Nat.find_min (row_lt_some_boundary minimum width hw n) hprev
  exact hno (by simpa only [hm, Nat.succ_eq_add_one] using h)

theorem stageOf_eq_iff (minimum width : ℕ → ℕ) (hw : ∀ k, 0 < width k)
    (n k : ℕ) : stageOf minimum width hw n = k ↔
      rowBoundary minimum width k ≤ n ∧ n < rowBoundary minimum width (k+1) := by
  constructor
  · rintro rfl
    exact stage_bounds minimum width hw n
  · rintro ⟨hl, hu⟩
    have hs := stage_bounds minimum width hw n
    have hm := (boundary_strict minimum width hw).monotone
    rcases lt_trichotomy (stageOf minimum width hw n) k with h | h | h
    · exact False.elim ((hs.2.trans_le ((hm (by omega)).trans hl)).false)
    · exact h
    · exact False.elim ((hu.trans_le ((hm (by omega)).trans hs.1)).false)

theorem stageOf_tends (minimum width : ℕ → ℕ) (hw : ∀ k, 0 < width k) :
    Tendsto (stageOf minimum width hw) atTop atTop := by
  apply tendsto_atTop.mpr
  intro k
  filter_upwards [eventually_ge_atTop (rowBoundary minimum width k)] with n hn
  by_contra! hc
  have hnext := (stage_bounds minimum width hw n).2
  have hm := (boundary_strict minimum width hw).monotone (Nat.succ_le_of_lt hc)
  exact (hnext.trans_le (hm.trans hn)).false

theorem assigned_row (minimum width : ℕ → ℕ) (hw : ∀ k, 0 < width k)
    (k : ℕ) (i : Fin (width k)) :
    stageOf minimum width hw (firstAssigned minimum width k + i) = k ∧
      max k (minimum k) ≤ firstAssigned minimum width k + i := by
  have hfirst : rowBoundary minimum width k ≤ firstAssigned minimum width k :=
    le_max_left _ _
  have hmin : minimum k ≤ firstAssigned minimum width k := le_max_right _ _
  have hk : k ≤ rowBoundary minimum width k := (boundary_strict minimum width hw).le_apply
  constructor
  · apply (stageOf_eq_iff minimum width hw _ _).mpr
    constructor
    · omega
    · change firstAssigned minimum width k + i.val < firstAssigned minimum width k + width k
      have hi := i.isLt
      omega
  · exact (max_le (hk.trans hfirst) hmin).trans (Nat.le_add_right _ _)

end E671Estimate
