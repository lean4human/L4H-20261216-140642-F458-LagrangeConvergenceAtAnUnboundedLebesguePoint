import Mathlib

namespace E671Estimate

/-- Split an interval into finitely many pairwise disjoint open cells. -/
theorem split_open_cells {a b : ℝ} (hab : a < b) (n : ℕ) :
    ∃ l u : Fin n → ℝ, (∀ i, l i < u i ∧ Set.Ioo (l i) (u i) ⊆ Set.Ioo a b) ∧
      Pairwise fun i j ↦ Disjoint (Set.Ioo (l i) (u i)) (Set.Ioo (l j) (u j)) := by
  let d : ℝ := (b-a)/((n : ℝ)+1)
  have hden : 0 < (n : ℝ)+1 := by positivity
  have hd : 0 < d := div_pos (sub_pos.mpr hab) hden
  have hlen : ((n : ℝ)+1)*d = b-a := by
    dsimp [d]
    field_simp [hden.ne']
  let l : Fin n → ℝ := fun i ↦ a + (i.val : ℝ)*d
  let u : Fin n → ℝ := fun i ↦ a + ((i.val : ℝ)+1)*d
  refine ⟨l,u,fun i ↦ ⟨?_,?_⟩,?_⟩
  · dsimp [l,u]
    nlinarith
  · intro x hx
    have hli : a ≤ l i := le_add_of_nonneg_right (mul_nonneg (by positivity) hd.le)
    have hval : (i.val : ℝ)+1 ≤ (n : ℝ)+1 := by exact_mod_cast Nat.add_le_add_right i.isLt.le 1
    have hUi : u i ≤ b := by
      have hm := mul_le_mul_of_nonneg_right hval hd.le
      dsimp [u]
      linarith
    exact ⟨hli.trans_lt hx.1,hx.2.trans_le hUi⟩
  · intro i j hij
    have horder {i j : Fin n} (h : i < j) : u i ≤ l j := by
      have hv : (i.val : ℝ)+1 ≤ j.val := by exact_mod_cast Nat.succ_le_of_lt h
      dsimp [u,l]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hv hd.le)
    apply Set.disjoint_left.mpr
    intro x hx hy
    rcases lt_or_gt_of_ne hij with h | h
    · exact (hx.2.trans_le (horder h)).not_ge hy.1.le
    · exact (hy.2.trans_le (horder h)).not_ge hx.1.le

end E671Estimate
