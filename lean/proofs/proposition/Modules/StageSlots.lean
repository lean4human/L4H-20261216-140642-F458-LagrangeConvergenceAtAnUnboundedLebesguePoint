import StageIndices

namespace E671Estimate

noncomputable def paddingCount (k : ℕ) : ℕ := firstStageRow k - stageStart k

noncomputable def paddingRow (k : ℕ) (i : Fin (paddingCount k)) : ℕ :=
  stageStart k + i.val

inductive StageSlot (k : ℕ)
  | padding (i : Fin (paddingCount k))
  | selected (e : SamplePair k)

noncomputable def StageSlot.index {k : ℕ} : StageSlot k → ℕ
  | .padding i => paddingRow k i
  | .selected e => selectedRow k e

theorem stage_boundary_le_first (k : ℕ) : stageStart k ≤ firstStageRow k := le_max_left _ _

theorem stage_end_eq (k : ℕ) : stageStart (k+1) = firstStageRow k + stageWidth k := rfl

theorem padding_lt_first {k : ℕ} (i : Fin (paddingCount k)) :
    paddingRow k i < firstStageRow k := by
  have hi := i.isLt
  have hs := stage_boundary_le_first k
  unfold paddingCount at hi
  unfold paddingRow
  omega

theorem first_le_selected (k : ℕ) (e : SamplePair k) : firstStageRow k ≤ selectedRow k e :=
  Nat.le_add_right _ _

theorem StageSlot.index_injective (k : ℕ) : Function.Injective (@StageSlot.index k) := by
  intro a b h
  cases a with
  | padding i =>
    cases b with
    | padding j =>
      congr 1
      exact Fin.ext (Nat.add_left_cancel h)
    | selected e =>
      change paddingRow k i = selectedRow k e at h
      exact False.elim ((padding_lt_first i).not_ge ((first_le_selected k e).trans_eq h.symm))
  | selected e =>
    cases b with
    | padding i =>
      change selectedRow k e = paddingRow k i at h
      exact False.elim ((padding_lt_first i).not_ge ((first_le_selected k e).trans_eq h))
    | selected f =>
      congr 1
      apply (pairRank k).injective
      exact Fin.ext (Nat.add_left_cancel h)

theorem slot_of_row {k n : ℕ} (h : stageOfRow n = k) :
    ∃ slot : StageSlot k, slot.index = n := by
  have hb : stageStart k ≤ n ∧ n < stageStart (k+1) :=
    (stageOf_eq_iff stageMinimum stageWidth stageWidth_pos n k).mp h
  by_cases hlt : n < firstStageRow k
  · let i : Fin (paddingCount k) := ⟨n-stageStart k,by unfold paddingCount; omega⟩
    refine ⟨.padding i,?_⟩
    change stageStart k + (n-stageStart k) = n
    omega
  · have hup : n < firstStageRow k + stageWidth k := (stage_end_eq k) ▸ hb.2
    let i : Fin (stageWidth k) := ⟨n-firstStageRow k,by omega⟩
    let e := (pairRank k).symm i
    refine ⟨.selected e,?_⟩
    change firstStageRow k + (pairRank k ((pairRank k).symm i)).val = n
    rw [Equiv.apply_symm_apply]
    change firstStageRow k + (n-firstStageRow k) = n
    omega

theorem slot_stage {k : ℕ} (slot : StageSlot k) : stageOfRow slot.index = k := by
  cases slot with
  | padding i =>
    apply (stageOf_eq_iff stageMinimum stageWidth stageWidth_pos _ _).mpr
    refine ⟨Nat.le_add_right _ _,?_⟩
    change paddingRow k i < stageStart (k+1)
    rw [stage_end_eq]
    exact (padding_lt_first i).trans_le (Nat.le_add_right _ _)
  | selected e => exact (selected_stage k e).1

end E671Estimate
