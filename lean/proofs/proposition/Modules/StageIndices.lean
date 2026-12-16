import ProtectedIntervals
import RowSchedule

namespace E671Estimate

abbrev SamplePair (k : ℕ) := {ij : Samples k × Samples k // ij.1 < ij.2}

theorem sample_pair_nonempty (k : ℕ) : Nonempty (SamplePair k) := by
  have hsize : 1 < (k+1)^2+2 := by omega
  let i : Samples k := ⟨0, by omega⟩
  let j : Samples k := ⟨1, hsize⟩
  exact ⟨⟨(i,j), show (0 : ℕ) < 1 by omega⟩⟩

theorem each_sample_appears (k : ℕ) (i : Samples k) :
    ∃ e : SamplePair k, i = e.val.1 ∨ i = e.val.2 := by
  have hsize : 1 < (k+1)^2+2 := by omega
  let j : Samples k := ⟨1,hsize⟩
  by_cases hi : i = 0
  · have h : (0 : Samples k) < j := by
      change (0 : ℕ) < 1
      omega
    exact ⟨⟨(0,j),h⟩,Or.inl hi⟩
  · exact ⟨⟨(0,i),Fin.pos_iff_ne_zero.mpr hi⟩,Or.inr rfl⟩

def StageIndex : ℕ → Type
  | 0 => Unit
  | k+1 => StageIndex k × SamplePair k

noncomputable instance stageIndexFintype (k : ℕ) : Fintype (StageIndex k) := by
  induction k with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ k ih =>
    haveI : Fintype (StageIndex k) := ih
    exact inferInstanceAs (Fintype (StageIndex k × SamplePair k))

noncomputable def stageWidth (k : ℕ) : ℕ := Fintype.card (SamplePair k)

theorem stageWidth_pos (k : ℕ) : 0 < stageWidth k := by
  exact Fintype.card_pos_iff.mpr (sample_pair_nonempty k)

noncomputable def stageMinimum (k : ℕ) : ℕ := Fintype.card (StageIndex (k+1)) + 2

noncomputable def firstStageRow (k : ℕ) : ℕ := firstAssigned stageMinimum stageWidth k

noncomputable def stageStart (k : ℕ) : ℕ := rowBoundary stageMinimum stageWidth k

noncomputable def stageOfRow (n : ℕ) : ℕ := stageOf stageMinimum stageWidth stageWidth_pos n

noncomputable def pairRank (k : ℕ) : SamplePair k ≃ Fin (stageWidth k) :=
  Fintype.equivFin _

noncomputable def selectedRow (k : ℕ) (e : SamplePair k) : ℕ :=
  firstStageRow k + (pairRank k e).val

theorem parents_fit_padding (k : ℕ) :
    Fintype.card (StageIndex k) ≤ stageStart k + 1 := by
  cases k with
  | zero => decide
  | succ k =>
    change Fintype.card (StageIndex (k+1)) ≤
      max (stageStart k) (stageMinimum k) + stageWidth k + 1
    have h := le_max_right (stageStart k) (stageMinimum k)
    dsimp [stageMinimum] at h ⊢
    omega

theorem children_fit_selected (k : ℕ) (e : SamplePair k) :
    Fintype.card (StageIndex (k+1)) + 2 ≤ selectedRow k e + 1 := by
  have h := (assigned_row stageMinimum stageWidth stageWidth_pos k (pairRank k e)).2
  exact ((le_max_right k (stageMinimum k)).trans h).trans (Nat.le_succ _)

theorem selected_stage (k : ℕ) (e : SamplePair k) :
    stageOfRow (selectedRow k e) = k ∧ k ≤ selectedRow k e := by
  have h := assigned_row stageMinimum stageWidth stageWidth_pos k (pairRank k e)
  exact ⟨h.1,(le_max_left _ _).trans h.2⟩

end E671Estimate
