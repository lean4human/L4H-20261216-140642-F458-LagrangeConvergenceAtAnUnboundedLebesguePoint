import BuildStage

namespace E671Estimate

noncomputable def regionSequence : (k : ℕ) → StageRegions k
  | 0 => initialRegions
  | k+1 => (Classical.choice (build_stage k (regionSequence k))).next

noncomputable def stageData (k : ℕ) : BuiltStage k (regionSequence k) :=
  Classical.choice (build_stage k (regionSequence k))

theorem regionSequence_succ (k : ℕ) : regionSequence (k+1) = (stageData k).next := rfl

private noncomputable def addressIndex (a : (k : ℕ) × StageSlot k) : ℕ := a.2.index

private theorem address_bijective : Function.Bijective addressIndex := by
  constructor
  · rintro ⟨k,a⟩ ⟨l,b⟩ h
    change a.index = b.index at h
    have hk : k = l := (slot_stage a).symm.trans ((congrArg stageOfRow h).trans (slot_stage b))
    subst l
    have hab := StageSlot.index_injective k h
    subst b
    rfl
  · intro n
    obtain ⟨slot,h⟩ := slot_of_row (n := n) rfl
    exact ⟨⟨stageOfRow n,slot⟩,h⟩

private noncomputable def address : ((k : ℕ) × StageSlot k) ≃ ℕ :=
  Equiv.ofBijective addressIndex address_bijective

private noncomputable def localRow (a : (k : ℕ) × StageSlot k) :
    Fin (addressIndex a + 1) → E671Interval :=
  (stageData a.1).rows a.2

private theorem addressIndex_symm (n : ℕ) : addressIndex (address.symm n) = n :=
  address.apply_symm_apply n

noncomputable def allScheduledRows : E671Rows := fun n ↦
  cast (congrArg (fun m : ℕ ↦ Fin (m+1) → E671Interval) (addressIndex_symm n))
    (localRow (address.symm n))

private theorem cast_localRow {a b : (k : ℕ) × StageSlot k} (h : a = b) :
    cast (congrArg (fun m : ℕ ↦ Fin (m+1) → E671Interval) (congrArg addressIndex h))
      (localRow a) = localRow b := by
  subst b
  rfl

theorem allScheduledRows_at_slot {k : ℕ} (slot : StageSlot k) :
    allScheduledRows slot.index = (stageData k).rows slot := by
  have h (a : (k : ℕ) × StageSlot k) : allScheduledRows (addressIndex a) = localRow a :=
    cast_localRow (address.symm_apply_apply a)
  exact h ⟨k,slot⟩

theorem scheduledRows_sorted (n : ℕ) :
    StrictMono (fun i ↦ (allScheduledRows n i : ℝ)) := by
  obtain ⟨⟨k,slot⟩,hn⟩ := address_bijective.surjective n
  subst n
  change StrictMono (fun i ↦ (allScheduledRows slot.index i : ℝ))
  rw [allScheduledRows_at_slot]
  exact (stageData k).sorted slot

def asPair {k : ℕ} (i j : Samples k) (h : i ≠ j) : SamplePair k :=
  if hlt : i < j then ⟨(i,j),hlt⟩ else ⟨(j,i),lt_of_le_of_ne (le_of_not_gt hlt) h.symm⟩

theorem pair_absolute_difference {k : ℕ} (f : Samples k → ℝ)
    (i j : Samples k) (h : i ≠ j) :
    |f (asPair i j h).val.1 - f (asPair i j h).val.2| = |f i-f j| := by
  unfold asPair
  split
  · rfl
  · exact abs_sub_comm _ _

noncomputable def protected_interval_data : ProtectedIntervals where
  rows := allScheduledRows
  sorted := scheduledRows_sorted
  stage := stageOfRow
  stage_tends := stageOf_tends stageMinimum stageWidth stageWidth_pos
  samples := fun k ↦ (stageData k).samples
  State := StageIndex
  initial := ()
  child := fun _ i r s h ↦ (i, asPair r s h)
  regions := fun k i ↦ (fun x : E671Interval ↦ (x : ℝ)) ⁻¹'
    Set.Icc ((regionSequence k).lower i) ((regionSequence k).upper i)
  nonempty := by
    intro k i
    let R := regionSequence k
    have h := Set.left_mem_Icc.mpr (R.proper i).le
    have hl := R.placed i h
    have h₁ : R.lower i ∈ E671Interval := ⟨by linarith [hl.1],by linarith [hl.2]⟩
    exact ⟨⟨R.lower i,h₁⟩,h⟩
  closed := by intro k i; exact isClosed_Icc.preimage continuous_subtype_val
  inside := by
    intro x hx
    change (x : ℝ) ∈ Set.Icc (-3/4 : ℝ) (-1/4) at hx
    exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
  nested := by
    intro k i r s h x hx
    exact (stageData k).nested i (asPair r s h) hx
  selected := fun k i j h ↦ selectedRow k (asPair i j h)
  index_le := fun k i j h ↦ (selected_stage k (asPair i j h)).2
  large := by
    intro k i r s h x hx
    rw [← show (StageSlot.selected (asPair r s h)).index = selectedRow k (asPair r s h) from rfl,
      allScheduledRows_at_slot]
    exact (stageData k).large i (asPair r s h) x hx
  ordinary := by
    intro k i r s h x hx n hn hne
    obtain ⟨slot,rfl⟩ := slot_of_row hn
    rw [allScheduledRows_at_slot]
    apply (stageData k).ordinary i (asPair r s h) x hx slot
    exact fun hs ↦ hne (congrArg StageSlot.index hs)
  error := by
    intro k i r s h x hx f M hf
    obtain ⟨y,hy,herr⟩ := (stageData k).error i (asPair r s h) x hx f M hf
    refine ⟨y,hy,?_⟩
    rw [← show (StageSlot.selected (asPair r s h)).index = selectedRow k (asPair r s h) from rfl,
      allScheduledRows_at_slot]
    have heq := pair_absolute_difference (fun i ↦ f ((stageData k).samples i)) r s h
    rwa [heq] at herr

end E671Estimate
