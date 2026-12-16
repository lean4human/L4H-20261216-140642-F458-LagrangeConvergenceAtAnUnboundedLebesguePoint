import StageRegions
import StageSlots
import LeftCollisionStage
import PaddingBlocks

namespace E671Estimate

structure BuiltStage (k : ℕ) (regions : StageRegions k) where
  next : StageRegions (k+1)
  rows : (slot : StageSlot k) → Fin (slot.index+1) → E671Interval
  samples : Samples k → E671Interval
  sorted : ∀ slot, StrictMono (fun i ↦ (rows slot i : ℝ))
  nested : ∀ (i : StageIndex k) (e : SamplePair k),
    Set.Icc (next.lower (i,e)) (next.upper (i,e)) ⊆ Set.Icc (regions.lower i) (regions.upper i)
  large : ∀ (i : StageIndex k) (e : SamplePair k) (x : E671Interval),
    (x : ℝ) ∈ Set.Icc (next.lower (i,e)) (next.upper (i,e)) →
      (k : ℝ)+1 ≤ e671Lebesgue (rows (.selected e)) x
  ordinary : ∀ (i : StageIndex k) (e : SamplePair k) (x : E671Interval),
    (x : ℝ) ∈ Set.Icc (next.lower (i,e)) (next.upper (i,e)) →
      ∀ slot : StageSlot k, slot ≠ .selected e → e671Lebesgue (rows slot) x ≤ 2
  error : ∀ (i : StageIndex k) (e : SamplePair k) (x : E671Interval),
    (x : ℝ) ∈ Set.Icc (next.lower (i,e)) (next.upper (i,e)) →
      ∀ (f : E671Interval → ℝ) (M : ℝ), (∀ z, |f z| ≤ M) →
        ∃ y : E671Interval, dist y x ≤ 1/((k : ℝ)+1) ∧
          |e671Interpolate (rows (.selected e)) f x - f x| ≤
            ((k : ℝ)+1)*|f (samples e.val.1) - f (samples e.val.2)| +
              M/((k : ℝ)+1) + |f y - f x|

theorem build_stage (k : ℕ) (regions : StageRegions k) : Nonempty (BuiltStage k regions) := by
  classical
  let padSize (i : Fin (paddingCount k)) := paddingRow k i + 1
  have hPad (i : Fin (paddingCount k)) : Fintype.card (StageIndex k) ≤ padSize i := by
    have h := parents_fit_padding k
    dsimp [padSize,paddingRow]
    omega
  have hLeft : Set.Icc (-3/4 : ℝ) (-1/4) ⊆ E671Interval := by
    intro x hx
    exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
  obtain ⟨padded,lo,up,hPadSort,hShrunk⟩ := padding_block regions.lower regions.upper regions.proper
    (fun i ↦ Set.Ioo_subset_Icc_self.trans ((regions.placed i).trans hLeft)) padSize hPad
  let shrunk : StageRegions k := {
    lower := lo
    upper := up
    proper := fun i ↦ (hShrunk i).1
    placed := fun i ↦ (hShrunk i).2.1.trans (regions.placed i)
    separate := fun i j h ↦ Disjoint.mono (hShrunk i).2.1 (hShrunk j).2.1 (regions.separate h) }
  obtain ⟨cellL,cellU,centers,hcenters,hcell,hParent,hDistinct⟩ := choose_stage_cells k shrunk
  let size (e : SamplePair k) := selectedRow k e + 1
  let a (e : SamplePair k) : ℝ := e.val.1.val
  let b (e : SamplePair k) : ℝ := e.val.2.val
  have hab (e : SamplePair k) : a e ≠ b e := by
    have h : e.val.1.val < e.val.2.val := e.property
    apply ne_of_lt
    change (e.val.1.val : ℝ) < (e.val.2.val : ℝ)
    exact_mod_cast h
  have hcenter (i : StageIndex k × SamplePair k) : centers i ∈ Set.Icc (-3/4 : ℝ) (-1/4) :=
    shrunk.placed i.1 (hParent i (hcell i))
  let scale : ℝ := (k : ℝ)+1
  have hscale : 0 < scale := by dsimp [scale]; positivity
  have hrecip : 0 < 1/scale := one_div_pos.mpr hscale
  obtain ⟨t,assigned,R,S,l,u,_,hAssignedSort,hSamples,hIntervals⟩ :=
    left_collision_stage size (children_fit_selected k) a b hab hscale.le centers cellL cellU
      (fun i : StageIndex k × SamplePair k ↦ i.2) hcenters hcenter hcell hrecip hrecip
  let next : StageRegions (k+1) := {
    lower := l
    upper := u
    proper := fun i ↦ (hIntervals i).1.trans (hIntervals i).2.1
    placed := fun i ↦ (hIntervals i).2.2.1.trans ((hParent i).trans (shrunk.placed i.1))
    separate := fun i j h ↦ Disjoint.mono (hIntervals i).2.2.1 (hIntervals j).2.2.1 (hDistinct h) }
  have hvalue (i : Samples k) : 1/2 + t * (i.val : ℝ) ∈ E671Interval := by
    obtain ⟨e,h⟩ := each_sample_appears k i
    rcases h with rfl | rfl
    · rw [← show (assigned e (R e) : ℝ) = 1/2 + t*(e.val.1.val : ℝ) from (hSamples e).1]
      exact (assigned e (R e)).property
    · rw [← show (assigned e (S e) : ℝ) = 1/2 + t*(e.val.2.val : ℝ) from (hSamples e).2]
      exact (assigned e (S e)).property
  let samples (i : Samples k) : E671Interval := ⟨1/2+t*(i.val : ℝ),hvalue i⟩
  have hR (e : SamplePair k) : assigned e (R e) = samples e.val.1 := Subtype.ext (hSamples e).1
  have hS (e : SamplePair k) : assigned e (S e) = samples e.val.2 := Subtype.ext (hSamples e).2
  let allRows : (slot : StageSlot k) → Fin (slot.index+1) → E671Interval
    | .padding i => padded i
    | .selected e => assigned e
  have hsorted (slot : StageSlot k) : StrictMono (fun i ↦ (allRows slot i : ℝ)) := by
    cases slot with
    | padding i => exact hPadSort i
    | selected e => exact hAssignedSort e
  have hnest (i : StageIndex k) (e : SamplePair k) :
      Set.Icc (next.lower (i,e)) (next.upper (i,e)) ⊆ Set.Icc (regions.lower i) (regions.upper i) :=
    (hIntervals (i,e)).2.2.1.trans ((hParent (i,e)).trans (hShrunk i).2.1)
  refine ⟨⟨next,allRows,samples,hsorted,hnest,?_,?_,?_⟩⟩
  · intro i e x hx
    exact ((hIntervals (i,e)).2.2.2 x hx).1.le
  · intro i e x hx slot hne
    cases slot with
    | padding j =>
      have hmem := hParent (i,e) ((hIntervals (i,e)).2.2.1 hx)
      exact ((hShrunk i).2.2 j x hmem).le
    | selected f =>
      have hfe : f ≠ e := fun h ↦ hne (congrArg StageSlot.selected h)
      exact (((hIntervals (i,e)).2.2.2 x hx).2.1 f hfe).le
  · intro i e x hx f M hf
    obtain ⟨y,hy,herr⟩ := ((hIntervals (i,e)).2.2.2 x hx).2.2 f M hf
    refine ⟨y,hy.le,?_⟩
    rw [hR,hS] at herr
    have hmul : (1/scale)*M = M/scale := by ring
    rw [hmul] at herr
    exact herr

end E671Estimate
