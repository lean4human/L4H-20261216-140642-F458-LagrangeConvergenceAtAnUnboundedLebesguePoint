import StageIndices
import IntervalCells

namespace E671Estimate

structure StageRegions (k : ℕ) where
  lower : StageIndex k → ℝ
  upper : StageIndex k → ℝ
  proper : ∀ i, lower i < upper i
  placed : ∀ i, Set.Icc (lower i) (upper i) ⊆ Set.Icc (-3/4 : ℝ) (-1/4)
  separate : Pairwise fun i j ↦ Disjoint (Set.Icc (lower i) (upper i)) (Set.Icc (lower j) (upper j))

noncomputable def initialRegions : StageRegions 0 where
  lower := fun _ ↦ -3/4
  upper := fun _ ↦ -1/4
  proper := fun _ ↦ by norm_num
  placed := fun _ ↦ Set.Subset.rfl
  separate := by
    let : Subsingleton (StageIndex 0) := inferInstanceAs (Subsingleton Unit)
    exact fun i j h ↦ (h (Subsingleton.elim i j)).elim

theorem choose_stage_cells (k : ℕ) (regions : StageRegions k) :
    ∃ (l u center : StageIndex k × SamplePair k → ℝ),
      Function.Injective center ∧
      (∀ i, center i ∈ Set.Ioo (l i) (u i)) ∧
      (∀ i, Set.Ioo (l i) (u i) ⊆ Set.Icc (regions.lower i.1) (regions.upper i.1)) ∧
      Pairwise fun i j ↦ Disjoint (Set.Ioo (l i) (u i)) (Set.Ioo (l j) (u j)) := by
  have hcells (i : StageIndex k) :=
    split_open_cells (regions.proper i) (stageWidth k)
  choose lo up hsub hsep using hcells
  let l (i : StageIndex k × SamplePair k) := lo i.1 (pairRank k i.2)
  let u (i : StageIndex k × SamplePair k) := up i.1 (pairRank k i.2)
  let center (i : StageIndex k × SamplePair k) := (l i+u i)/2
  have hcent (i : StageIndex k × SamplePair k) : center i ∈ Set.Ioo (l i) (u i) := by
    have h : l i < u i := (hsub i.1 (pairRank k i.2)).1
    exact ⟨by dsimp [center]; linarith,by dsimp [center]; linarith⟩
  have hpar (i : StageIndex k × SamplePair k) :
      Set.Ioo (l i) (u i) ⊆ Set.Icc (regions.lower i.1) (regions.upper i.1) :=
    (hsub i.1 (pairRank k i.2)).2.trans Set.Ioo_subset_Icc_self
  have hdist : Pairwise fun i j : StageIndex k × SamplePair k ↦
      Disjoint (Set.Ioo (l i) (u i)) (Set.Ioo (l j) (u j)) := by
    rintro ⟨i,e⟩ ⟨j,f⟩ h
    by_cases hp : i = j
    · subst j
      have hef : e ≠ f := fun he ↦ h (by rw [he])
      exact hsep i ((pairRank k).injective.ne hef)
    · exact Disjoint.mono (hpar (i,e)) (hpar (j,f)) (regions.separate hp)
  refine ⟨l,u,center,?_,hcent,hpar,hdist⟩
  intro i j h
  by_contra hne
  exact Set.disjoint_left.mp (hdist hne) (hcent i) (h ▸ hcent j)

end E671Estimate
