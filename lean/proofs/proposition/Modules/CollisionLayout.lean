import CollisionStage

namespace E671Estimate

private theorem left_nodes {β : Type*} [Fintype β] (centers : β → ℝ)
    (hinside : ∀ i, centers i ∈ Set.Icc (-3/4 : ℝ) (-1/4)) (m : ℕ)
    (hm : Fintype.card β ≤ m) :
    ∃ (v : Fin m → ℝ) (column : β → Fin m),
      Function.Injective v ∧ (∀ i, v i ∈ Set.Icc (-3/4 : ℝ) (-1/4)) ∧
      ∀ i, v (column i) = centers i := by
  classical
  let norm (x : ℝ) := 4*(x+1/2)
  let nodes := Finset.univ.image (norm ∘ centers)
  have hc : nodes.card ≤ m :=
    (Finset.card_image_le (s := Finset.univ) (f := norm ∘ centers)).trans (by simpa using hm)
  have hnodes : ↑nodes ⊆ E671Interval := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    have hi := hinside i
    change -1 ≤ norm (centers i) ∧ norm (centers i) ≤ 1
    exact ⟨by dsimp [norm]; linarith [hi.1],by dsimp [norm]; linarith [hi.2]⟩
  obtain ⟨row,hs,hrange⟩ := complete_sorted_row nodes m hc hnodes
    (by norm_num : (-1 : ℝ) < 1) Set.Ioo_subset_Icc_self
  let v (i : Fin m) : ℝ := (row i : ℝ)/4 - 1/2
  have hmem (i : β) : ∃ j : Fin m, v j = centers i := by
    have hn : norm (centers i) ∈ nodes := Finset.mem_image_of_mem _ (Finset.mem_univ i)
    obtain ⟨j,hj⟩ := hrange hn
    change (row j : ℝ) = norm (centers i) at hj
    exact ⟨j,by dsimp [v,norm] at *; linarith⟩
  choose column hcol using hmem
  refine ⟨v,column,?_,?_,hcol⟩
  · intro i j h
    apply hs.injective
    dsimp [v] at h
    linarith
  · intro i
    have h := (row i).property
    exact ⟨by dsimp [v]; linarith [h.1],by dsimp [v]; linarith [h.2]⟩

/-- Every finite list of distinct left-hand centers fits in a row with two
extra sample columns that initially coincide at one half. -/
theorem collision_layout {β : Type*} [Fintype β] (centers : β → ℝ)
    (hcenters : Function.Injective centers)
    (hinside : ∀ i, centers i ∈ Set.Icc (-3/4 : ℝ) (-1/4))
    (m : ℕ) (hm : Fintype.card β + 2 ≤ m) :
    ∃ (positions : Fin m → ℝ) (r s : Fin m) (column : β → Fin m),
      r ≠ s ∧ positions r = 1/2 ∧ positions s = 1/2 ∧
      (∀ i j, i ≠ j → positions i = positions j → (i = r ∧ j = s) ∨ (i = s ∧ j = r)) ∧
      (∀ i, positions i ∈ Set.Ioo (-1 : ℝ) 1) ∧ Function.Injective column ∧
      ∀ i, positions (column i) = centers i ∧ column i ≠ r ∧ column i ≠ s := by
  have hcount : Fintype.card β ≤ m-2 := by omega
  obtain ⟨v,col,hv,hleft,hcol⟩ := left_nodes centers hinside (m-2) hcount
  have hsum : 2 + (m-2) = m := by omega
  let p : Fin 2 ⊕ Fin (m-2) ≃ Fin m := finSumFinEquiv.trans (finCongr hsum)
  let r := p (Sum.inl 0)
  let s := p (Sum.inl 1)
  let col' (i : β) := p (Sum.inr (col i))
  let F : Fin 2 ⊕ Fin (m-2) → ℝ := Sum.elim (fun _ ↦ 1/2) v
  let positions := F ∘ p.symm
  have hnot (i : Fin (m-2)) : v i ≠ 1/2 := by
    have h := (hleft i).2
    linarith
  refine ⟨positions,r,s,col',?_,?_,?_,?_,?_,?_,?_⟩
  · intro h
    have he := p.injective h
    simp at he
  · simp [positions,F,r]
  · simp [positions,F,s]
  · intro i j hne h
    obtain ⟨i',rfl⟩ := p.surjective i
    obtain ⟨j',rfl⟩ := p.surjective j
    simp [positions] at h
    cases i' with
    | inl a =>
      cases j' with
      | inl b =>
        fin_cases a <;> fin_cases b <;> simp_all [r,s]
      | inr k =>
        exact False.elim (hnot k (by simpa [F] using h.symm))
    | inr k =>
      cases j' with
      | inl a =>
        exact False.elim (hnot k (by simpa [F] using h))
      | inr l =>
        exact False.elim (hne (congrArg (fun i ↦ p (Sum.inr i)) (hv (by simpa [F] using h))))
  · intro i
    obtain ⟨k,rfl⟩ := p.surjective i
    cases k with
    | inl i => norm_num [positions,F]
    | inr i =>
      have h := hleft i
      simpa [positions,F] using (show v i ∈ Set.Ioo (-1 : ℝ) 1 from
        ⟨by linarith [h.1],by linarith [h.2]⟩)
  · intro i j h
    apply hcenters
    have hi : positions (col' i) = centers i := by simpa [positions,F,col'] using hcol i
    have hj : positions (col' j) = centers j := by simpa [positions,F,col'] using hcol j
    exact hi.symm.trans ((congrArg positions h).trans hj)
  · intro i
    refine ⟨by simpa [positions,F,col'] using hcol i, ?_, ?_⟩
    · intro h
      have he := p.injective h
      simp at he
    · intro h
      have he := p.injective h
      simp at he

end E671Estimate
