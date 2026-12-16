import PaddingRows

namespace E671Estimate

theorem padding_row {κ : Type*} [Fintype κ] (l u : κ → ℝ)
    (hnontrivial : ∀ k, l k < u k) (hinside : ∀ k, Set.Ioo (l k) (u k) ⊆ E671Interval)
    (m : ℕ) (hm : Fintype.card κ ≤ m) :
    ∃ (row : Fin m → E671Interval) (l' u' : κ → ℝ),
      StrictMono (fun i ↦ (row i : ℝ)) ∧ ∀ k, l' k < u' k ∧
        Set.Icc (l' k) (u' k) ⊆ Set.Ioo (l k) (u k) ∧
        ∀ x ∈ Set.Icc (l' k) (u' k), lebesgueOnReal row x < 2 := by
  classical
  let mid (k : κ) : ℝ := (l k + u k)/2
  let nodes := Finset.univ.image mid
  have hmids (k) : mid k ∈ Set.Ioo (l k) (u k) :=
    ⟨by dsimp [mid]; linarith [hnontrivial k],by dsimp [mid]; linarith [hnontrivial k]⟩
  have hnodes : ↑nodes ⊆ E671Interval := by
    intro x hx
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hx
    exact hinside k (hmids k)
  have hcard : nodes.card ≤ m :=
    (Finset.card_image_le (s := Finset.univ) (f := mid)).trans (by simpa using hm)
  have hmain : Set.Ioo (-1 : ℝ) 1 ⊆ E671Interval := Set.Ioo_subset_Icc_self
  obtain ⟨row,hsort,hrange⟩ := complete_sorted_row nodes m hcard hnodes (by norm_num) hmain
  have hforall : ∀ k : κ, ∃ a b : ℝ, a < b ∧ Set.Icc a b ⊆ Set.Ioo (l k) (u k) ∧
      ∀ x ∈ Set.Icc a b, lebesgueOnReal row x < 2 := by
    intro k
    obtain ⟨i, hi⟩ := hrange (Finset.mem_image_of_mem _ (Finset.mem_univ k))
    change (row i : ℝ) = mid k at hi
    exact shrink_at_node row hsort i (by rw [hi]; exact hmids k)
  choose l' u' h using hforall
  exact ⟨row,l',u',hsort,h⟩

theorem padding_block {κ : Type*} [Fintype κ] (l u : κ → ℝ)
    (hnontrivial : ∀ k, l k < u k) (hinside : ∀ k, Set.Ioo (l k) (u k) ⊆ E671Interval)
    {n : ℕ} (sizes : Fin n → ℕ) (hsize : ∀ i, Fintype.card κ ≤ sizes i) :
    ∃ (rows : (i : Fin n) → Fin (sizes i) → E671Interval) (l' u' : κ → ℝ),
      (∀ i, StrictMono (fun j ↦ (rows i j : ℝ))) ∧
        ∀ k, l' k < u' k ∧ Set.Icc (l' k) (u' k) ⊆ Set.Icc (l k) (u k) ∧
          ∀ i x, x ∈ Set.Icc (l' k) (u' k) → lebesgueOnReal (rows i) x < 2 := by
  induction n with
  | zero =>
    refine ⟨fun i ↦ i.elim0,l,u,fun i ↦ i.elim0,fun k ↦ ⟨hnontrivial k,Set.Subset.rfl,?_⟩⟩
    intro i
    exact i.elim0
  | succ n ih =>
    obtain ⟨rows,a,b,hrows,hprev⟩ := ih (sizes ∘ Fin.castSucc) (fun i ↦ hsize i.castSucc)
    have hinside' (k : κ) : Set.Ioo (a k) (b k) ⊆ E671Interval := by
      intro x hx
      have hA : l k ≤ a k := ((hprev k).2.1 (Set.left_mem_Icc.mpr (hprev k).1.le)).1
      have hB : b k ≤ u k := ((hprev k).2.1 (Set.right_mem_Icc.mpr (hprev k).1.le)).2
      exact hinside k ⟨hA.trans_lt hx.1,hx.2.trans_le hB⟩
    obtain ⟨row,a',b',hsort,hnew⟩ :=
      padding_row a b (fun k ↦ (hprev k).1) hinside' (sizes (Fin.last n)) (hsize (Fin.last n))
    let allRows : (i : Fin (n+1)) → Fin (sizes i) → E671Interval :=
      Fin.lastCases row rows
    refine ⟨allRows,a',b',?_,?_⟩
    · intro i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simpa [allRows] using hsort
      · simpa [allRows] using hrows j
    · intro k
      have hsub := (hnew k).2.1.trans Set.Ioo_subset_Icc_self
      refine ⟨(hnew k).1,hsub.trans (hprev k).2.1,?_⟩
      intro i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · intro x hx
        simpa [allRows] using (hnew k).2.2 x hx
      · intro x hx
        simpa [allRows] using (hprev k).2.2 j x (hsub hx)

end E671Estimate
