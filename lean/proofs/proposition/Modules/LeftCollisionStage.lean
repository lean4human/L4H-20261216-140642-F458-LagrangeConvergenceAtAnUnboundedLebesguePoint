import CollisionLayout

namespace E671Estimate

/-- Construct a finite collision block whenever the prescribed disjoint
centers lie in the left interval and each row has two spare columns. -/
theorem left_collision_stage {κ β : Type*} [Fintype κ] [Fintype β] [DecidableEq κ]
    (sizes : κ → ℕ) (hsizes : ∀ e, Fintype.card β + 2 ≤ sizes e)
    (a b : κ → ℝ) (hab : ∀ e, a e ≠ b e) {A : ℝ} (hA : 0 ≤ A)
    (centers lower upper : β → ℝ) (selected : β → κ)
    (hcenter : Function.Injective centers)
    (hinside : ∀ i, centers i ∈ Set.Icc (-3/4 : ℝ) (-1/4))
    (hcell : ∀ i, centers i ∈ Set.Ioo (lower i) (upper i))
    {ε ρ : ℝ} (hε : 0 < ε) (hρ : 0 < ρ) :
    ∃ (t : ℝ) (rows : (e : κ) → Fin (sizes e) → E671Interval)
      (sampleR sampleS : (e : κ) → Fin (sizes e)) (l u : β → ℝ),
      t ≠ 0 ∧ (∀ e, StrictMono (fun i ↦ (rows e i : ℝ))) ∧
      (∀ e, (rows e (sampleR e) : ℝ) = 1/2 + t*a e ∧
        (rows e (sampleS e) : ℝ) = 1/2 + t*b e) ∧
      ∀ i, l i < centers i ∧ centers i < u i ∧ Set.Icc (l i) (u i) ⊆ Set.Ioo (lower i) (upper i) ∧
        ∀ x : E671Interval, (x : ℝ) ∈ Set.Icc (l i) (u i) →
          A < e671Lebesgue (rows (selected i)) x ∧
          (∀ e, e ≠ selected i → e671Lebesgue (rows e) x < 2) ∧
          ∀ (f : E671Interval → ℝ) (M : ℝ), (∀ y, |f y| ≤ M) →
            ∃ y : E671Interval, dist y x < ρ ∧
              |e671Interpolate (rows (selected i)) f x - f x| ≤
                A * |f (rows (selected i) (sampleR (selected i))) -
                  f (rows (selected i) (sampleS (selected i)))| + ε*M + |f y - f x| := by
  classical
  have hl (e : κ) := collision_layout centers hcenter hinside (sizes e) (hsizes e)
  choose positions r s column h using hl
  have hrs (e : κ) := (h e).1
  have hR (e : κ) := (h e).2.1
  have hS (e : κ) := (h e).2.2.1
  have hu (e : κ) := (h e).2.2.2.1
  have hi (e : κ) := (h e).2.2.2.2.1
  have hcolInj (e : κ) := (h e).2.2.2.2.2.1
  have hcol (e : κ) := (h e).2.2.2.2.2.2
  let hot (e : κ) (j : Fin (sizes e)) : Bool := decide (∃ i, column e i = j ∧ e = selected i)
  have hhot (e : κ) (i : β) : hot e (column e i) = true ↔ e = selected i := by
    simp only [hot, decide_eq_true_eq]
    constructor
    · rintro ⟨j,hj,he⟩
      obtain rfl := hcolInj e hj
      exact he
    · intro he
      exact ⟨i,rfl,he⟩
  obtain ⟨t,rows,R,S,l,u,ht,hsort,hsamples,hregions⟩ :=
    collision_stage sizes positions r s hrs a b hab hA hot
      (fun e ↦ (hR e).trans (hS e).symm) hu hi centers lower upper selected column hcell
      (fun e i ↦ (hcol e i).1) (fun e i ↦ (hcol e i).2) hhot hε hρ
  exact ⟨t,rows,R,S,l,u,ht,hsort,fun e ↦ by simpa only [hR e,hS e] using hsamples e,hregions⟩

end E671Estimate
