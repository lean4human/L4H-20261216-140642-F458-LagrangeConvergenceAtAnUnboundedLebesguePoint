import CollisionIntervals

namespace E671Estimate

theorem collision_stage {κ β : Type*} [Fintype κ] [DecidableEq κ]
    (sizes : κ → ℕ) (positions : (e : κ) → Fin (sizes e) → ℝ)
    (r s : (e : κ) → Fin (sizes e)) (hrs : ∀ e, r e ≠ s e)
    (a b : κ → ℝ) (hab : ∀ e, a e ≠ b e) {A : ℝ} (hA : 0 ≤ A)
    (hot : (e : κ) → Fin (sizes e) → Bool) (hpair : ∀ e, positions e (r e) = positions e (s e))
    (hunique : ∀ e i j, i ≠ j → positions e i = positions e j →
      (i = r e ∧ j = s e) ∨ (i = s e ∧ j = r e))
    (hinside : ∀ e i, positions e i ∈ Set.Ioo (-1 : ℝ) 1)
    (centers lower upper : β → ℝ) (selected : β → κ)
    (column : (e : κ) → β → Fin (sizes e))
    (hcenter : ∀ i, centers i ∈ Set.Ioo (lower i) (upper i))
    (hplace : ∀ e i, positions e (column e i) = centers i)
    (hcol : ∀ e i, column e i ≠ r e ∧ column e i ≠ s e)
    (hselected : ∀ e i, hot e (column e i) = true ↔ e = selected i)
    {ε ρ : ℝ} (hε : 0 < ε) (hρ : 0 < ρ) :
    ∃ (t : ℝ) (rows : (e : κ) → Fin (sizes e) → E671Interval)
      (sampleR sampleS : (e : κ) → Fin (sizes e)) (l u : β → ℝ),
      t ≠ 0 ∧ (∀ e, StrictMono (fun i ↦ (rows e i : ℝ))) ∧
      (∀ e, (rows e (sampleR e) : ℝ) = positions e (r e) + t*a e ∧
        (rows e (sampleS e) : ℝ) = positions e (s e) + t*b e) ∧
      ∀ i, l i < centers i ∧ centers i < u i ∧ Set.Icc (l i) (u i) ⊆ Set.Ioo (lower i) (upper i) ∧
        ∀ x : E671Interval, (x : ℝ) ∈ Set.Icc (l i) (u i) →
          A < e671Lebesgue (rows (selected i)) x ∧
          (∀ e, e ≠ selected i → e671Lebesgue (rows e) x < 2) ∧
          ∀ (f : E671Interval → ℝ) (M : ℝ), (∀ y, |f y| ≤ M) →
            ∃ y : E671Interval, dist y x < ρ ∧
              |e671Interpolate (rows (selected i)) f x - f x| ≤
                A * |f (rows (selected i) (sampleR (selected i))) -
                  f (rows (selected i) (sampleS (selected i)))| + ε*M + |f y - f x| := by
  obtain ⟨t,rows,p,ht,hrows⟩ := sorted_collision_block sizes positions r s hrs a b hab hA hot
    hpair hunique hinside hε hρ
  let R := fun e ↦ (p e).symm (r e)
  let S := fun e ↦ (p e).symm (s e)
  let J (i : β) := (p (selected i)).symm (column (selected i) i)
  have hcenterConditions (i : β) :
      ∃ l u : ℝ, l < centers i ∧ centers i < u ∧
        Set.Icc l u ⊆ Set.Ioo (lower i) (upper i) ∧
        ∀ x ∈ Set.Icc l u,
          coefficientDeviation (rows (selected i)) (R (selected i)) (S (selected i)) (J i)
            A x < ε ∧
          A < lebesgueOnReal (rows (selected i)) x ∧ |(rows (selected i) (J i) : ℝ)-x| < ρ ∧
          ∀ e, e ≠ selected i → lebesgueOnReal (rows e) x < 2 := by
    have hhot (e : κ) := (hrows e).2.2.2 (column e i) (hcol e i).1 (hcol e i).2
    have ⟨hd,hm,hn⟩ := (hhot (selected i)).1 ((hselected (selected i) i).2 rfl)
    have hc (e : κ) (he : e ≠ selected i) : lebesgueOnReal (rows e) (centers i) < 2 := by
      have hfalse : hot e (column e i) = false := Bool.eq_false_iff.mpr
        (fun ht ↦ he ((hselected e i).1 ht))
      have h₁ := (hhot e).2 hfalse
      rw [hplace e i] at h₁
      rw [h₁]
      norm_num
    rw [hplace (selected i) i] at hd hm hn
    exact collision_child_interval sizes rows (selected i) (R (selected i)) (S (selected i)) (J i)
      (hcenter i) hd hm hn hc
  choose l u hregions using hcenterConditions
  refine ⟨t,rows,R,S,l,u,ht,fun e ↦ (hrows e).1,
    fun e ↦ ⟨(hrows e).2.1,(hrows e).2.2.1⟩,?_⟩
  intro i
  obtain ⟨hl,hu,hsub,hregion⟩ := hregions i
  refine ⟨hl,hu,hsub,fun x hx ↦ ?_⟩
  obtain ⟨hd,hm,hn,hc⟩ := hregion x hx
  refine ⟨hm,hc,fun f M hvalues ↦ ?_⟩
  let y := rows (selected i) (J i)
  refine ⟨y,?_,?_⟩
  · change dist (y : ℝ) (x : ℝ) < ρ
    simpa only [Real.dist_eq] using hn
  · exact error_from_pair_coefficients (rows (selected i)) (R (selected i)) (S (selected i))
      (J i) x f hA ((abs_nonneg (f x)).trans (hvalues x))
      (fun k ↦ hvalues (rows (selected i) k)) le_rfl hd.le

end E671Estimate
