import Mathlib

abbrev E671Interval := Set.Icc (-1 : ℝ) 1

abbrev E671Rows := (n : ℕ) → Fin (n + 1) → E671Interval

def e671Interior (x : E671Interval) : Prop :=
  (x : ℝ) ∈ Set.Ioo (-1 : ℝ) 1

noncomputable def e671Lebesgue {n : ℕ}
    (row : Fin n → E671Interval) (x : E671Interval) : ℝ :=
  let nodes : Fin n → ℝ := fun i => (row i : ℝ)
  Finset.sum (Finset.univ : Finset (Fin n)) (fun i =>
    |(Lagrange.basis Finset.univ nodes i).eval (x : ℝ)|)

noncomputable def e671Interpolate {n : ℕ}
    (row : Fin n → E671Interval) (f : E671Interval → ℝ) (x : E671Interval) : ℝ :=
  let nodes : Fin n → ℝ := fun i => (row i : ℝ)
  (Lagrange.interpolate Finset.univ nodes (fun i => f (row i))).eval (x : ℝ)

/-- The Lebesgue functions exceed every bound arbitrarily far along the sequence. -/
def e671Unbounded (rows : E671Rows) (x : E671Interval) : Prop :=
  ∀ (M : ℝ) (N : ℕ), ∃ n : ℕ, N ≤ n ∧ M < e671Lebesgue (rows n) x

def e671Converges (rows : E671Rows) (f : E671Interval → ℝ) (x : E671Interval) : Prop :=
  Filter.Tendsto (fun n : ℕ => e671Interpolate (rows n) f x) Filter.atTop (nhds (f x))

def wishpool_target_prop : Prop :=
  ∃ rows : E671Rows,
    (∀ n, StrictMono (fun i => (rows n i : ℝ))) ∧
    ∀ f : E671Interval → ℝ, Continuous f →
      ∃ x : E671Interval, e671Interior x ∧
        e671Unbounded rows x ∧ e671Converges rows f x
