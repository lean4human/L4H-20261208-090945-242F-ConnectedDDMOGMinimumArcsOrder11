import Mathlib

open scoped BigOperators

open Classical in
/-- The sum of incoming neighbor labels minus the sum of outgoing neighbor labels. -/
noncomputable def DDMOGOrder11.weight (D : Digraph (Fin 11)) (f : Fin 11 → ℤ)
    (v : Fin 11) : ℤ :=
  (∑ u, if u ∈ {u | D.Adj u v} then f u else 0) -
    (∑ u, if u ∈ {u | D.Adj v u} then f u else 0)

open Classical in
/-- The number of ordered adjacent pairs. -/
noncomputable def DDMOGOrder11.arcCount (D : Digraph (Fin 11)) : ℕ :=
  Fintype.card {e : Fin 11 × Fin 11 // D.Adj e.1 e.2}

/-- A bijection onto the consecutive labels with a common integer weight. -/
def DDMOGOrder11.IsDDMLabeling (D : Digraph (Fin 11)) (f : Fin 11 → ℤ) : Prop :=
  Set.BijOn f Set.univ (Set.Icc (1 : ℤ) 11) ∧ ∃ k : ℤ, ∀ v, weight D f v = k

/-- Asymmetry excludes loops and opposite arcs. The condition is on the underlying graph. -/
def DDMOGOrder11.arcCounts (condition : SimpleGraph (Fin 11) → Prop) : Set ℕ :=
  {m | ∃ (D : Digraph (Fin 11)) (f : Fin 11 → ℤ),
    Std.Asymm D.Adj ∧ condition D.toSimpleGraphInclusive ∧
      IsDDMLabeling D f ∧ arcCount D = m}

/-- Question 1.15 at order eleven, including the comparison with the no-isolate minimum. -/
def wishpool_target_prop : Prop :=
  IsLeast (DDMOGOrder11.arcCounts SimpleGraph.Connected) 18 ∧
    IsLeast (DDMOGOrder11.arcCounts (fun G => ∀ v, ∃ u, G.Adj v u)) 17
