import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Topology.Algebra.Polynomial

open scoped BigOperators Polynomial

/-- The coefficient of degree r counts the independent vertex sets of size r. -/
noncomputable def oboudiIndependencePolynomial {n : ℕ}
    (G : SimpleGraph (Fin n)) : Polynomial ℝ := by
  classical
  exact ∑ r ∈ Finset.range (n + 1),
    Polynomial.C ((G.indepSetFinset r).card : ℝ) * Polynomial.X ^ r

/-- The list of all vertex degrees, sorted in nonincreasing order with repetitions. -/
noncomputable def oboudiDegreeSequence {n : ℕ}
    (G : SimpleGraph (Fin n)) : List ℕ := by
  classical
  exact (List.ofFn (fun v : Fin n => G.degree v)).mergeSort (fun a b => decide (b ≤ a))

/-- Oboudi, arXiv:1303.3222v1, §6, Question 2. -/
def wishpool_target_prop : Prop :=
  ∀ (n : ℕ) (T₁ T₂ : SimpleGraph (Fin n)),
    T₁.IsTree → T₂.IsTree →
    oboudiIndependencePolynomial T₁ = oboudiIndependencePolynomial T₂ →
    oboudiDegreeSequence T₁ = oboudiDegreeSequence T₂
