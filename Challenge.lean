module

public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Data.ENat.Lattice

@[expose] public section

/-!
# Erdős Problem 934: `h_3(4) ≥ 71`

See [erdosproblems.com/934](https://www.erdosproblems.com/934). The definitions match
`FormalConjectures/ErdosProblems/934.lean` in formal-conjectures (namespace `Erdos934`).
-/

namespace Erdos934

/-- The graph `G` has two edges at distance at least `t`: there are edges `uv` and `wx` of `G`
such that every vertex of `{u, v}` is at graph distance at least `t` from every vertex of
`{w, x}`. We use the extended distance `SimpleGraph.edist`. -/
def HasFarEdges {V : Type*} (G : SimpleGraph V) (t : ℕ) : Prop :=
  ∃ u v w x : V, G.Adj u v ∧ G.Adj w x ∧
    ∀ a ∈ ({u, v} : Set V), ∀ b ∈ ({w, x} : Set V), (t : ℕ∞) ≤ G.edist a b

/-- `h t d` is the least `m` such that every graph with at least `m` edges and maximum degree at
most `d` contains two edges at distance at least `t`. -/
noncomputable def h (t d : ℕ) : ℕ :=
  sInf {m : ℕ | ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    (∀ v, (G.neighborSet v).ncard ≤ d) → m ≤ G.edgeSet.ncard → HasFarEdges G t}

/-- Kumar, Mohar and Pragada [KMP26, Lemma 3.1]: the odd graph `KG(7,3)` has 35 vertices, is
4-regular, has 70 edges, and any two of its edges are at distance less than 3. Hence
`h_3(4) ≥ 71`. -/
theorem kmp_h_three_four : 71 ≤ h 3 4 := by
  sorry

end Erdos934
