import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.NumberTheory.Real.GoldenRatio

/- The recurrence and labeled graph follow TrureTuring's
   JacoExponentialDominationRefutation and JacoDomPathDiameterRefutation
   (Apache-2.0), revision 319003fd4fb142c40fd66dcc33ac1295944461b1. -/

/-- Append the right endpoint of vertex `i`, spending its remaining degree
budget on consecutive larger labels. The entry at zero is a dummy. -/
def KokJacoExcluded.extendEndpoints (table : Array ℕ) (i : ℕ) : Array ℕ :=
  let indegree := ((Finset.range i).filter fun j => 1 ≤ j ∧ i ≤ table[j]!).card
  table.push (2 * i - indegree)

def KokJacoExcluded.endpointTable : ℕ → Array ℕ
  | 0 => [0].toArray
  | i + 1 => extendEndpoints (endpointTable i) (i + 1)

def KokJacoExcluded.rightEndpoint (i : ℕ) : ℕ :=
  (endpointTable i).back!

def KokJacoExcluded.adjacent (i j : ℕ) : Prop :=
  (i < j ∧ j ≤ rightEndpoint i) ∨ (j < i ∧ i ≤ rightEndpoint j)

abbrev KokJacoExcluded.Vertex (n : ℕ) := ↑(Finset.Icc 1 n)

/-- The simple undirected graph on the positive labels through `n`. -/
def KokJacoExcluded.graph (n : ℕ) : SimpleGraph (Vertex n) where
  Adj a b := adjacent a.1 b.1
  symm := ⟨by
    intro a b h
    exact h.elim Or.inr Or.inl⟩
  loopless := ⟨by
    intro a h
    exact h.elim (fun he => (lt_irrefl _ he.1)) (fun he => (lt_irrefl _ he.1))⟩

private instance (n : ℕ) : DecidableRel (KokJacoExcluded.graph n).Adj := by
  intro a b
  simp only [KokJacoExcluded.graph, KokJacoExcluded.adjacent]
  infer_instance

/-- Labels of vertices of maximum ordinary degree in the graph of order `n`. -/
noncomputable def KokJacoExcluded.maximumLabels (n : ℕ) : Finset ℕ :=
  (Finset.univ.filter fun v : Vertex n => (graph n).degree v = (graph n).maxDegree).map
    (Function.Embedding.subtype _)

/-- OEIS A003622, whose first term at index one is omitted in the conjecture. -/
noncomputable def KokJacoExcluded.sequenceValue (t : ℕ) : ℤ :=
  ⌊(t : ℝ) * Real.goldenRatio ^ 2⌋ - 1

/-- Kok, arXiv:2507.16500v1, Conjecture 2.6, with the quantifier from the
discussion of Table 1 and the artificial first term removed. -/
def wishpool_target_prop : Prop :=
  ∀ i : ℕ, 1 ≤ i →
    ((∀ n : ℕ, i ≤ n → KokJacoExcluded.maximumLabels n ≠ {i}) ↔
      ∃ t : ℕ, 2 ≤ t ∧ (i : ℤ) = KokJacoExcluded.sequenceValue t)
