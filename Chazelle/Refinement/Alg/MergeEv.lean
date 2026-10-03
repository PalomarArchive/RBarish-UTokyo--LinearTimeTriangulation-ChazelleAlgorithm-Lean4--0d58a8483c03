module

public import Chazelle.Merge.Union

/-!
# The abstract model: a merge event

A **merge event** of the abstract model `Alg` (`docs/hardening/refinement-design.md` §4): the
junction `J` of two adjacent chains of the polygon, the submaps `S₁` of `J.left` and `S₂` of
`J.right` (chord families), the granularity bound `γ₀` of the inputs, the target granularity `γ`,
the degree cap `D`, and the resulting submap `S'` of `J.whole` (paper Lemma 3.5, p. 501).  What a
merge computes (`MergeStep`, `MergeEv.Valid`) is in `Alg/Merge.lean`.
-/

namespace Chazelle.Refinement.Alg

open Chazelle

@[expose] public section

/-- **A merge event**: junction, inputs, parameters and result (paper Lemma 3.5, p. 501). -/
structure MergeEv where
  /-- The junction: two adjacent chains `J.left`, `J.right` and their union `J.whole`. -/
  J : Merge.Junction
  /-- The submap of `J.left`. -/
  S₁ : Set (Set Point)
  /-- The submap of `J.right`. -/
  S₂ : Set (Set Point)
  /-- The granularity bound of the inputs. -/
  γ₀ : ℕ
  /-- The target granularity. -/
  γ : ℕ
  /-- The degree cap. -/
  D : ℕ
  /-- The result, a submap of `J.whole`. -/
  S' : Set (Set Point)

end

end Chazelle.Refinement.Alg
