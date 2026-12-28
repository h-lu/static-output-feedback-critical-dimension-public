module

public import Support.Degree

/-! The Grassmannian topology in Sections 2 and A. A plane is represented
by its orthogonal projector. The basis and the projector have the same range.
The maps below are specified by their formulas on the ambient matrices. -/
@[expose] public section
noncomputable section
open Matrix Topology

namespace CriticalFeedback

def graphProjector {m p : ℕ} (K : Gain m p) : Mat ℝ (m+p) (m+p) :=
  let Y := graph K
  Y * (Yᵀ * Y)⁻¹ * Yᵀ

/-- A homeomorphism only onto the big cell. A limit of projectors need
not be in the big cell, even when every projector in the sequence is. -/
def RealPlaneTopology : Prop :=
  ∀ m p : ℕ, 0 < m → 0 < p →
    (∃ π : ↥(stiefel m (m+p)) → ↥(projectors m (m+p)),
      IsQuotientMap π ∧ (∀ Y, (π Y).val = Y.val * Y.valᵀ) ∧
      ∀ Y Z, π Y = π Z ↔ spanCols Y.val = spanCols Z.val) ∧
    IsOpen {Q : ↥(projectors m (m+p)) | Q.val ∈ graphPlanes m p} ∧
    (∀ K : Gain m p, ((graph K)ᵀ * graph K).det ≠ 0 ∧
      spanCols (graphProjector K) = spanCols (graph K)) ∧
    ∃ e : Gain m p ≃ₜ ↥(graphPlanes m p), ∀ K, (e K).val = graphProjector K

namespace Degree

def complexProjectors (m N : ℕ) : Set (Mat ℂ N N) :=
  {Q | Qᴴ = Q ∧ Q * Q = Q ∧ Q.rank = m}

def complexStiefel (m N : ℕ) : Set (Mat ℂ N m) := {Y | Yᴴ * Y = 1}

/-- Compact plane model for the complex intersection argument. -/
def ComplexPlaneTopology : Prop :=
  ∀ m N : ℕ, 0 < m → m ≤ N →
    IsCompact (complexProjectors m N) ∧ IsCompact (complexStiefel m N) ∧
    (∀ W : Planes ℂ m N,
      (∃! Q, Q ∈ complexProjectors m N ∧ spanCols Q = W.val) ∧
      ∃ Y ∈ complexStiefel m N, spanCols Y = W.val) ∧
    (∀ Y ∈ complexStiefel m N, Frame Y ∧ spanCols (Y * Yᴴ) = spanCols Y) ∧
    (∃ π : ↥(complexStiefel m N) → ↥(complexProjectors m N),
      IsQuotientMap π ∧ (∀ Y, (π Y).val = Y.val * Y.valᴴ) ∧
      ∀ Y Z, π Y = π Z ↔ spanCols Y.val = spanCols Z.val) ∧
    ∀ k : ℕ, IsClosed {H : Forms ℂ m N k | (sections H).Nonempty}

/-- Proportional Plücker coordinates describe equality of subspaces.
The nonzero coordinate assertion applies to any full frame, also when its
first m rows give a singular matrix. -/
def PluckerCoordinates : Prop :=
  ∀ (F : Type) [Field F] (m N : ℕ), 0 < m → m ≤ N →
  ∀ Y : Mat F N m, Frame Y →
    (∃ I, plucker Y I ≠ 0) ∧
    (∀ (D : Mat F m m) I, plucker (Y*D) I = D.det * plucker Y I) ∧
    (∀ Z : Mat F N m, Frame Z →
      (spanCols Y = spanCols Z ↔
        ∃ c : F, c ≠ 0 ∧ ∀ I, plucker Z I = c * plucker Y I)) ∧
    ∀ (k : ℕ) (H : Forms F m N k) (Z : Mat F N m), Frame Z →
      spanCols Y = spanCols Z → (equations H Y = 0 ↔ equations H Z = 0)

end Degree
end CriticalFeedback
