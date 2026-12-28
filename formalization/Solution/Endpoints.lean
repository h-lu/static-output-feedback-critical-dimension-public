module

public import Solution.RowGrades

/-! # Endpoint equations, lower annihilations and survival of the two unit pairs -/
public section
noncomputable section
open Matrix Polynomial Filter Topology
namespace CriticalFeedback.Dilation.Move
variable {n k l m : ℕ} {q : ℕ → ℝ} {Y : ℕ → Vec n}
  {a b : ℝ} {E O : Vec n} {d : Size} {x : ℕ → Sample (layout d)} {v : Values (layout d)}

theorem Bands.nonzero (h : Bands k q Y l m a b E O)
    (hs : ∀ i, normV (scaleV (C (δ (q i)^l)) (part 0 (Y i)))^2 +
      normV (scaleV (C (δ (q i)^m)) (part 1 (Y i)))^2 = 1) : E ≠ 0 ∨ O ≠ 0 := by
  have he := vlim.unscale h.even h.left
  have ho := vlim.unscale h.odd h.right
  have ht := tendsto_nhds_unique ((he.norm.pow 2).add (ho.norm.pow 2))
    (tendsto_const_nhds.congr' (Eventually.of_forall fun i => (hs i).symm))
  by_contra! h
  simp [h.1,h.2] at ht

theorem Actual.nonzero (h : Actual d true q x v) (hs : (layout d).valid) :
    (v.rows.A ≠ 0 ∨ v.rows.B ≠ 0) ∧ (v.rows.C ≠ 0 ∨ v.rows.D ≠ 0) := by
  have he (i) : normV (Xe (layout d) (q i) (x i))^2 + normV (Xo (layout d) (q i) (x i))^2 = 1 :=
    (h.ready i).2.1
  have ho (i) : normV (Ze (layout d) (q i) (x i))^2 + normV (Zo (layout d) (q i) (x i))^2 = 1 :=
    (h.ready i).2.2
  constructor
  · rcases Nat.even_or_odd (layout d).f with hf|hf
    · simp only [Xe,Xo,(f_even hs hf).2] at he
      exact (h.inputs.evenF hs hf).nonzero he
    simp only [Xe,Xo,(f_odd hf).2] at he
    exact ((h.inputs.oddF hf).nonzero he).symm
  rcases Nat.even_or_odd (layout d).g with hg|hg
  · simp only [Ze,Zo,(g_even hs hg).2.1] at ho
    exact (h.inputs.evenG hs hg).nonzero ho
  simp only [Ze,Zo,(g_odd hg).2] at ho
  exact ((h.inputs.oddG hg).nonzero ho).symm

theorem endpoints : Endpoints := by
  intro d hd hm γ u z hz
  obtain ⟨q,x,h⟩ := hz.actual hd hm
  have hs := valid hd hm
  have hu := h.values.1
  obtain ⟨hA,hB⟩ := h.evaluateF hs
  have hG := h.evaluateG hs
  rw [(shapes hd hm).1] at hA hB
  rw [(shapes hd hm).2.1,← mul_assoc] at hG
  refine ⟨hu.isometry (fun i => (h.ready i).1),hu.grade.sharpPart 0 (by decide),
    hu.grade.sharpPart 1 (by decide),h.rowGrades hd hm,h.kills hs,hA,hB,hG,?_⟩
  rintro rfl
  exact h.nonzero hs

end CriticalFeedback.Dilation.Move
