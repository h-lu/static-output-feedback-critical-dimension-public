module

public import Solution.PreparedSamples

/-! # Compactness before and after reassembling the scaled parity rows -/
public section
noncomputable section
open Matrix Polynomial Finset Filter Topology
namespace CriticalFeedback.Dilation
variable {n k : ℕ} {Y : ℕ → Vec n} {a b : ℕ → ℝ}

theorem vlim.regrade {d : ℕ} {Z : Vec n} (h : vlim d Y Z)
    (hg : ∀ i, gradeV k (Y i)) : vlim k Y Z :=
  fun j => (h j).coeffs.in_grade (Eventually.of_forall fun i => grade_nat.mp (hg i j))

theorem vlim.scale (c : ℝ) {Z : Vec n} (h : vlim k Y Z) :
    vlim k (fun i => scaleV (C c) (Y i)) (scaleV (C c) Z) := h.scaled tendsto_const_nhds

theorem vlim.unscale {c : ℝ} {Z : Vec n} (h : vlim k (fun i => scaleV (C c) (Y i)) Z)
    (hc : c ≠ 0) : vlim k Y (scaleV (C c⁻¹) Z) :=
  (h.scale c⁻¹).congr fun _ => unscaleV hc _

theorem parity_compact (hg : ∀ i, gradeV k (Y i))
    (hn : ∀ i, normV (scaleV (C (a i)) (part 0 (Y i)))^2 +
      normV (scaleV (C (b i)) (part 1 (Y i)))^2 = 1) :
    ∃ (φ : ℕ → ℕ) (A B : Vec n), StrictMono φ ∧
      vlim k (fun i => scaleV (C (a (φ i))) (part 0 (Y (φ i)))) A ∧
      vlim k (fun i => scaleV (C (b (φ i))) (part 1 (Y (φ i)))) B := by
  obtain ⟨φ,A,hφ,ha⟩ := normV_compact zero_lt_one
    (fun i => ((hg i).part 0).scale (a i)) (fun i => le_of_sq_le_sq
      (by rw [one_pow,← hn i];exact le_add_of_nonneg_right (sq_nonneg _)) zero_le_one)
  obtain ⟨ψ,B,hψ,hb⟩ := normV_compact zero_lt_one
    (fun i => ((hg (φ i)).part 1).scale (b (φ i))) (fun i => le_of_sq_le_sq
      (by rw [one_pow,← hn (φ i)];exact le_add_of_nonneg_left (sq_nonneg _)) zero_le_one)
  exact ⟨_,A,B,hφ.comp hψ,(ha.along hψ).raise (Nat.div_le_self _ _),hb.raise (Nat.div_le_self _ _)⟩

theorem raw_compact {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hg : ∀ i, gradeV k (Y i))
    (hn : ∀ i, normV (scaleV (C a) (part 0 (Y i)))^2 +
      normV (scaleV (C b) (part 1 (Y i)))^2 = 1) :
    ∃ (φ : ℕ → ℕ) (A : Vec n), StrictMono φ ∧ vlim k (fun i => Y (φ i)) A := by
  obtain ⟨φ,A,B,hφ,hA,hB⟩ := parity_compact hg hn
  have he := (hA.unscale ha).square.add ((hB.unscale hb).square.mul (Converges.constant X))
  exact ⟨φ,_,hφ,(he.congr (fun i => (parts_vec (Y (φ i))).symm)).regrade (fun i => hg _)⟩

namespace Move
variable {s : Lists} {q : ℕ → ℝ} {x : ℕ → Sample s} {A B D F : Vec s.n}
  {Y : ℕ → FourRows s.n} {Z : FourRows s.n}

theorem rowsLimit.along {φ : ℕ → ℕ} (h : rowsLimit s Y Z) (hφ : StrictMono φ) :
    rowsLimit s (fun i => Y (φ i)) Z :=
  ⟨h.1.along hφ,h.2.1.along hφ,h.2.2.1.along hφ,h.2.2.2.along hφ⟩

theorem table_of_parts
    (ha : vlim s.dF (fun i => Xe s (q i) (x i)) A)
    (hb : vlim s.dF (fun i => Xo s (q i) (x i)) B)
    (hc : vlim s.dG (fun i => Ze s (q i) (x i)) F)
    (hd : vlim s.dG (fun i => Zo s (q i) (x i)) D) :
    ∃ Z, rowsLimit s (fun i => rowTable s (q i) (x i)) Z := by
  let r := nA s
  let t := nC s
  refine ⟨⟨if s.f%2 = 0 then scaleV (C (2^r)) A else scaleV (C (-(2^(r+1)))) B,
    scaleV (C (2^(r+1))) (if s.f%2 = 0 then B else A),
    if s.g%2 = 0 then scaleV (C (2^t)) F else scaleV (C (-(2^(t+1)))) D,
    scaleV (C (2^t)) (if s.g%2 = 0 then D else F)⟩,?_,?_,?_,?_⟩
  · by_cases hf : s.f%2 = 0
    · simp only [rowTable,ite_eq_left hf];exact ha.scale _
    simp only [rowTable,ite_eq_right hf];exact hb.scale _
  · by_cases hf : s.f%2 = 0
    · simp only [rowTable,ite_eq_left hf];exact hb.scale _
    simp only [rowTable,ite_eq_right hf];exact ha.scale _
  · by_cases hg : s.g%2 = 0
    · simp only [rowTable,ite_eq_left hg];exact hc.scale _
    simp only [rowTable,ite_eq_right hg];exact hd.scale _
  by_cases hg : s.g%2 = 0
  · simp only [rowTable,ite_eq_left hg];exact hd.scale _
  simp only [rowTable,ite_eq_right hg];exact hc.scale _

theorem table_compact (hx : ∀ i, sampleAt s (q i) (x i))
    (hp : ∀ i, prepared s (q i) true (x i)) :
    ∃ (φ : ℕ → ℕ) (Z : FourRows s.n), StrictMono φ ∧ rowsLimit s (fun i => rowTable s (q (φ i)) (x (φ i))) Z := by
  obtain ⟨φ,A,B,hφ,hA,hB⟩ := parity_compact
    (a := fun i => δ (q i)^nA s) (b := fun i => δ (q i)^nB s)
    (fun i => (hx i).1.1) (fun i => (hp i).2.1)
  obtain ⟨ψ,E,D,hψ,hE,hD⟩ := parity_compact
    (a := fun i => δ (q (φ i))^nD s) (b := fun i => δ (q (φ i))^nC s)
    (fun i => (hx (φ i)).1.2.1) (fun i => (hp _).2.2)
  obtain ⟨Z,hZ⟩ := table_of_parts (s := s) (q := q ∘ φ ∘ ψ) (x := x ∘ φ ∘ ψ)
    (hA.along hψ) (hB.along hψ) hE hD
  exact ⟨_,Z,hφ.comp hψ,hZ⟩

theorem table_of_raw {q : ℝ} (hf : vlim s.dF (fun i => (x i).rows.F) A)
    (hg : vlim s.dG (fun i => (x i).rows.G) B) :
    ∃ Z, rowsLimit s (fun i => rowTable s q (x i)) Z :=
  table_of_parts (q := fun _ => q) (x := x)
    (((hf.part 0).scale _).raise (Nat.div_le_self _ _))
    (((hf.part 1).scale _).raise (Nat.div_le_self _ _))
    (((hg.part 0).scale _).raise (Nat.div_le_self _ _))
    (((hg.part 1).scale _).raise (Nat.div_le_self _ _))

end Move
end CriticalFeedback.Dilation
