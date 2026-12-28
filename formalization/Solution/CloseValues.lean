module

public import Solution.FirstLimits

/-! # Simultaneous coefficient accuracy for actual samples and first limits -/
public section
noncomputable section
open Matrix Polynomial Filter Topology
namespace CriticalFeedback.Dilation.Move

@[expose] def NearP (ε : ℝ) (p r : RPoly) := ∀ k, |p.coeff k-r.coeff k| ≤ ε
@[expose] def NearV {n : ℕ} (ε : ℝ) (Y Z : Vec n) := ∀ i, NearP ε (Y i) (Z i)
@[expose] def NearM {n : ℕ} (ε : ℝ) (A B : Form n) := ∀ i j, NearP ε (A i j) (B i j)

structure NearValues (s : Lists) (ε : ℝ) (v z : Values s) : Prop where
  U : NearV ε v.U z.U
  A : NearV ε v.rows.A z.rows.A
  B : NearV ε v.rows.B z.rows.B
  C : NearV ε v.rows.C z.rows.C
  D : NearV ε v.rows.D z.rows.D
  α : |v.α-z.α| ≤ ε
  β : |v.β-z.β| ≤ ε

variable {s : Lists} {n k : ℕ} {ε : ℝ} {e a : ℕ → ℝ}
  {f g : ℕ → RPoly} {p : RPoly} {x y : ℕ → Vec n} {X₀ : Vec n}
  {M N : ℕ → Form n} {A : Form n} {v w : ℕ → Values s} {z : Values s}

theorem NearP.symm {r : RPoly} (h : NearP ε p r) : NearP ε r p :=
  fun i => by rw [abs_sub_comm];exact h i

theorem NearV.symm {Y : Vec n} (h : NearV ε X₀ Y) : NearV ε Y X₀ := fun i => (h i).symm

theorem NearM.part {B : Form n} (h : NearM ε A B) (π : ℕ) :
    NearM ε (mpart π A) (mpart π B) := by
  intro i j k
  simp only [mpart,Matrix.map_apply,parity]
  split
  · simp only [coeff_evenPart];exact h _ _ _
  simp only [coeff_oddPart];exact h _ _ _

theorem NearValues.symm {v w : Values s} (h : NearValues s ε v w) : NearValues s ε w v :=
  ⟨h.U.symm,h.A.symm,h.B.symm,h.C.symm,h.D.symm,
    by rw [abs_sub_comm];exact h.α,by rw [abs_sub_comm];exact h.β⟩

theorem near_poly (h : PolyLimit k f p) (he : 0 < ε) :
    ∀ᶠ i in atTop, NearP ε (f i) p := by
  filter_upwards [h.diff_norm.eventually (gt_mem_nhds he)] with i hi j
  rw [← coeff_sub]
  exact (coeff_le_norm _ _).trans hi.le

theorem near_row (h : vlim k x X₀) (he : 0 < ε) : ∀ᶠ i in atTop, NearV ε (x i) X₀ :=
  eventually_all.mpr fun j => near_poly (h j) he

theorem near_form (h : mlim k M A) (he : 0 < ε) : ∀ᶠ i in atTop, NearM ε (M i) A :=
  eventually_all.mpr fun j => eventually_all.mpr fun r => near_poly (h j r) he

theorem near_real {b : ℝ} (h : Tendsto a atTop (𝓝 b)) (he : 0 < ε) :
    ∀ᶠ i in atTop, |a i-b| ≤ ε := by
  filter_upwards [(tendsto_iff_dist_tendsto_zero.mp h).eventually (gt_mem_nhds he)] with i hi
  rw [← Real.dist_eq]
  exact hi.le

theorem limits.near (h : limits s v z) (he : 0 < ε) :
    ∀ᶠ i in atTop, NearValues s ε (v i) z := by
  obtain ⟨hu,⟨ha,hb,hc,hd⟩,hα,hβ⟩ := h
  filter_upwards [near_row hu he,near_row ha he,near_row hb he,near_row hc he,near_row hd he,
    near_real hα he,near_real hβ he] with i hi h₁ h₂ h₃ h₄ hj hk
  exact ⟨hi,h₁,h₂,h₃,h₄,hj,hk⟩

theorem real_transfer {b : ℕ → ℝ} {r : ℝ} (he : Tendsto e atTop (𝓝 0))
    (h : ∀ i, |b i-a i| ≤ e i) (ha : Tendsto a atTop (𝓝 r)) : Tendsto b atTop (𝓝 r) := by
  have ht : Tendsto (fun i => b i-a i) atTop (𝓝 0) := by
    rw [tendsto_iff_dist_tendsto_zero]
    simp only [Real.dist_eq,sub_zero]
    exact squeeze_zero (fun _ => abs_nonneg _) h he
  simpa using ht.add ha

theorem poly_transfer (he : Tendsto e atTop (𝓝 0)) (h : ∀ i, NearP (e i) (g i) (f i))
    (hf : PolyLimit k f p) (hg : ∀ i, grade k (g i)) : PolyLimit k g p :=
  ⟨hf.1,Eventually.of_forall fun i => grade_nat.mp (hg i),
    fun j => real_transfer he (fun i => h i j) (hf.coeffs j)⟩

theorem row_transfer (he : Tendsto e atTop (𝓝 0)) (h : ∀ i, NearV (e i) (y i) (x i))
    (hx : vlim k x X₀) (hy : ∀ i, gradeV k (y i)) : vlim k y X₀ :=
  fun j => poly_transfer he (fun i => h i j) (hx j) (fun i => hy i j)

theorem form_transfer (he : Tendsto e atTop (𝓝 0)) (h : ∀ i, NearM (e i) (N i) (M i))
    (hm : mlim k M A) (hn : ∀ i, gradeM k (N i)) : mlim k N A :=
  fun j r => poly_transfer he (fun i => h i j r) (hm j r) (fun i => hn i j r)

@[expose] def graded (s : Lists) (v : Values s) :=
  gradeV s.h v.U ∧ gradeV s.dF v.rows.A ∧ gradeV s.dF v.rows.B ∧
    gradeV s.dG v.rows.C ∧ gradeV s.dG v.rows.D

theorem limits.graded (h : limits s v z) : Move.graded s z :=
  ⟨h.1.grade,h.2.1.1.grade,h.2.1.2.1.grade,h.2.1.2.2.1.grade,h.2.1.2.2.2.grade⟩

theorem limits.transfer (h : limits s v z) (he : Tendsto e atTop (𝓝 0))
    (hc : ∀ i, NearValues s (e i) (w i) (v i)) (hg : ∀ i, Move.graded s (w i)) : limits s w z :=
  ⟨row_transfer he (fun i => (hc i).U) h.1 (fun i => (hg i).1),
   ⟨row_transfer he (fun i => (hc i).A) h.2.1.1 (fun i => (hg i).2.1),
    row_transfer he (fun i => (hc i).B) h.2.1.2.1 (fun i => (hg i).2.2.1),
    row_transfer he (fun i => (hc i).C) h.2.1.2.2.1 (fun i => (hg i).2.2.2.1),
    row_transfer he (fun i => (hc i).D) h.2.1.2.2.2 (fun i => (hg i).2.2.2.2)⟩,
   real_transfer he (fun i => (hc i).α) h.2.2.1,real_transfer he (fun i => (hc i).β) h.2.2.2⟩

end CriticalFeedback.Dilation.Move
