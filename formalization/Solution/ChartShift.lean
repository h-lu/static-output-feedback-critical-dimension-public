module

public import Solution.BladeChart

/-! # Closedness of the shifted column-space condition -/

public section
noncomputable section
open Matrix Polynomial Filter Topology
namespace CriticalFeedback.Dilation

variable {m N k : ℕ} {A : Mat RF N N} {Y Z : Mat RF N m} {q c : ℝ}
  {r : Fin m → Fin N} {f : RF →+* RF}

theorem map_rows (f : RF →+* RF) (h : Y.submatrix r id = 1) :
    (Y.map f).submatrix r id = 1 := by
  change (Y.submatrix r id).map f = 1
  rw [h,Matrix.map_one _ (map_zero _) (map_one _)]

theorem image_le (h : spanCols (A * Y) ≤ spanCols (Y.map f)) (he : spanCols Z = spanCols Y) :
    spanCols (A * Z) ≤ spanCols (Z.map f) := by
  obtain ⟨D,hD⟩ := spanCols_le_iff_mul.mp he.le
  obtain ⟨E,hE⟩ := spanCols_le_iff_mul.mp he.ge
  obtain ⟨B,hB⟩ := spanCols_le_iff_mul.mp h
  refine spanCols_le_iff_mul.mpr ⟨E.map f * B * D,?_⟩
  calc
    A * Z = (A * Y) * D := by rw [hD,Matrix.mul_assoc]
    _ = (Y.map f * B) * D := by rw [hB]
    _ = Z.map f * (E.map f * B * D) := by rw [hE,Matrix.map_mul];simp only [Matrix.mul_assoc]

theorem image_coord (h : spanCols (A * Y) ≤ spanCols (Y.map f)) (hr : Y.submatrix r id = 1) :
    A * Y = Y.map f * ((A * Y).submatrix r id) := by
  obtain ⟨B,hB⟩ := spanCols_le_iff_mul.mp h
  rw [hB,submatrix_mul _ _ r id id Function.bijective_id,submatrix_id_id,
    map_rows f hr,Matrix.one_mul]

theorem shift_span {Y Z : Mat RF (N+N) m} (hq : q ≠ 0)
    (h : shiftInto q c Y) (he : spanCols Z = spanCols Y) : shiftInto q c Z := by
  unfold shiftInto at *
  rw [twist_eq hq] at h ⊢
  exact image_le h he

theorem stack_image {d : Size} (hd : d.valid) (hq : validQ q)
    {e : ℝ} (he : 0 < e) {H : Generators d.m} (hh : paired d.D d.dG H) :
    let Y := (fullStack d.N q c e H).map embed
    spanCols ((shiftBoth d.N + (algebraMap ℝ RF e / embed (X-C c)) •
      (1 : Mat RF _ _)) * Y) ≤ spanCols (Y.map (twisted hq.1.ne c 1)) := by
  dsimp only
  rw [(stackRank d hd q c e H hq he hh).2.2,twist_eq hq.1.ne]
  exact spanCols_le_iff_mul.mpr ⟨(algebraMap ℝ RF e / embed (X-C c)) • 1,by
    rw [Matrix.mul_smul,Matrix.mul_one]⟩

theorem image_limit {u : ℕ → Blade N m} {w : Blade N m}
    (h : bladeLim k u w) (hr : w r ≠ 0)
    (hf : ∀ a, f (algebraMap ℝ RF a) = algebraMap ℝ RF a)
    {B : ℕ → Mat RF N N} (ha : ∀ i j, FracLim atTop (fun n => B n i j) (A i j))
    (he : ∀ᶠ n in atTop, B n * inChart (u n) r =
      (inChart (u n) r).map f * ((B n * inChart (u n) r).submatrix r id)) :
    spanCols (A * inChart w r) ≤ spanCols ((inChart w r).map f) := by
  have hb (i : Fin N) (j : Fin m) :
      FracLim atTop (fun n => (B n * inChart (u n) r) i j) ((A * inChart w r) i j) := by
    simp only [Matrix.mul_apply]
    exact FracLim.sum fun _ _ => (ha _ _).mul (h.chart hr _ _)
  refine spanCols_le_iff_mul.mpr ⟨(A * inChart w r).submatrix r id,?_⟩
  apply Matrix.ext
  intro i j
  apply (hb i j).eq (y := fun n => ((inChart (u n) r).map f *
    ((B n * inChart (u n) r).submatrix r id)) i j)
  · simp only [Matrix.mul_apply (M := Matrix.map _ _),Matrix.map_apply,
      submatrix_apply,id_eq]
    exact FracLim.sum fun _ _ => (h.chart_map hr _ hf _ _).mul (hb _ _)
  exact he.mono fun _ hn => congrFun (congrFun hn i) j

end CriticalFeedback.Dilation
