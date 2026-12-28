module

public import Solution.BaseFree
public import Solution.Companion
public import Solution.Disk

/-!
# Reversal and the transfer from real polynomial matrices

An excluded coefficient line becomes the line of constants after
reflection in the fixed grade mp. Normalization uses the rank at zero,
and the change of ambient coordinates acts on all full frames. In the
complementary test we undo the translation by polynomial substitution.
-/

public section
noncomputable section
open Matrix Polynomial

namespace CriticalFeedback
variable {m p N : ℕ}

theorem normalize_rows {V : Mat RPoly m (m+p)} (h : entriesLE p V)
    {D : Mat ℝ (m+p) (m+p)}
    (hd : coefficient V p * D = beside (1 : Mat ℝ m m) (0 : Mat ℝ m p)) :
    Normalized (V * D.map C) :=
  ⟨entriesLE_mul_const h _, (coeff_mul_const _ _ _).trans hd⟩

theorem leading_reflect (V : Mat RPoly m N) :
    coefficient (V.map (reflect p)) p = atPoint V 0 := by
  ext i j
  simp [coefficient, atPoint, coeff_reflect, coeff_zero_eq_eval_zero]

theorem positive_reflect {f : RPoly} (h : OffLine f (X ^ N)) :
    0 < (reflect N f).natDegree := by
  by_contra! he
  have hc := congrArg (reflect N) (eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero he))
  rw [reflect_reflect, reflect_C] at hc
  exact h _ hc

theorem reverseRealize : ReverseRealize := by
  intro m p hm hp V h
  obtain ⟨D, hd, he⟩ := normalize_matrix (baseFree_eval_rank h.baseFree h.1 0)
  have hu : entriesLE p (V.map (reflect p)) := fun i j =>
    natDegree_reflect_le.trans (max_le le_rfl (h.1 i j))
  have hw : Normalized (reversed V D) :=
    normalize_rows hu (by rw [leading_reflect]; exact he)
  refine ⟨D, hd, he, hw, fun Y hy => ?_⟩
  have hr : extended (realization (reversed V D)) Y = reflect (m*p) (planeDet V (D * Y)) := by
    rw [realize m p hm hp _ hw _ hy, ← reflect_planeDet h.1, reversed, planeDet, planeDet,
      Matrix.mul_assoc, Matrix.map_mul]
  exact ⟨hr, hr.symm ▸ positive_reflect (h.2 _ (frame_mul_left hd hy))⟩

theorem transfer : Transfer := by
  intro m p hm hp V h
  obtain ⟨D, _, _, _, he⟩ := reverseRealize m p hm hp V h
  exact margin_of_extended_degree hm hp (realization (reversed V D)) (fun Y hy => (he Y hy).2)

/-- Removing a fixed ambient coordinate permutation leaves the frame
arbitrary, including all planes on the boundary. -/
theorem transpose_reindex_det {r : ℕ} (e : Fin r ≃ Fin N) (K : Mat RPoly N p)
    (Y : Mat ℝ r p) :
    planeDet (Kᵀ.submatrix id e) Y =
      ((Y.submatrix e.symm id)ᵀ.map C * K).det := by
  have hy : Y.map C = ((Y.submatrix e.symm id).map C).submatrix e id := by
    ext i j
    simp
  rw [planeDet, hy, submatrix_mul_equiv, submatrix_id_id, ← det_transpose, transpose_mul,
    transpose_transpose]
  rfl

theorem undo_translation (K : Mat RPoly N p) (Y : Mat ℝ N p) (σ : ℝ) :
    compRingHom (X - C σ) (Yᵀ.map C * K.map (fun f => f.comp (X + C σ))).det =
      (Yᵀ.map C * K).det := by
  rw [← det_map_ring, Matrix.map_mul]
  have hc : (Yᵀ.map C).map (compRingHom (X - C σ)) = Yᵀ.map C := by
    apply Matrix.ext
    intro i j
    exact C_comp
  have hk : (K.map (fun f => f.comp (X + C σ))).map (compRingHom (X - C σ)) = K := by
    apply Matrix.ext
    intro i j
    change ((K i j).comp (X + C σ)).comp (X - C σ) = K i j
    rw [comp_assoc, add_comp, X_comp, C_comp, sub_add_cancel, comp_X]
  rw [hc, hk]

theorem complementary_excludes (K : Mat RPoly (m+p) p) (σ : ℝ) (h : ComplementTest K σ) :
    Excludes (m := p) (p := m)
      ((K.map (fun f => f.comp (X + C σ)))ᵀ.submatrix id (finCongr (Nat.add_comm p m))) := by
  let e := finCongr (Nat.add_comm p m)
  constructor
  · intro i j
    change ((K (e j) i).comp (X + C σ)).natDegree ≤ m
    rw [natDegree_comp, natDegree_X_add_C, mul_one]
    exact h.1 _ _
  · intro Y hy a ha
    let U := Y.submatrix e.symm id
    have hu : Frame U := (Y.rank_submatrix e.symm (Equiv.refl _)).trans hy
    obtain ⟨Z, c, hz, _, _, he⟩ := complementary_factor hu
    rw [transpose_reindex_det] at ha
    have hh := congrArg (compRingHom (X - C σ)) ha
    rw [undo_translation, _root_.map_mul, _root_.map_pow, Nat.mul_comm p m] at hh
    change (Uᵀ.map C * K).det = (C a).comp _ * (X.comp (X - C σ))^(m*p) at hh
    rw [C_comp, X_comp] at hh
    apply h.2 Z hz (c*a)
    rw [he, hh, _root_.map_mul, mul_assoc]

theorem complementBridge : ComplementBridge := by
  intro m p _ _
  exact ⟨fun _ => complementary_factor, complementary_excludes⟩

theorem margin_of_complement (hm : 0 < m) (hp : 0 < p) (K : Mat RPoly (m+p) p)
    (σ : ℝ) (h : ComplementTest K σ) : BothOrders m p hm hp := by
  have ht := transfer p m hp hm _ (complementary_excludes _ _ h)
  exact ⟨ht.swap, ht⟩

end CriticalFeedback
