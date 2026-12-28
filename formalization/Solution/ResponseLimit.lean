module

public import Solution.ReadStack

/-! # The line of responses is closed under the exterior limit -/

public section
noncomputable section
open Matrix Polynomial Filter Topology
namespace CriticalFeedback.Dilation
open Bridge

variable {d : Size} {w : Blade (d.N+d.N) d.m} {v : ℕ → Blade (d.N+d.N) d.m}
  {r : Fin d.m → Fin (d.N+d.N)}

theorem read_lim (h : bladeLim d.L v w) (hr : w r ≠ 0) :
    FracLim atTop (fun i => readStack d (inChart (v i) r)) (readStack d (inChart w r)) := by
  have he (b : Bool) (n : ℕ) (j : Fin d.m) :
      FracLim atTop (fun i => readAt d (inChart (v i) r) b n j)
        (readAt d (inChart w r) b n j) := by
    by_cases hn : n < d.N
    · simp only [readAt,dite_eq_left hn]
      exact h.chart_map hr coverHom cover_real _ _
    simp only [readAt,dite_eq_right hn]
    exact FracLim.const _ _
  simp only [read_eq]
  apply (FracLim.const _ _).mul
  apply FracLim.det
  intro i j
  simp only [readMat,of_apply]
  exact (he _ _ _).add ((FracLim.const _ _).mul (((FracLim.const _ _).mul
    (he _ _ _)).add ((FracLim.const _ _).mul (FracLim.sum fun _ _ => he _ _ _))))

theorem stackLimit_mass {q c : ℝ} {e : ℕ → ℝ} {H : ℕ → Generators d.m}
    (hd : d.valid) (hq : validQ q) (hf : failure d q c e H) (h : stackLimit d q c e H w) :
    mass w = 1 := by
  let A (i : ℕ) := blade (fullStack d.N q c (e i) (H i))
  have hs (i) : (∑ r, coeffDot d.L (scaledBlade (A i) r) (scaledBlade (A i) r)) = 1 :=
    scaled_mass (fun _ => blade_grade hd _ (hf.2 i).2.1 _)
      (stackRank d hd q c _ _ hq (hf.2 i).1 (hf.2 i).2.1).2.1.ne'
  have he : (∑ r, coeffDot d.L (w r) (w r)) = 1 := tendsto_nhds_unique
    (tendsto_finsetSum _ (fun r _ => (h r).coeffs.dot (h r).coeffs d.L))
    (tendsto_const_nhds.congr' (Eventually.of_forall fun i => (hs i).symm))
  rw [← mass_sq (fun r => (h r).1)] at he
  nlinarith [show 0 ≤ mass w from Real.sqrt_nonneg _]

theorem responseLimit : ResponseLimit := by
  intro d hd q c ε H ω Y hq hf hw hy
  have hm : mass ω = 1 := stackLimit_mass hd hq hf hw
  obtain ⟨r,hr⟩ := mass_ne (hm.trans_ne one_ne_zero)
  have hn : ω r ≠ 0 := hr
  have ht := (FracLim.map_poly coverHom cover_real (hw r)).mul (read_lim hw hn)
  rw [hy.read hn,map_one,map_one,one_mul] at ht
  apply ht.line (pow_ne_zero _ t_ne)
  filter_upwards [(hw r).coeffs.eventually_ne hn] with i hi
  obtain ⟨ξ,hξ⟩ := (hf.2 i).2.2
  rw [(scaled_rep _).read hi,read_mapped,hξ,embed_C,cover_real,← mul_assoc,← map_mul]
  exact ⟨_,rfl⟩

end CriticalFeedback.Dilation
