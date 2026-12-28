module

public import Solution.CornerRank

/-! # A Gaussian zero of the cofactor must also be a pivot zero -/

public section
noncomputable section
open Matrix Polynomial Filter Topology
namespace CriticalFeedback.Dilation
open Bridge
variable {s n : ℕ} {d : Size} {l : Block} {G : ℕ → Graph} {q c : ℕ → ℝ}
  {Ω : ℕ → Blade (s+s) s} {Z : Blade (s+s) s} {B w : RPoly} {ξ : ℝ}

theorem norm_limit (h : normalizedGraphs d l s q c G Ω Z) (hl : l.r = s+1)
    (hw : PolyLimit d.L (fun i => (G i).w) w)
    (hx : Tendsto (fun i => (G i).ξ) atTop (𝓝 ξ)) {H : Mat RF (s+1) (s+1)}
    (hh : MatLim (fun i => bigH (s+1) (q i) (c i) (G i)) H) :
    embed w ^ 2 * (normMat H).det = algebraMap ℝ RF ξ ^ 2 * sg (exponentN d l) := by
  have ha := FracLim.polynomial hw.coeffs
  have hb := FracLim.real hx
  rw [sq,sq]
  apply ((ha.mul ha).mul hh.norm.det).eq ((hb.mul hb).mul (FracLim.const _ _))
  refine Eventually.of_forall fun i => ?_
  have he := graph_norm (h.2.1 i).1
  rw [hl,sq,sq] at he
  exact he

theorem pivot_node {p : ℕ → RPoly} (hx : ξ ≠ 0)
    (hn : embed w ^ 2 * (normMat (bigH (s+1) (-1) 0 (quotGraph w p))).det =
      algebraMap ℝ RF ξ ^ 2 * sg n)
    (hb : embed B = embed w * flipHom (embed w) *
      (sg s * (lowerCorner (normMat (bigH (s+1) (-1) 0 (quotGraph w p)))).det))
    (y : ℝ) (hB : axis B y = 0) : axis w y = 0 := by
  by_contra hw
  change axisHom y w ≠ 0 at hw
  obtain ⟨M,hM⟩ := quot_spec hw p (s+1)
  have he := SpecVal.poly (axisHom y) w
  have ha := SpecVal.real (axisHom y) ξ
  have hz := ((he.mul he).mul hM.norm.det).eq
    ((ha.mul ha).mul (sg_spec y n)) (by rw [← sq,← sq,hn])
  have ht := (SpecVal.poly (axisHom y) B).eq ((he.mul he.flip).mul
    ((sg_spec y s).mul (hM.norm.submat Fin.succ Fin.succ).det)) hb
  have hs (j) : (sign j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by simp [sign])
  have hξ : axisHom y (C ξ) ≠ 0 := by
    rw [show axisHom y (C ξ) = (ξ:ℂ) from eval₂_C _ _]
    exact Complex.ofReal_ne_zero.mpr hx
  have hu := norm_corner_regular hM (right_ne_zero_of_mul
    (hz.trans_ne (mul_ne_zero (mul_ne_zero hξ hξ) (hs n))))
  exact (ht.trans_ne (mul_ne_zero (mul_ne_zero hw (star_ne_zero.mpr hw)) (mul_ne_zero (hs s) hu))) hB

theorem pivot_unique (hn : 0 < n) (hw : w.natDegree ≤ n)
    (hz : ∀ i : Fin n, axis w (gaussNode i) = 0) :
    w = C (w.coeff n) * P n := by
  have ha : (w - w.coeff n • P n).natDegree ≤ n-1 := by
    have he : n-1+1 = n := by omega
    have ht := subtract_top (k := n-1) (f := w) (g := P n) (by omega)
      (by rw [P_degree,he]) (P_shape n).1
    rwa [he] at ht
  let r := (w - w.coeff n • P n).map Complex.ofRealHom
  have he : r = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (axis_I_injective.comp
      (gaussNode_strict (n := n)).injective)
    · intro i
      unfold r
      rw [eval_map,Function.comp_apply]
      change axisHom (gaussNode i) (w - w.coeff n • P n) = 0
      rw [map_sub,smul_eq_C_mul,map_mul,show axisHom (gaussNode i) w = 0 from hz i,
        show axisHom (gaussNode i) (P n) = 0 from P_node i,mul_zero,sub_zero]
    rw [Fintype.card_fin,show r = _ from rfl,natDegree_map]
    omega
  rw [C_mul']
  exact sub_eq_zero.mp (by_contra fun h => Polynomial.map_ne_zero h he)

end CriticalFeedback.Dilation
