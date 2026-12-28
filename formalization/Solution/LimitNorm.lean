module

public import Solution.EntryLimits

/-! # The norm of the lifted determinant and the limiting deleted norm -/

public section
noncomputable section
open Matrix Polynomial Filter Topology
namespace CriticalFeedback.Dilation
open Bridge
variable {s n : ℕ}

@[expose] def normMat (H : Mat RF n n) := H^2 + t • H - 1

theorem det_norm (H : Mat RF n n) :
    coverHom (normMat H).det = swapHom (liftedDet H) * liftedDet H := by
  rw [← det_map_ring,normMat,← lift_product,Matrix.det_mul,det_map_ring,det_lift]

theorem MatLim.norm {A : ℕ → Mat RF n n} {H : Mat RF n n} (h : MatLim A H) :
    MatLim (fun i => normMat (A i)) (normMat H) := by
  simp only [normMat,sq]
  exact ((h.mul h).add (h.smul (FracLim.const _ t))).sub (const _)

theorem MatLim.corner {A : ℕ → Mat RF (s+1) (s+1)} {H : Mat RF (s+1) (s+1)}
    (h : MatLim A H) : MatLim (fun i => lowerCorner (A i)) (lowerCorner H) :=
  h.submat Fin.succ Fin.succ

theorem graph_norm {q c : ℝ} {G : Graph} {d : Size} {l : Block} (h : graphData d l q c G) :
    embed G.w ^ 2 * (normMat (bigH l.r q c G)).det =
      algebraMap ℝ RF G.ξ ^ 2 * sg (exponentN d l) := by
  let H := bigH l.r q c G
  have he : coverHom (embed G.w) * liftedDet H =
      algebraMap ℝ RF G.ξ * t^(exponentN d l) := by rw [cover_embed];exact h.2.2.2.2
  have hv := congrArg swapHom he
  rw [map_mul,swap_fixed,map_mul,swap_real,map_pow] at hv
  apply coverHom.injective
  rw [map_mul,map_pow,det_norm,map_mul,map_pow,cover_real,sg,cover_real,sign,
    map_pow,map_neg,map_one,← norm_t,mul_pow]
  change _ * (swapHom (liftedDet H) * liftedDet H) = _
  rw [sq,sq,mul_mul_mul_comm (coverHom _),hv,he]
  ring

theorem cofactor_norm {q : ℝ} (hq : q ≠ 0) (s : ℕ) (c : ℝ) (G : Graph) :
    coeffB s q c G = embed G.w * twist q c 1 (embed G.w) *
      (sg s * (lowerCorner (normMat (bigH (s+1) q c G))).det) := by
  rw [normMat,corner_product c G hq,det_neg,Fintype.card_fin]
  have he : (-1:RF)^s = sg s := by rw [sg,sign,map_pow,map_neg,map_one]
  rw [he,← mul_assoc (sg s),sg_sq,one_mul,coeffB]

theorem coeffB_noFirst (s : ℕ) (q c : ℝ) (G : Graph) :
    coeffB s q c (noFirst G) = coeffB s q c G := by
  simp [coeffB,sharpA,shortA,noFirst]

theorem corner_lift_ne (H : Mat RF (s+1) (s+1)) (h : (lowerCorner (normMat H)).det ≠ 0) :
    liftedDet (lowerCorner H) ≠ 0 := by
  intro he
  obtain ⟨a,b,hb⟩ := pair_exists (liftedDet H)
  have ht := corner_cross H (he.trans (show 0 = pairValue 0 0 by simp [pair_eval])) hb
  apply h
  rw [normMat,← ht,zero_mul,zero_mul,sub_zero]

variable {d : Size} {q c : ℕ → ℝ} {G : ℕ → Graph} {B w : RPoly}

theorem cofactor_limit {H : Mat RF (s+1) (s+1)}
    (hq : approach q c) (hb : strictLimit d s q c G B)
    (hw : PolyLimit d.L (fun i => (G i).w) w)
    (hh : MatLim (fun i => bigH (s+1) (q i) (c i) (G i)) H) :
    embed B = embed w * flipHom (embed w) * (sg s * (lowerCorner (normMat H)).det) := by
  obtain ⟨F,hF,hf⟩ := hb.1
  apply (FracLim.polynomial hf.coeffs).eq (((FracLim.polynomial hw.coeffs).mul
    (hq.flip hw)).mul ((FracLim.const _ _).mul hh.norm.corner.det))
  exact Eventually.of_forall fun i => (hF i).trans
    ((cofactor_norm (hq.1 i).1.ne _ _ _).trans (by rw [twist_eq (hq.1 i).1.ne]))

theorem strictLimit.omit (h : strictLimit d s q c G B) :
    strictLimit d s q c (noFirst ∘ G) B := by
  obtain ⟨F,hF,hf⟩ := h.1
  exact ⟨⟨F,fun i => by rw [hF,Function.comp_apply,coeffB_noFirst],hf⟩,h.2⟩

end CriticalFeedback.Dilation
