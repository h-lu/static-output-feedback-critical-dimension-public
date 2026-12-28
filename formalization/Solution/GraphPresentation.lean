module

public import Solution.GraphWindow

/-! # Necessary graph equations, retaining zero and nonzero responses -/

public section
noncomputable section
open Matrix Polynomial
namespace CriticalFeedback.Dilation
open Bridge

variable {d : Size} {l : Block} {q c : ℝ} {G : Graph}
  {Y : StackMat d} {ω : Blade (d.N+d.N) d.m}

theorem Size.valid.m_le (h : d.valid) : d.m ≤ d.L := by
  have hp : 3 ≤ d.p := by have := h.2.1;unfold Size.p;omega
  have he := Nat.mul_le_mul_left d.m hp
  change d.m*3 ≤ d.n at he
  have := h.n_eq
  have := h.2.2.1
  omega

theorem Block.ok.exponent (hl : l.ok d) (hd : d.valid) :
    d.L-d.a + l.k + exponentN d l = d.n := by
  have := hd.m_le
  have := hd.n_eq
  have := (dimensions d hd).2.2.2.2.1
  unfold Block.ok at hl
  unfold exponentN
  omega

theorem graph_line (hd : d.valid) (hl : l.ok d) (hy : Frame Y) (hw : represents ω 1 Y)
    (hg : represents ω G.w (graphFrame d l q c G))
    {ξ : ℝ} (he : readStack d Y = algebraMap ℝ RF ξ * t^d.n) :
    ∃ η : ℝ, pull G.w * liftedDet (bigH l.r q c G) = algebraMap ℝ RF η * t^(exponentN d l) := by
  obtain ⟨r,hr⟩ := hy.minor_ne_zero
  have hn : ω r ≠ 0 := embed_ne_zero.mp (by rw [hw r,map_one,one_mul];exact hr)
  have h := (hg.read hn).symm.trans (hw.read hn)
  rw [map_one,map_one,one_mul,he,read_eq,cover_embed] at h
  obtain ⟨a,ha⟩ := arranged_det d l q c G
  rw [arranged_value q c G hl] at ha
  refine ⟨a*ξ,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero (d.L-d.a+l.k) t_ne)
  change _ * (pullHom _ * _) = _
  calc
    _ = pullHom G.w * (t^(d.L-d.a) * (liftedDet (bigH l.r q c G) * t^l.k)) := by
      rw [pow_add];ring
    _ = algebraMap ℝ RF a * (pullHom G.w * (t^(d.L-d.a) *
        (readMat d (graphFrame d l q c G)).det)) := by rw [ha];ring
    _ = _ := by rw [h,map_mul,← hl.exponent hd,pow_add];ring

theorem graphPresentation : GraphPresentation := by
  intro d hd q c e H ω Y hq hf hw hy hp hs
  obtain ⟨l,a,b,hl,ha,hb,hg⟩ := graph_basis hq.1.ne hy hs hp
  obtain ⟨ξ,hξ⟩ := responseLimit d hd q c e H ω Y hq hf hw hp
  obtain ⟨η,hη⟩ := graph_line (G := ⟨a,b,0⟩) hd hl hy hp (hg 0).1 hξ
  exact ⟨l,⟨a,b,η⟩,⟨hl,ha,hb,graph_grade (G := ⟨a,b,η⟩) hd hl (fun n => (hf.2 n).2.1) hw (hg η).1,hη⟩,hg η⟩

end CriticalFeedback.Dilation
