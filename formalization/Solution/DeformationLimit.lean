module

public import Solution.ReciprocalChart
public import Support.Iterated

/-! # Chart data obtained from arbitrarily small unsuccessful deformations -/
public section
noncomputable section
open Matrix Polynomial Filter Topology
namespace CriticalFeedback.Reflection
variable {a J' : ℕ} {D : Nodes J'} {lam : ℝ}

theorem constant_frame {R : Mat RF 3 (N a)} (h : ¬nonconstantDet R) :
    ∃ (Y : Three a) (c : ℝ), Y ∈ stiefel 3 (N a) ∧ ratDet R Y = scalar c := by
  unfold nonconstantDet at h
  push Not at h
  obtain ⟨Y,hy,c,hc⟩ := h
  obtain ⟨T,_,ht⟩ := normalize_real hy
  refine ⟨Y*T,c*T.det,ht,?_⟩
  rw [ratDet,Matrix.map_mul,← Matrix.mul_assoc,det_mul,det_map_ring]
  change ratDet R Y * _ = _
  rw [hc,scalar,map_mul]

theorem bad_sequence (ha : 1 ≤ a) (hd : Valid a D) (hl : lam < 0)
    (hh : ∃ᶠ s in 𝓝[>] (0 : ℝ), ¬nonconstantDet (matrix a D lam s)) :
    ∃ (s c : ℕ → ℝ) (Y : ℕ → Three a) (Y₀ : Three a),
      BadFrames a D lam s c Y ∧ Tendsto Y atTop (𝓝 Y₀) := by
  have ht : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s ∧ (system a D lam s).det ≠ 0 :=
    eventually_mem_nhdsWithin.and ((nodeSystem a _ D lam ha hd hl).2.2.1.filter_mono nhdsWithin_le_nhds)
  obtain ⟨s,hs,he⟩ := frequently_iff_seq_forall.mp (hh.and_eventually ht)
  choose Y c hY using fun i => constant_frame (a := a) (he i).1
  have : FirstCountableTopology (Three a) :=
    inferInstanceAs (FirstCountableTopology (Fin (N a) → Fin 3 → ℝ))
  obtain ⟨Y₀,_,φ,hφ,hlim⟩ := compact_stiefel.tendsto_subseq (x := Y) (fun i => (hY i).1)
  exact ⟨s ∘ φ,c ∘ φ,Y ∘ φ,Y₀,⟨hs.comp hφ.tendsto_atTop,
    fun i => ⟨(he _).2.1,(he _).2.2,hY (φ i)⟩⟩,hlim⟩

theorem deformationLimit : DeformationLimit := by
  intro a M y χ ρ lam ha hr hp hl hh
  have hd := hr.valid hp
  obtain ⟨s,c,Y,Y₀,hb,hy⟩ := bad_sequence ha hd hl.1 hh
  obtain ⟨_,_,_,_,_,_,l,_,w,Z,β,he,_,hs,_⟩ :=
    scalarLimit a _ _ _ _ _ _ _ ha hd hl hb hy
  obtain ⟨e,C,U,W,hg,hb',ht,hc,_⟩ := commonFactors a lam l ha he.1 hl.1 hl.2.1
  obtain ⟨v,_,_,_,_,_,_,_,_,hv,_⟩ :=
    reciprocalChart a M y χ ρ lam β l e C W U w Z ha hr hp hl he.1 hg hb' ht hc hs
  exact ⟨e,v,hg,hv⟩

end CriticalFeedback.Reflection
