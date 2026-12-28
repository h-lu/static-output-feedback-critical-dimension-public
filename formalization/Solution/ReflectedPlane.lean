module

public import Solution.ReflectAdjust

/-! # The dilated planes limit to a transversal reflected pair -/

public section
noncomputable section
open Matrix Polynomial Filter
namespace CriticalFeedback.Dilation
open Bridge
variable {s n m k : ℕ} {q c : ℕ → ℝ} {d : Size} {l : Block}
  {G : ℕ → Graph} {Ω : ℕ → Blade (s+s) s} {Z : Blade (s+s) s}

@[expose] def moving (h : approach q c) (i : ℕ) := twisted (h.1 i).1.ne (c i) 1

theorem moving_real (h : approach q c) (i : ℕ) (x : ℝ) :
    moving h i (algebraMap ℝ RF x) = algebraMap ℝ RF x := by
  rw [moving,← twist_eq,twist_real (h.1 i).1.ne]

theorem moving_chart (h : approach q c) {u : ℕ → Blade n m} {w : Blade n m}
    (hu : bladeLim k u w) {r} (hr : w r ≠ 0) :
    MatLim (fun i => (inChart (u i) r).map (moving h i)) ((inChart w r).map flipHom) := by
  intro x y
  simp only [Matrix.map_apply,inChart,of_apply,map_mul,map_inv₀]
  exact ((h.flip (hu r)).inv ((map_ne_zero_iff _ flipHom.injective).mpr
    (embed_ne_zero.mpr hr))).mul (h.flip (hu _))

theorem adjusted_map {f : RF →+* RF} (hf : ∀ x, f (algebraMap ℝ RF x) = algebraMap ℝ RF x)
    (Y : TwinFrame s) :
    (adjust Y).map f = stack (upper (Y.map f)) (diagSign s * (lower (Y.map f) -
      (f t) • (subdiags s 1 * upper (Y.map f)))) := by
  rw [adjust,map_stack,Matrix.map_mul,Matrix.map_sub _ (map_sub _),map_scalar,Matrix.map_mul,
    subdiags_map,diag_map hf]
  rfl

theorem moving_adjust (h : approach q c) {Y : ℕ → TwinFrame s} {U : TwinFrame s}
    (hy : MatLim (fun i => (Y i).map (moving h i)) (U.map flipHom)) :
    MatLim (fun i => (adjust (Y i)).map (moving h i)) ((adjust U).map flipHom) := by
  simp only [fun i => adjusted_map (moving_real h i) (Y i),adjusted_map flip_real]
  exact hy.top.rows ((MatLim.const _).mul (hy.bot.sub
    (((MatLim.const _).mul hy.top).smul h.variable)))

theorem normalizedGraphs.transported (h : normalizedGraphs d l s q c G Ω Z)
    {r} (hr : Z r ≠ 0) : Transport flipHom (inChart Z r) := by
  let Y i := inChart (Ω i) r
  have hy : MatLim Y (inChart Z r) := h.2.2.chart hr
  have ht := hy.adjusted.mixed
  have hh := moving_adjust h.1 (moving_chart h.1 h.2.2 hr)
  have hm := (ht.unadjusted h.1.variable).submat r id
  refine spanCols_le_iff_mul.mpr ⟨_,ht.eq (hh.mul hm) ?_⟩
  filter_upwards [(h.2.2 r).coeffs.eventually_ne hr] with i hi
  have hs : represents (Ω i) (G i).w (omegaGraph s (q i) (c i) (G i)) := (h.2.1 i).2.1
  exact ((omega_transport _ (h.1.1 i) _ _).basis (hs.chart_span hi)).chart
    (moving_real h.1 i) (hs.chart_rows hi)

theorem normalizedGraphs.mass (h : normalizedGraphs d l s q c G Ω Z) :
    Dilation.mass Z = 1 := h.2.2.mass_one fun i => (h.2.1 i).2.2

theorem reflectedPlane : ReflectedPlane := by
  intro d l s _ _ hs q c G Ω Z h
  obtain ⟨r,hr⟩ := mass_ne (h.mass.trans_ne one_ne_zero)
  obtain ⟨ht,hp⟩ := h.2.2.normalize hr (fun i => ⟨_,_,(h.2.1 i).2.1⟩)
  let D := scaleRow s (embed (Z r))
  have hd : D.det = embed (Z r) := scaleRow_det hs _
  have hn : D.det ≠ 0 := hd.trans_ne (embed_ne_zero.mpr hr)
  have hy : Frame (inChart Z r) := frame_of_submatrix (r := r) (by rw [ht,det_one];exact one_ne_zero)
  have hu := (h.transported hr).basis (spanCols_mul _ hn)
  rw [Transport,← flip_as_hom] at hu
  exact ⟨h.mass,_,hy.mul hn,fun I => by rw [map_one,one_mul,det_submatrix_mul,hd,hp I],
    hu,(middleBlock _ _ (hy.mul hn) hu).2⟩

end CriticalFeedback.Dilation
