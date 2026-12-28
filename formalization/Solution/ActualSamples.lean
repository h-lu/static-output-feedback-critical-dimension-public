module

public import Solution.CloseValues
public import Solution.TwoForms

/-! # Selecting actual approximants along a sequence of first limits -/
public section
noncomputable section
open Matrix Polynomial Filter Topology
namespace CriticalFeedback.Dilation.Move

structure Tracks (d : Size) (γ q : ℝ) (u : Bool) (a : FirstData (layout d)) (ε : ℝ)
    (x : Sample (layout d)) : Prop where
  sample : sampleAt (layout d) q x
  ready : prepared (layout d) q u x
  values : NearValues (layout d) ε (valuesAt (layout d) q x) a.v
  targetJ : NearP ε x.J (J d (center γ q))
  targetW : NearP ε x.W (W d (center γ q))
  formJ : NearM ε (MJ (layout d) q x) a.MJ
  formW : NearM ε (MW (layout d) q x) a.MW
  scaledJ : NearM ε (scaleM (C (δ q)⁻¹) (mpart 1 (MJ (layout d) q x)))
    (scaleM (C (δ q)⁻¹) (mpart 1 a.MJ))
  scaledW : NearM ε (scaleM (C (δ q)⁻¹) (mpart (1-lam d) (MW (layout d) q x)))
    (scaleM (C (δ q)⁻¹) (mpart (1-lam d) a.MW))
  fullW : NearM ε (scaleM (C (δ q)⁻¹) (MW (layout d) q x)) (scaleM (C (δ q)⁻¹) a.MW)

variable {s : Lists} {d : Size} {γ : ℝ} {u : Bool}

theorem actual_graded {q : ℝ} {x : Sample s} (hs : s.valid) (hx : sampleAt s q x) :
    graded s (valuesAt s q x) := by
  obtain ⟨Z,h⟩ := table_of_raw (x := fun _ => x) (q := q) (vlim.const hx.1.1) (vlim.const hx.1.2.1)
  obtain ⟨i,ha,hb,hc,hd⟩ := (h.1.eventually.and (h.2.1.eventually.and
    (h.2.2.1.eventually.and h.2.2.2.eventually))).exists
  exact ⟨hx.Ugrade hs,ha,hb,hc,hd⟩

theorem first.graded {q : ℝ} {a : FirstData (layout d)} (h : first d γ q u a) :
    Move.graded (layout d) a.v := by
  obtain ⟨_,_,_,_,hv,_⟩ := h
  exact hv.graded

theorem first.track {q ε : ℝ} {a : FirstData (layout d)}
    (h : first d γ q u a) (he : 0 < ε) : ∃ x, Tracks d γ q u a ε x := by
  obtain ⟨_,x,⟨hx,hj,hw⟩,hp,hv,hJ,hW⟩ := h
  have ht := tendsto_const_nhds (f := (atTop : Filter ℕ)) (x := (δ q)⁻¹)
  have h : ∀ᶠ i in atTop, Tracks d γ q u a ε (x i) := by
    filter_upwards [hv.near he,near_poly hj he,near_poly hw he,near_form hJ he,near_form hW he,
      near_form ((hJ.part 1).scaled ht) he,near_form ((hW.part (1-lam d)).scaled ht) he,
      near_form (hW.scaled ht) he] with i hi h₁ h₂ h₃ h₄ h₅ h₆ h₇
    exact ⟨hx i,hp i,hi,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩
  obtain ⟨i,hi⟩ := h.exists
  exact ⟨_,hi⟩

variable {q e : ℕ → ℝ} {a : ℕ → FirstData (layout d)} {x : ℕ → Sample (layout d)}
  {z : SecondData (layout d)}

theorem select_samples (ha : ∀ i, first d γ (q i) u (a i)) :
    ∃ (e : ℕ → ℝ) (x : ℕ → Sample (layout d)), Tendsto e atTop (𝓝 0) ∧
      ∀ i, Tracks d γ (q i) u (a i) (e i) (x i) := by
  choose x hx using fun i => (ha i).track (one_div_pos.mpr (Nat.cast_add_one_pos i : (0:ℝ) < i+1))
  exact ⟨_,x,tendsto_one_div_add_atTop_nhds_zero_nat,hx⟩

theorem tracked_targets (hd : d.valid) (hm : d.moving)
    (hq : Tendsto q atTop (𝓝 (-1))) (hv : ∀ i, validQ (q i)) (he : Tendsto e atTop (𝓝 0))
    (h : ∀ i, Tracks d γ (q i) u (a i) (e i) (x i)) :
    PolyLimit (layout d).jGrade (fun i => (x i).J) (J d 0) ∧
    PolyLimit (layout d).wGrade (fun i => (x i).W) (W d 0) := by
  have ht := limit_punctured hq hv
  obtain ⟨hj,hw,_⟩ := target_limits hd hm γ
  exact ⟨poly_transfer he (fun i => (h i).targetJ) (hj.along ht)
      (fun i => (h i).sample.Jgrade (valid hd hm)),
    poly_transfer he (fun i => (h i).targetW) (hw.along ht)
      (fun i => (h i).sample.Wgrade (valid hd hm))⟩

structure Actual (d : Size) (u : Bool) (q : ℕ → ℝ) (x : ℕ → Sample (layout d))
    (v : Values (layout d)) : Prop where
  tends : Tendsto q atTop (𝓝 (-1))
  valid : ∀ i, validQ (q i)
  sample : ∀ i, sampleAt (layout d) (q i) (x i)
  ready : ∀ i, prepared (layout d) (q i) u (x i)
  targetJ : PolyLimit (layout d).jGrade (fun i => (x i).J) (J d 0)
  targetW : PolyLimit (layout d).wGrade (fun i => (x i).W) (W d 0)
  values : limits (layout d) (fun i => valuesAt (layout d) (q i) (x i)) v

theorem Actual.inputs {v : Values (layout d)} (h : Actual d u q x v) :
    Move.inputs (layout d) q x v :=
  ⟨h.tends,fun i => ⟨h.valid i,(h.sample i).1.1,(h.sample i).1.2.1⟩,h.values.2.1⟩

theorem along.actual (h : along d γ u q a z) (hd : d.valid) (hm : d.moving)
    (he : Tendsto e atTop (𝓝 0)) (hx : ∀ i, Tracks d γ (q i) u (a i) (e i) (x i)) :
    Actual d u q x z.v := by
  have hv := fun i => (h.2.1 i).valid
  obtain ⟨hj,hw⟩ := tracked_targets hd hm h.1 hv he hx
  exact ⟨h.1,hv,fun i => (hx i).sample,fun i => (hx i).ready,hj,hw,
    h.2.2.1.transfer he (fun i => (hx i).values)
      (fun i => actual_graded (valid hd hm) (hx i).sample)⟩

theorem second.actual (h : second d γ u z) (hd : d.valid) (hm : d.moving) :
    ∃ q x, Actual d u q x z.v := by
  obtain ⟨q,a,h⟩ := h
  obtain ⟨_,_,he,hx⟩ := select_samples h.2.1
  exact ⟨_,_,h.actual hd hm he hx⟩

end CriticalFeedback.Dilation.Move
