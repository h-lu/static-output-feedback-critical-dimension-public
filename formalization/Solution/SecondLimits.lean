module

public import Solution.MonicSymbols

/-! # Existence of second limits, including both scalar evaluations -/
public section
noncomputable section
open Matrix Polynomial Filter Topology
namespace CriticalFeedback.Dilation.Move
variable {d : Size} {γ : ℝ} {s : Lists} {q : ℕ → ℝ} {x : ℕ → Sample (layout d)}
  {a : ℕ → FirstData (layout d)} {u : Bool} {v : Values (layout d)} {z : SecondData (layout d)}

theorem eval_limits (hd : d.valid) (hm : d.moving) (h : inputs (layout d) q x v)
    (hx : ∀ i, sampleAt (layout d) (q i) (x i))
    (hu : vlim (layout d).h (fun i => covector (layout d) (q i) (x i)) v.U)
    (hj : PolyLimit (layout d).jGrade (fun i => (x i).J) (J d 0))
    (hw : PolyLimit (layout d).wGrade (fun i => (x i).W) (W d 0)) :
    ∃ α β, Tendsto (fun i => (x i).α) atTop (𝓝 α) ∧ Tendsto (fun i => (x i).β) atTop (𝓝 β) := by
  have hs := valid hd hm
  obtain ⟨_,hf,_⟩ := h.plusF hs
  obtain ⟨_,hg,_⟩ := h.topG hs
  obtain ⟨_,_,hJ,hW⟩ := targets hd hm 0
  obtain ⟨α,hα⟩ := scalar_of_evaluation hu hf hj.coeffs hJ (fun i => plus_eval (hx i) hs)
  obtain ⟨β,hβ⟩ := scalar_of_evaluation hu hg hw.coeffs hW (fun i => top_eval (hx i))
  exact ⟨α,β,hα,hβ⟩

theorem moving_values_compact (hd : d.valid) (hm : d.moving)
    (hq : Tendsto q atTop (𝓝 (-1))) (ha : ∀ i, first d γ (q i) true (a i)) :
    ∃ (φ : ℕ → ℕ) (v : Values (layout d)), StrictMono φ ∧
      limits (layout d) (fun i => (a (φ i)).v) v := by
  have hs := valid hd hm
  obtain ⟨e,x,he,hx⟩ := select_samples ha
  have hv := fun i => (ha i).valid
  obtain ⟨hj,hw⟩ := tracked_targets hd hm hq hv he hx
  obtain ⟨φ,U,hφ,hU⟩ := isometry_compact (fun i => (hx i).sample.Ugrade hs)
    (fun i => (hx i).ready.1)
  obtain ⟨ψ,Z,hψ,hZ⟩ := table_compact (fun i => (hx (φ i)).sample) (fun i => (hx _).ready)
  have ht := (hφ.comp hψ).tendsto_atTop
  have hi : inputs (layout d) (q ∘ φ ∘ ψ) (x ∘ φ ∘ ψ) ⟨U,Z,0,0⟩ :=
    ⟨hq.comp ht,fun i => ⟨hv _,(hx _).sample.1.1,(hx _).sample.1.2.1⟩,hZ⟩
  obtain ⟨α,β,hα,hβ⟩ := eval_limits hd hm hi (fun i => (hx _).sample) (hU.along hψ)
    (hj.along ht) (hw.along ht)
  have hl : limits (layout d) (fun i => valuesAt (layout d) (q (φ (ψ i))) (x (φ (ψ i))))
      ⟨U,Z,α,β⟩ := ⟨hU.along hψ,hZ,hα,hβ⟩
  exact ⟨_,_,hφ.comp hψ,hl.transfer (he.comp ht) (fun i => (hx _).values.symm)
    (fun i => (ha _).graded)⟩

theorem extract_second (hd : d.valid) (hm : d.moving)
    (hq : Tendsto q atTop (𝓝 (-1))) (ha : ∀ i, first d γ (q i) true (a i)) :
    ∃ (φ : ℕ → ℕ) (z : SecondData (layout d)), StrictMono φ ∧ along d γ true (q ∘ φ) (a ∘ φ) z := by
  obtain ⟨φ,v,hφ,hv⟩ := moving_values_compact hd hm hq ha
  obtain ⟨ψ,A,B,D,H,hψ,hA,hB,hD,hH⟩ :=
    forms_compact hd hm (hq.comp hφ.tendsto_atTop) (fun i => ha (φ i)) hv.1
  have ht := hφ.comp hψ
  exact ⟨_,⟨v,mpart 0 A,mpart (lam d) B,D,H⟩,ht,hq.comp ht.tendsto_atTop,
    fun i => ha _,hv.along hψ,(hA.part 0).raise (Nat.div_le_self _ _),
    (hB.part (lam d)).raise (Nat.div_le_self _ _),hD,hH⟩

theorem secondLimits : SecondLimits := by
  rintro d hd hm γ ⟨q,hq,hs⟩
  obtain ⟨r,hr,h⟩ := firstLimits d hd hm γ
  have ht : ∀ᶠ i in atTop, |q i+1| < r := by
    simpa [Real.dist_eq] using (Metric.tendsto_nhds.mp hq r hr)
  obtain ⟨φ,hφ,hp⟩ := eventually_strict ht
  choose a ha using fun i => h _ (hs _).1 (hp i) (hs _).2
  obtain ⟨_,z,_,hz⟩ := extract_second hd hm (hq.comp hφ.tendsto_atTop) ha
  exact ⟨z,_,_,hz⟩

theorem along.subseq {φ : ℕ → ℕ} (h : along d γ u q a z) (hφ : StrictMono φ) :
    along d γ u (q ∘ φ) (a ∘ φ) z := by
  obtain ⟨hq,ha,hv,hj,hw,hJ,hW⟩ := h
  exact ⟨hq.comp hφ.tendsto_atTop,fun i => ha _,hv.along hφ,hj.along hφ,hw.along hφ,
    hJ.along hφ,hW.along hφ⟩

end CriticalFeedback.Dilation.Move
