module

public import Solution.DividedLimit
public import Solution.ClosedDivisibility
public import Support.Iterated

/-! # Closed chart equations as the dilation tends to reflection -/
public section
noncomputable section
open Polynomial Filter Topology Finset
namespace CriticalFeedback.Reflection
variable {a n : ℕ} {e : Grades} {y χ : Weights a} {ρ lam : ℝ}
  {l : ℕ → ℝ} {v : ℕ → Chart} {V : Chart}

theorem split_limit {p : ℕ → RPoly} {P : RPoly} (hp : PolyLimit n p P) (x : ℝ) (k : ℕ) :
    CoeffTendsto atTop (fun i => splitTerm k (p i) x) (splitTerm k P x) := by
  simp only [splitTerm_alt]
  exact ((CoeffTendsto.const _ _).mul (divided_limit hp tendsto_const_nhds).coeffs).add
    ((CoeffTendsto.const _ _).mul hp.coeffs)

theorem chart_reversal_limit (ha : 1 ≤ a) (ht : Tendsto l atTop (𝓝 lam))
    (h : ∀ᶠ i in atTop, (v i).ok a e y χ ρ (l i))
    (hx : coreLimit e (fun i => (v i).core) V.core)
    (hu : PolyLimit (e.s₀+K₀ a) (fun i => (v i).u) V.u)
    (hp : PolyLimit e.s₀ (fun i => (v i).π₀) V.π₀) :
    V.reversal a e y χ ρ lam := by
  have hH := hx.H ha (h.mono fun _ hi => hi.1) ht
  apply (reversal_iff hu.1).mpr
  apply ((hu.scaled (ht.pow (e.M a))).reflect.coeffs).unique
    (((CoeffTendsto.const _ (X^(K₀ a))).mul hp.coeffs).add
      (CoeffTendsto.sum (fun i _ => (split_limit hH (ρ*y i) (K₀ a)).C_mul
        (tendsto_const_nhds (x := χ i)))))
  exact h.mono fun i hi => (reversal_iff hi.2.2.2.2.2.1).mp hi.2.2.2.2.1

theorem chart_closed (ha : 1 ≤ a) (hg : e.ok a) (hl : lam ≠ 0)
    (ht : Tendsto l atTop (𝓝 lam)) (h : ∀ᶠ i in atTop, (v i).ok a e y χ ρ (l i))
    (hx : coreLimit e (fun i => (v i).core) V.core)
    (hu : PolyLimit (e.s₀+K₀ a) (fun i => (v i).u) V.u)
    (hp : PolyLimit e.s₀ (fun i => (v i).π₀) V.π₀)
    (hb : Tendsto (fun i => (v i).β) atTop (𝓝 V.β)) :
    V.ok a e y χ ρ lam := by
  have hc := h.mono fun _ hi => hi.1
  have hv := hx.closed hc
  have hd := hx.D ha hc ht
  have hy := hx.Y ha hc ht
  have hn := (hv.DY_ne ha hg hl).1
  have hrev := chart_reversal_limit ha ht h hx hu hp
  refine ⟨hv,hp.1,?_,?_,hrev,high_law hu.1 hrev⟩
  · have ht' := ((hu.scaled (ht.inv₀ hl)).prod (dilated_limit hu ht)).prod hx.2.2.2
    exact dvd_limit hd.coeffs (ht'.sub (hy.scaled hb)) hn (h.mono fun _ hi => hi.2.2.1)
  have hH := hx.H ha hc ht
  have hPi := hp.add (dividedSum_limit hH (tendsto_const_nhds (x := ρ)) a y χ)
  let k := (e.s₀:ℤ)-1-2*(e.M a:ℤ)
  have hprod := ((hPi.scaled (ht.zpow₀ k (.inl hl))).prod
    (dilated_limit hPi (ht.inv₀ hl))).prod hx.2.2.2.reflect
  exact dvd_limit hd.reflect.coeffs (hprod.sub (hy.reflect.scaled hb))
    (reflect_eq_zero_iff.not.mpr hn) (h.mono fun _ hi => hi.2.2.2.1)

end CriticalFeedback.Reflection
