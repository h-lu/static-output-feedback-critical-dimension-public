module

public import Solution.SharpDivisibility
public import Solution.SimpleRoots

/-! # Extraction of full sharp data and continuation of the simple roots -/
public section
noncomputable section
open Polynomial Finset Filter Topology Asymptotics
namespace CriticalFeedback.Reflection
variable {a : ℕ} {e : Grades} {l : FiniteData} {M : Moments ℝ a} {y χ : Weights a}
  {ρ : ℕ → ℝ} {v : ℕ → Chart}

variable {c D p : RPoly} {b u : ℝ}

theorem ScaleData.sharp (s : ScaleData a e ρ v c D p b u)
    (h : recovered a e y χ ρ v l) (ha : 1 ≤ a) (hg : e.ok a) (hm : Positive a M)
    (hr : Rule a M y χ) (hl : l.ok a e) (hrig : l.rigid a e) :
    SharpLimit a e M y χ ρ v c D := by
  obtain ⟨hz,hn⟩ := s.moments h ha hg hr
  exact ⟨s.normC,s.normD,s.cLimit,s.dLimit,s.hLimit,⟨u,s.pos,s.ratio⟩,s.piLimit h ha hg hr,
    ⟨of_norm_one s.normC,s.degreeC ha hg hm hz,s.degreeD h ha hg hm hr hl hrig,
      s.missing h ha hg hrig.1,hz,s.div h ha hg hr hl hrig⟩,hn⟩

theorem sharpExtraction : SharpExtraction := by
  intro a e M y χ ρ v l ha hg hm hr h hl hrig
  obtain ⟨φ,c,D,p,b,u,hφ,s⟩ := h.extract ha hg hm hr
  exact ⟨φ,c,D,hφ,s.sharp (h.along hφ.tendsto_atTop) ha hg hm hr hl hrig⟩

theorem rootTracks : RootTracks := by
  intro a e M y χ ρ v c D _ _ _ h α hα hd
  have ht := h.2.2.2.1
  have hn : D ≠ 0 := of_norm_one h.2.1
  obtain ⟨z,hz,hz'⟩ := Converges.continue_root ht (z := α)
    (by rw [atC_map];exact hα) (by rw [derivative_map,atC_map];exact hd)
  refine ⟨z,hz,?_⟩
  filter_upwards [hz',(CLimit.of_real ht).nonzero (Polynomial.map_ne_zero hn)] with i hi hi'
  rw [atC_map,unitScale,atC_mul,atC_C,atC_dilate] at hi
  refine (mul_eq_zero.mp hi).resolve_left ?_
  intro he
  have hh := Complex.ofReal_eq_zero.mp he
  exact hi' (by rw [unitScale,hh,map_zero,zero_mul,Polynomial.map_zero])

end CriticalFeedback.Reflection
