module

public import Solution.AlternantTest
public import Solution.OddInterpolation
public import Solution.RealSharpPairs
public import Solution.Rigidity

/-! # Contradiction from the full set of opposite pairs -/
public section
noncomputable section
open Polynomial Finset Filter Topology Asymptotics
namespace CriticalFeedback.Reflection
variable {a : ℕ} {e : Grades} {l : FiniteData} {M : Moments ℝ a} {y χ : Weights a}
  {ρ : ℕ → ℝ} {v : ℕ → Chart}

variable {D p : RPoly} {α : Fin (e.ℓ+1) → ℂ}

theorem Paired.at_roots (h : Paired a e (D.map Complex.ofRealHom) (p.map Complex.ofRealHom) α)
    (i : Fin (e.ℓ+1)) : atC D (α i) = 0 ∧ atC D (-α i) = 0 := by
  rw [← atC_map,← atC_map,h.2.2.1,eval_mul,eval_mul,eval_prod,eval_prod]
  constructor
  · rw [prod_eq_zero (mem_univ i) (by rw [eval_mul,eval_sub,eval_X,eval_C,sub_self,zero_mul]),
      mul_zero]
  rw [prod_eq_zero (mem_univ i) (by rw [eval_mul,eval_add,eval_X,eval_C,neg_add_cancel,mul_zero]),
    mul_zero]

theorem Paired.simple (h : Paired a e (D.map Complex.ofRealHom) (p.map Complex.ofRealHom) α)
    (i : Fin (e.ℓ+1)) : atC (derivative (evenProduct p)) (α i) ≠ 0 ∧
      atC (derivative (evenProduct p)) (-α i) ≠ 0 := by
  have he := (h.2.2.2.1 i).2
  simp only [← atC_map,← derivative_map,evenProduct,negArg,Polynomial.map_mul,
    Polynomial.map_comp,Polynomial.map_neg,Polynomial.map_X]
  exact he

theorem simple_of_dvd {x : ℂ} (hd : D ∣ p) (hz : atC D x = 0)
    (hp : atC (derivative p) x ≠ 0) : atC (derivative D) x ≠ 0 := by
  obtain ⟨q,rfl⟩ := hd
  intro he
  apply hp
  rw [derivative_mul,atC_add,atC_mul,atC_mul,hz,he,zero_mul,zero_mul,zero_add]

theorem SharpLimit.impossible {c : RPoly} (s : SharpLimit a e M y χ ρ v c D)
    (h : recovered a e y χ ρ v l) (ha : 1 ≤ a) (hg : e.ok a) (hm : Positive a M)
    (hr : Rule a M y χ) (hl : l.ok a e) (hrig : l.rigid a e) (hgen : Generic a M) : False := by
  have hs : sharpCond a e M c D := s.2.2.2.2.2.2.2.1
  obtain ⟨α,hα⟩ := realSharpPairs a e M c D ha hg hrig.1 hgen hs
  have ht (i : Fin (e.ℓ+1)) : ∃ z w : ℕ → ℂ,
      Track a e ρ v z (α i) ∧ Track a e ρ v w (-α i) ∧
      IsBigO atTop (fun n => z n+w n) (fun n => (ρ n)^(order a e)) := by
    obtain ⟨hz,hw⟩ := hα.at_roots i
    obtain ⟨hd,hd'⟩ := hα.simple i
    have hv : D ∣ evenProduct (piStar a M (Hsharp c D)) := hs.2.2.2.2.2
    obtain ⟨z,hz'⟩ := rootTracks a e M y χ ρ v c D ha hg h.1 s (α i) hz (simple_of_dvd hv hz hd)
    obtain ⟨w,hw'⟩ := rootTracks a e M y χ ρ v c D ha hg h.1 s (-α i) hw (simple_of_dvd hv hw hd')
    exact ⟨z,w,hz',hw',(rootSeparation a e M y χ ρ v l c D (α i) z w ha hg hm hr h hl hrig s
      hz' hw' hd).2.2⟩
  choose z w hzw using ht
  obtain ⟨hn,_,hb⟩ := oddInterpolation a e l ρ v α z w ha hg hl hrig h.1 h.2.2.2.2.1
    h.core hα.1 hα.2.1 hzw
  exact alternantTest a e α _ hα.1 hn hα.2.2.2.2 hb

theorem iterated.impossible {w : ℕ → Scaled} (h : iterated a e y χ ρ w l)
    (ha : 1 ≤ a) (hg : e.ok a) (hm : Positive a M) (hr : Rule a M y χ)
    (hgen : Generic a M) : False := by
  have hl := h.2.2.2.2.2
  have ht := rigidity a e l ha hg hl
  have hh := (exactScale a e M y χ ρ w l ha hg hm hr h ht.2.2.2.1).2
  obtain ⟨φ,c,D,hφ,hs⟩ := sharpExtraction _ _ _ _ _ _ _ _ ha hg hm hr hh hl ht
  exact hs.impossible (hh.along hφ.tendsto_atTop) ha hg hm hr hl ht hgen

end CriticalFeedback.Reflection
