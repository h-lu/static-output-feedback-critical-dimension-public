module

public import Solution.AvoidAdjacent

/-! # The quantifiers of the dilation construction on unrestricted real frames -/
public section
noncomputable section
open Matrix Polynomial Filter Topology
open scoped Classical
namespace CriticalFeedback.Dilation
variable {d : Size} {q c ε : ℝ}

theorem fails_frame (hd : d.valid) (h : ¬succeeds d q c ε) :
    ∃ H : Generators d.m, paired d.D d.dG H ∧
      ∃ ξ : ℝ, response d q c ε H = algebraMap ℝ RF ξ * Bridge.t^d.n := by
  unfold succeeds Bridge.Missing at h
  push Not at h
  obtain ⟨c₀,Y,hy,hn⟩ := h
  obtain ⟨he,hr⟩ := (frameCoordinates d hd c₀ q c ε).2 Y
  have hp := he.mp hy
  refine ⟨_,hp,?_⟩
  obtain ⟨P,hP,hF⟩ := (grades d hd q c ε _ hp.1 hp.2.1).2
  by_contra! hc
  apply hn
  refine ⟨P,hP,hr.trans hF,fun ξ hξ => hc ξ ?_⟩
  rw [hF,hξ,map_mul,embed_C,map_pow]
  rfl

theorem exclude_failure (hd : d.valid) (hn : ¬ adjacent d q c)
    (hr : ∀ (ε : ℕ → ℝ) (H : ℕ → Generators d.m), failure d q c ε H →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ adjacentLimit d q c (H ∘ ψ)) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), succeeds d q c ε := by
  by_contra hh
  have ht := (not_eventually.mp hh).and_eventually
    (show ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε from eventually_mem_nhdsWithin)
  obtain ⟨ε,hε,h⟩ := frequently_iff_seq_forall.mp ht
  choose H hH hξ using fun i => fails_frame hd (h i).1
  obtain ⟨ψ,_,hψ⟩ := hr _ H ⟨hε,fun i => ⟨(h i).2,hH i,hξ i⟩⟩
  exact hn ⟨_,fun i => hH (ψ i),hψ⟩

theorem uniformChoice : UniformChoice := by
  intro d hd
  obtain ⟨B,hB,ha⟩ := avoidAdjacent d hd
  obtain ⟨r,hr,h⟩ := reduction d hd.1
  refine ⟨B,hB,fun γ hγ => ?_⟩
  obtain ⟨ρ,hρ,hq⟩ := ha γ hγ
  have ht : ∀ᶠ q in 𝓝 (-1:ℝ), |q+1| < ρ ∧ |multiplier d q+1| < r ∧ |offset d γ q| < r := by
    have h₀ : ∀ᶠ q in 𝓝 (-1:ℝ), dist q (-1) < ρ := Metric.ball_mem_nhds _ hρ
    simpa only [Real.dist_eq,sub_neg_eq_add,sub_zero] using h₀.and
        ((Metric.tendsto_nhds.mp (multiplier_limit d) r hr).and
          (Metric.tendsto_nhds.mp (offset_limit d γ) r hr))
  obtain ⟨R,hR,h'⟩ := Metric.eventually_nhds_iff.mp ht
  refine ⟨R,hR,fun q hv hh => ?_⟩
  obtain ⟨h₁,h₂,h₃⟩ := h' (y := q) (by simpa only [Real.dist_eq,sub_neg_eq_add] using hh)
  obtain ⟨hv',hn⟩ := hq q hv h₁
  obtain ⟨η,hη,he⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (exclude_failure hd.1 hn (h _ _ hv' h₂ h₃))
  exact ⟨η,hη,fun _ hp hl => he ⟨hp,hl⟩⟩

theorem dilationConstruction : DilationConstruction := by
  intro d hd he
  have ha := (dimensions d hd).2.2.2.2.2.1.mpr he
  obtain ⟨B,hB,h⟩ := uniformChoice d ha
  let γ := B+1
  obtain ⟨ρ,hρ,hr⟩ := h γ ((lt_add_one B).trans_le (le_abs_self _))
  let q := -1-ρ/2
  have hq : validQ q := ⟨by unfold q;linarith,by unfold q;linarith⟩
  obtain ⟨η,hη,hε⟩ := hr q hq (by rw [abs_lt]; unfold q;constructor <;> linarith)
  refine ⟨_,offset d γ q,hq.multiplier d,fun hc => ite_eq_left hc,?_⟩
  filter_upwards [Ioo_mem_nhdsGT hη] with ε he'
  exact hε ε he'.1 he'.2

theorem missing (hd : d.allowed) :
    ∃ (k : ℤ) (V : Mat RF d.m (d.m+d.p)), Bridge.Missing k V := by
  obtain ⟨θ,c,_,_,he⟩ := dilationConstruction d hd.1 ((dimensions d hd.1).2.2.2.2.2.1.mp hd)
  obtain ⟨ε,hε⟩ := he.exists
  exact ⟨_,_,hε 0⟩

end CriticalFeedback.Dilation
