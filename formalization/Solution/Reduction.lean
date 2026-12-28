module

public import Solution.RemovePoles

/-! # Uniform exclusion of large blocks and reduction to the adjacent prefixes -/

public section
noncomputable section
open Matrix Polynomial Filter Topology
namespace CriticalFeedback.Dilation
variable {d : Size} {l : Block}

theorem normalized_small (hd : d.valid) {s : ℕ} (hl : l.r = s+1) (hs : 1 ≤ s)
    {q c : ℕ → ℝ} {G : ℕ → Graph} {Ω : ℕ → Blade (s+s) s} {Z : Blade (s+s) s}
    (h : normalizedGraphs d l s q c G Ω Z) : False := by
  obtain ⟨B,hb,_⟩ := strictLimit_exists d l s hd hl hs q c G Ω Z h
  have hi := (boundaryZeros d l s hd hl hs q c G Ω Z B h hb).1
  obtain ⟨_,ξ,hξ,hw⟩ := pivotLimit d l s hd hl hs q c G Ω Z B h hb
  obtain ⟨i,hr,he⟩ := (rootSeparation d.L ξ q c (fun i => (G i).w)
    (Nat.zero_lt_of_lt hd.a_lt_L) hξ h.1 hw).exists
  have hg := (h.2.1 i).1
  exact hg.2.2.1 (by omega) (removePoles d l hd hg.1 (by omega) hi _ _ _
    (h.1.1 i) hg.2.2.2.1 hr he (l.r-1) (by omega) (by omega))

theorem eventually_small (hd : d.valid) (l : Block) :
    ∀ᶠ z in 𝓝 ((-1:ℝ),(0:ℝ)), ∀ G : Graph,
      validQ z.1 → graphData d l z.1 z.2 G → l.r < 2 := by
  by_contra hh
  have hf := not_eventually.mp hh
  simp only [not_forall,not_lt] at hf
  obtain ⟨z,hz,hg⟩ := frequently_iff_seq_forall.mp hf
  choose G hq hG hr using hg
  let s := l.r-1
  have hl : l.r = s+1 := by have := hr 0;unfold s;omega
  have hs : 1 ≤ s := by have := hr 0;omega
  rw [nhds_prod_eq] at hz
  have ha : approach (fun i => (z i).1) (fun i => (z i).2) :=
    ⟨hq,hz.fst,hz.snd⟩
  obtain ⟨ψ,a,Ω,Z,_,_,h⟩ := normalizeCofactor d l s hd hl hs _ _ G ha hG
  exact normalized_small hd hl hs h

theorem largeGraphs : LargeGraphs := by
  intro d hd
  have ht : ∀ᶠ z in 𝓝 ((-1:ℝ),(0:ℝ)),
      ∀ i ∈ Set.Iic d.m, ∀ k ∈ Set.Iic d.m, ∀ r ∈ Set.Iic d.m, ∀ G : Graph,
        validQ z.1 → graphData d ⟨i,k,r⟩ z.1 z.2 G → r < 2 :=
    (eventually_all_finite (Set.finite_Iic d.m)).mpr fun i _ =>
      (eventually_all_finite (Set.finite_Iic d.m)).mpr fun k _ =>
        (eventually_all_finite (Set.finite_Iic d.m)).mpr fun r _ => eventually_small hd ⟨i,k,r⟩
  obtain ⟨r,hr,he⟩ := Metric.mem_nhds_iff.mp ht
  refine ⟨r,hr,fun q c l G hq ha hb hg => ?_⟩
  have hm : (q,c) ∈ Metric.ball ((-1:ℝ),(0:ℝ)) r := by
    simpa only [Metric.mem_ball,Prod.dist_eq,Real.dist_eq,sub_neg_eq_add,sub_zero,max_lt_iff]
      using And.intro ha hb
  have hl := hg.1
  unfold Block.ok at hl
  exact he hm l.i (Set.mem_Iic.mpr (by omega)) l.k (Set.mem_Iic.mpr (by omega))
    l.r (Set.mem_Iic.mpr (by omega)) G hq hg

theorem reduction : Reduction := by
  intro d hd
  obtain ⟨r,hr,he⟩ := largeGraphs d hd
  refine ⟨r,hr,?_⟩
  intro q c hq ha hb ε H hf
  obtain ⟨ψ,ω,hψ,hw,_,Y,hy,hr',hs⟩ := exteriorCompactness d hd q c ε H hq hf.1
    (fun i => ⟨(hf.2 i).1,(hf.2 i).2.1⟩)
  have hf' : failure d q c (ε ∘ ψ) (H ∘ ψ) :=
    ⟨hf.1.comp hψ.tendsto_atTop,fun i => hf.2 _⟩
  obtain ⟨l,G,hg,hω,_⟩ := graphPresentation d hd q c _ _ ω Y hq hf' hw hy hr' hs
  have hl := (smallGraphs d l q c G hd hq hg (he q c l G hq ha hb hg)).1
  exact ⟨ψ,hψ,survivingPrefixes d l q c G hd hq hg hl _ _ _ hf' hw hω⟩

end CriticalFeedback.Dilation
