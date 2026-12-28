module

public import Solution.TwoLimit

/-! # A simultaneous perturbation and induction by halving -/

public section
noncomputable section
open Polynomial Filter Topology

namespace CriticalFeedback.Two
variable {d k ℓ : ℕ} {T : RPoly} {M : RPoly → RPoly}

theorem eventually_excludes (hd : Admissible d) (ht : Target d T) (hℓ : 1 ≤ ℓ)
    (hm : step d ℓ T M) (k : ℕ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ f g : RPoly, ∀ h : Fin ℓ → RPoly, Data d k h f g →
      OffLine (alternating (perturb ε M) h f g) T := by
  by_contra hbad
  have hbad' : ∃ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ ∃ (f g : RPoly) (h : Fin ℓ → RPoly),
      Data d k h f g ∧ ∃ c, alternating (perturb ε M) h f g = C c * T := by
    have hh := not_eventually.mp hbad
    apply (hh.and_eventually (show ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε from self_mem_nhdsWithin)).mono
    rintro ε ⟨he,hpos⟩
    unfold OffLine at he
    push Not at he
    exact ⟨hpos,he⟩
  obtain ⟨ε,hε,hfail⟩ := frequently_iff_seq_forall.mp hbad'
  have hn (n : ℕ) : ∃ (b : Fin ℓ → RPoly) (F G : RPoly), UnitData d k b F G ∧
      ∃ c, alternating (perturb (ε n) M) b F G = C c * T := by
    obtain ⟨hp,f,g,h,ha,c,he⟩ := hfail n
    obtain ⟨b,F,G,z,hu,_,hz⟩ := normalizeTuple d k ℓ h f g _
      (perturb_operator hp.ne' hd.1 hm.operator) ha
    exact ⟨b,F,G,hu,z*c,by rw [hz,he,map_mul,mul_assoc]⟩
  choose b F G hb using hn
  obtain ⟨_,h,f,g,_,ha,_,_,_,he,t,hodd⟩ := dividedLimit d k ℓ T M hd ht hℓ hm ε b F G hε hb
  obtain ⟨_,a,P,Q,B,D,_,_,hi,_,hs,_,_,hne,hb',he'⟩ := descend_zero ha.1 he
  exact (doubledTest d ℓ T M hd ht hℓ hm P Q B D hi hs hne
    (fun i => (hb' i).2.2)).1 t (he'.symm.trans hodd)

theorem smallPerturbation : SmallPerturbation := by
  intro d ℓ T M hd ht hℓ hm
  have he := (eventually_all_finite (Set.finite_Iic d)).mpr
    (fun k _ => eventually_excludes hd ht hℓ hm k)
  filter_upwards [he,show ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε from self_mem_nhdsWithin] with ε hh hp
  exact ⟨perturb_operator hp.ne' hd.1 hm.operator,fun k f g h ha => hh k ha.2.1 f g h ha⟩

theorem Admissible.half (hd : Admissible d) (he : Even d) : Admissible (d/2) := by
  obtain ⟨s,hs⟩ := he
  have hb : ¬ ∃ k : ℕ, d/2 = 2^k := by
    rintro ⟨k,hk⟩
    apply hd.2
    exact ⟨k+1,by rw [pow_succ,← hk];omega⟩
  refine ⟨?_,hb⟩
  have h3 := hd.1
  have h2 : d/2 ≠ 2 := fun e => hb ⟨1,by simpa using e⟩
  omega

theorem works_of_admissible {d : ℕ} (hd : Admissible d) {T : RPoly} (ht : Target d T)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : ∃ L, Works d ℓ T L := by
  have hs : ∃ M, step d ℓ T M := by
    rcases Nat.even_or_odd d with he|ho
    · have hh := hd.half he
      have ht' : Target (d/2) (oddPart T) := by
        obtain ⟨h1,h2,_⟩ := oddRootDescent d hd.1 T ht
        obtain ⟨i,hi⟩ := he
        exact ⟨by omega,h2⟩
      obtain ⟨M,hM⟩ := works_of_admissible hh ht' (show 1 ≤ 2*ℓ by omega)
      exact ⟨M,Or.inr ⟨he,hh,ht',hM⟩⟩
    · exact ⟨_,Or.inl ⟨ho,rfl⟩⟩
  obtain ⟨M,hM⟩ := hs
  obtain ⟨ε,he⟩ := (smallPerturbation d ℓ T M hd ht hℓ hM).exists
  exact ⟨perturb ε M,he⟩
termination_by d
decreasing_by have := hd.1;omega

theorem tupleExclusion : TupleExclusion := fun _ hd _ ht _ hℓ => works_of_admissible hd ht hℓ

end CriticalFeedback.Two
