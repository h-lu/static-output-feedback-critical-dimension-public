module

public import Solution.LeadingWedge

/-! # The extra form in the exceptional equal odd case vanishes on the kernel -/
public section
noncomputable section
open Matrix Polynomial Finset Filter Topology
namespace CriticalFeedback.Dilation.Move
variable {d : Size} {γ : ℝ} {z : SecondData (layout d)}

theorem second.rho_ne (h : second d γ false z) (hd : d.valid) (ho : equalOdd d) :
    rho d z ≠ 0 := by
  intro hn
  have hm : d.moving := .inl ho.1
  obtain ⟨hx,_,_,_,hH,_⟩ := ho.dims hd
  obtain ⟨_,hr,_,hgr,hk,_⟩ := endpoints d hd hm _ _ _ h
  have hl := ell_ge hd
  rw [hH] at hr
  have hu : gradeV (↑(ell d-1:ℕ)) z.v.R := by
    intro i
    have hh : C ((z.v.R i).coeff (ell d)) = 0 := congrFun hn i
    exact ((hr i).drop (C_eq_zero.mp hh)).mono (by omega)
  have he := hu.saving hgr.1 (fun i hi => (hk _ _ (atA _) i hi).1)
  change grade _ (applyV z.v.R z.v.Astar) at he
  obtain ⟨_,_,_,_,_,_,hA,_⟩ := reducedForms d hd hm _ _ h
  rw [hA] at he
  obtain ⟨hE,hL,_⟩ := node_degrees hd hm
  have := he.resolve_left hE.ne_zero
  omega

theorem leadingException : LeadingException := by
  intro d hd ho γ z hz
  have hn := hz.rho_ne hd ho
  have hw := hz.rho_wedge hd ho
  have hc := hz.rho_columns hd ho
  exact ⟨hn,hw,hc.1,hc.2,fun _ _ => hw.test_kernel hn⟩

end CriticalFeedback.Dilation.Move

