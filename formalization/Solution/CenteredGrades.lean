module

public import Solution.ListCapacity
public import Support.Displacement

/-! # Lengths and grades of the lists before reversal -/
public section
noncomputable section
open Polynomial Matrix Finset Filter Topology
namespace CriticalFeedback.Dilation
variable {d : Size}

theorem Size.valid.L_eq (hd : d.valid) : d.L = 2*d.a*d.b + d.a + d.e*d.b := by
  have h := hd.n_eq
  unfold Size.n Size.m Size.p at h
  nlinarith

theorem Size.valid.g_eq (hd : d.valid) : d.g + 1 = d.a+d.e := by
  have := hd.1
  unfold Size.g
  omega

theorem Size.valid.dG_eq (hd : d.valid) : d.dG = d.g+d.b := by
  have := hd.1
  unfold Size.dG Size.g Size.D
  omega

namespace Centered

theorem valid (hd : d.valid) : (layout d).valid := by
  have := (dimensions d hd).2.2.2.1
  exact ⟨hd.1,this,Nat.le_add_right _ _,by change d.g ≤ d.dG;rw [hd.dG_eq];omega⟩

theorem length (hd : d.valid) : (layout d).n = d.m := (dimensions d hd).2.2.1

theorem commonGrade (hd : d.valid) :
    (layout d).h = ((layout d).f+(layout d).g)*(d.b+1) := by
  simp only [Lists.h,layout,Size.D,hd.dG_eq,show d.a+d.b+1-d.a=d.b+1 by omega,
    show d.g+d.b+1-d.g=d.b+1 by omega,add_mul]

theorem L_grade (hd : d.valid) : d.L+d.g = (layout d).h + d.b := by
  rw [commonGrade hd,hd.L_eq]
  change _ = (d.a+d.g)*(d.b+1)+d.b
  nlinarith [congrArg (· * d.b) hd.g_eq]

theorem j_grade (hd : d.valid) : (layout d).jGrade = top d := by
  have he := L_grade hd
  have := hd.g_eq
  have := hd.a_lt_L
  unfold Lists.jGrade top
  change (layout d).h + (d.a+d.b) - 2*d.a = _
  omega

theorem w_grade (hd : d.valid) : (layout d).wGrade = d.L := by
  have he := L_grade hd
  unfold Lists.wGrade
  change (layout d).h + d.dG - 2*d.g = _
  rw [hd.dG_eq]
  omega

theorem odd_g (hd : d.valid) (hc : d.centered) : Odd (layout d).g := by
  have := hd.g_eq
  change Odd d.g
  simp only [Size.centered,Nat.even_iff,Nat.odd_iff] at hc ⊢
  omega

theorem top_add (hd : d.valid) : top d+1 = d.L+d.e := by
  have := hd.a_lt_L
  unfold top;omega

theorem parity_L (hd : d.valid) (hc : d.centered) : d.L%2 = d.e := by
  rw [hd.L_eq]
  rcases hc with ⟨he,ha⟩|⟨he,ha,hb⟩
  · rw [he,Nat.zero_mul]
    rw [Nat.even_iff] at ha
    rw [mul_assoc];omega
  · rw [he,one_mul]
    rw [Nat.even_iff] at hb
    rw [Nat.odd_iff] at ha
    rw [mul_assoc];omega

theorem parity_ell (hd : d.valid) (hc : d.centered) :
    2*ell d + d.e = d.L ∧ 2*ell d = d.L-d.e := by
  have := parity_L hd hc
  have := hd.a_lt_L
  have := hd.2.2.1
  unfold ell
  omega

end Centered
end CriticalFeedback.Dilation
