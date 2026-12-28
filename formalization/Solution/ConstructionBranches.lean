module

public import Solution.DilationConstruction
public import Solution.EvenPair
public import Solution.TwoRows

/-! # Frame obstructions in the two-channel, even-pair and dilation cases -/
public section
noncomputable section
open Matrix Polynomial
namespace CriticalFeedback
variable {m p : ℕ}

theorem Bridge.Witness.missing {V : Mat RPoly m (m+p)} (h : Bridge.Witness V) :
    Bridge.Missing 0 (V.map embed) := by
  intro Y hy
  refine ⟨_,Bridge.plane_degree V h.1.2.1 Y,?_,h.2.2 Y hy⟩
  have he : V.map embed = (1 : Mat RF m m) * V.map embed := (Matrix.one_mul _).symm
  rw [Bridge.scaled,zpow_zero,one_mul,factor_ratDet he,det_one,one_mul]

namespace Classification

theorem two_missing (h : two m p) :
    ∃ (k : ℤ) (V : Mat RF m (m+p)), Bridge.Missing k V := by
  obtain ⟨rfl,hp,hn⟩ := h
  obtain ⟨V,he⟩ := Two.twoChannel p (by omega) hn
  exact ⟨_,_,Bridge.missing_polynomial he⟩

theorem evenPair_missing (h : evenPair m p) :
    ∃ (k : ℤ) (V : Mat RF m (m+p)), Bridge.Missing k V := by
  obtain ⟨hm,hp,he,hf⟩ := h
  obtain ⟨V,hV⟩ := Pencil.even_witness (by omega : 0 < m) (by omega : 0 < p) he hf
  exact ⟨_,_,hV.missing⟩

theorem dilation_missing (h : dilation m p) :
    ∃ (k : ℤ) (V : Mat RF m (m+p)), Bridge.Missing k V := by
  obtain ⟨d,hd,rfl,rfl⟩ := h
  exact Dilation.missing hd

theorem dilation_margin (hm : 0 < m) (hp : 0 < p) (h : dilation m p) :
    BothOrders m p hm hp := by
  obtain ⟨k,V,hV⟩ := dilation_missing h
  have he := Bridge.proposition21 m p hm hp V k hV
  exact ⟨he,he.swap⟩

end Classification
end CriticalFeedback
