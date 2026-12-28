module

public import Solution.Endpoints

/-! # Convergence of actual deleted forms in both scales along the same samples -/
public section
noncomputable section
open Matrix Polynomial Filter Topology
namespace CriticalFeedback.Dilation
variable {n k π : ℕ} {A : Form n}

theorem gradeM.part_le (h : gradeM k A) (π : ℕ) : gradeM k (mpart π A) :=
  fun i j => (h.part π i j).mono (by exact_mod_cast Nat.div_le_self k 2)

namespace Move
variable {d : Size} {γ : ℝ} {u : Bool} {q e : ℕ → ℝ} {x : ℕ → Sample (layout d)}
  {a : ℕ → FirstData (layout d)} {z : SecondData (layout d)}

structure ActualForms (d : Size) (u : Bool) (q : ℕ → ℝ) (x : ℕ → Sample (layout d))
    (z : SecondData (layout d))  : Prop extends Actual d u q x z.v where
  fullJ : mlim (layout d).j₀ (fun i => MJ (layout d) (q i) (x i)) (sqM z.J₀)
  fullW : mlim (layout d).w₀ (fun i => MW (layout d) (q i) (x i)) (scaleM (X^(lam d)) (sqM z.W₀))
  mainJ : mlim (layout d).j₀ (fun i => mpart 0 (MJ (layout d) (q i) (x i))) z.J₀
  mainW : mlim (layout d).w₀ (fun i => mpart (lam d) (MW (layout d) (q i) (x i))) z.W₀
  smallJ : mlim (layout d).j₀
    (fun i => scaleM (C (δ (q i))⁻¹) (mpart 1 (MJ (layout d) (q i) (x i)))) z.J₁
  smallW : mlim (layout d).w₀
    (fun i => scaleM (C (δ (q i))⁻¹) (mpart (1-lam d) (MW (layout d) (q i) (x i)))) z.W₁

theorem along.actualForms (h : along d γ u q a z) (hd : d.valid) (hm : d.moving)
    (he : Tendsto e atTop (𝓝 0)) (hx : ∀ i, Tracks d γ (q i) u (a i) (e i) (x i)) :
    ActualForms d u q x z := by
  obtain ⟨hJ,hW⟩ := h.form_limits hd hm
  have hg := fun i => (hx i).sample.form_grades (valid hd hm) (h.2.1 i).valid
  have ht := h.actual hd hm he hx
  obtain ⟨_,_,_,hj,hw,hj',hw'⟩ := h
  exact ⟨ht,form_transfer he (fun i => (hx i).formJ) hJ (fun i => (hg i).1),
    form_transfer he (fun i => (hx i).formW) hW (fun i => (hg i).2),
    form_transfer he (fun i => (hx i).formJ.part 0) hj (fun i => (hg i).1.part_le _),
    form_transfer he (fun i => (hx i).formW.part _) hw (fun i => (hg i).2.part_le _),
    form_transfer he (fun i => (hx i).scaledJ) hj' (fun i => ((hg i).1.part_le _).scale _),
    form_transfer he (fun i => (hx i).scaledW) hw' (fun i => ((hg i).2.part_le _).scale _)⟩

theorem second.forms (h : second d γ u z) (hd : d.valid) (hm : d.moving) :
    ∃ q x, ActualForms d u q x z := by
  obtain ⟨q,a,h⟩ := h
  obtain ⟨e,x,he,hx⟩ := select_samples h.2.1
  exact ⟨_,_,h.actualForms hd hm he hx⟩

end Move
end CriticalFeedback.Dilation
