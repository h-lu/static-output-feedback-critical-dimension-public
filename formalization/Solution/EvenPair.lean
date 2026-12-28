module

public import Solution.PencilPlant
public import Solution.NegativePolynomial

/-! # The even by even branch of the critical-dimension theorem -/

public section
noncomputable section
open Matrix Module

namespace CriticalFeedback.Pencil

theorem even_ordered {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    Margin (2*a) (2*b) (by omega) (by omega) := by
  let n := 2*a*b
  obtain ⟨P,Q,R,h⟩ := freePair (ι := Fin n) (κ := Fin (n+a)) (σ := Fin (a+b))
  have g := h.good ha hab (Fintype.card_fin _) (by simp) (Fintype.card_fin _)
  apply g.margin <;> rw [space_dim,Fintype.card_fin] <;> (try unfold n) <;> ring

theorem even_margin {m p : ℕ} (hm : 0 < m) (hp : 0 < p) (h : Even m) (k : Even p) :
    BothOrders m p hm hp := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := k
  rw [← two_mul] at ha hb
  subst m p
  rcases le_total a b with hab|hba
  · have ht := even_ordered (by omega : 0 < a) hab
    exact ⟨ht,ht.swap⟩
  · have ht := even_ordered (by omega : 0 < b) hba
    exact ⟨ht.swap,ht⟩

theorem even_witness {m p : ℕ} (hm : 0 < m) (hp : 0 < p) (h : Even m) (k : Even p) :
    ∃ V : Mat RPoly m (m+p), Bridge.Witness V :=
  Bridge.witness_of_margin hm hp (even_margin hm hp h k).1

end CriticalFeedback.Pencil

