module

public import Solution.SignalLimits

/-! # The four parity choices for the pair of input rows -/
public section
noncomputable section
open Matrix Polynomial Filter Topology
namespace CriticalFeedback.Dilation.Move

structure Bands {n : ℕ} (d : ℕ) (q : ℕ → ℝ) (Y : ℕ → Vec n)
    (l m : ℕ) (a b : ℝ) (E O : Vec n) : Prop where
  tends : Tendsto q atTop (𝓝 (-1))
  valid : ∀ i, validQ (q i)
  grade : ∀ i, gradeV d (Y i)
  even : Band d q Y 0 l a E
  odd : Band d q Y 1 m b O
  left : a ≠ 0
  right : b ≠ 0

variable {n d l m j k : ℕ} {q : ℕ → ℝ} {Y : ℕ → Vec n} {a b c r : ℝ}
  {E O : Vec n} {p : ℝ → RPoly} {L : Submodule RPoly (Vec n)}

theorem Bands.effect (h : Bands d q Y l m a b E O)
    (he : Signal 0 p l j c) (ho : Signal 1 p m k r) (le : below E j ≤ L) (lo : below O k ≤ L) :
    moduloLower d L (fun i => action (q i) (p (q i)) (Y i))
      (peak 0 j (c/a) E + peak 1 k (r/b) O) :=
  symbolic_limit h.tends h.valid h.grade h.even h.odd h.left h.right he ho le lo

variable {s : Lists} {x : ℕ → Sample s} {v : Values s}

theorem f_even (hs : s.valid) (hf : Even s.f) :
    s.f = 2*(nB s+1) ∧ nA s = nB s+1 := by
  have := hs.1
  rw [Nat.even_iff] at hf
  unfold nA nB
  omega

theorem f_odd (hf : Odd s.f) : s.f = 2*nA s+1 ∧ nB s = nA s := by
  rw [Nat.odd_iff] at hf
  unfold nA nB
  omega

theorem g_even (hs : s.valid) (hg : Even s.g) :
    s.g = 2*nC s ∧ nD s = nC s ∧ 1 ≤ nC s := by
  have := hs.2.1
  rw [Nat.even_iff] at hg
  unfold nC nD
  omega

theorem g_odd (hg : Odd s.g) : s.g = 2*nC s+1 ∧ nD s = nC s+1 := by
  rw [Nat.odd_iff] at hg
  unfold nC nD
  omega

theorem inputs.evenF (h : inputs s q x v) (hs : s.valid) (hf : Even s.f) :
    Bands s.dF q (fun i => (x i).rows.F) (nB s+1) (nB s) (2^(nB s+1)) (2^(nB s+2))
      v.rows.A v.rows.B := by
  obtain ⟨ht,hg,hA,hB,_⟩ := h
  simp only [rowTable,ite_eq_left (Nat.even_iff.mp hf),Xe,Xo,(f_even hs hf).2] at hA hB
  exact ⟨ht,fun i => (hg i).1,fun i => (hg i).2.1,hA,hB,by positivity,by positivity⟩

theorem inputs.oddF (h : inputs s q x v) (hf : Odd s.f) :
    Bands s.dF q (fun i => (x i).rows.F) (nA s) (nA s) (2^(nA s+1)) (-(2^(nA s+1)))
      v.rows.B v.rows.A := by
  obtain ⟨ht,hg,hA,hB,_⟩ := h
  simp only [rowTable,Nat.odd_iff.mp hf,one_ne_zero,ite_false,Xe,Xo,(f_odd hf).2] at hA hB
  exact ⟨ht,fun i => (hg i).1,fun i => (hg i).2.1,hB,hA,by positivity,neg_ne_zero.mpr (by positivity)⟩

theorem inputs.evenG (h : inputs s q x v) (hs : s.valid) (hg : Even s.g) :
    Bands s.dG q (fun i => (x i).rows.G) (nC s) (nC s) (2^nC s) (2^nC s)
      v.rows.C v.rows.D := by
  obtain ⟨ht,hg',_,_,hC,hD⟩ := h
  simp only [rowTable,ite_eq_left (Nat.even_iff.mp hg),Ze,Zo,(g_even hs hg).2.1] at hC hD
  exact ⟨ht,fun i => (hg' i).1,fun i => (hg' i).2.2,hC,hD,by positivity,by positivity⟩

theorem inputs.oddG (h : inputs s q x v) (hg : Odd s.g) :
    Bands s.dG q (fun i => (x i).rows.G) (nC s+1) (nC s) (2^nC s) (-(2^(nC s+1)))
      v.rows.D v.rows.C := by
  obtain ⟨ht,hg',_,_,hC,hD⟩ := h
  simp only [rowTable,Nat.odd_iff.mp hg,one_ne_zero,ite_false,Ze,Zo,(g_odd hg).2] at hC hD
  exact ⟨ht,fun i => (hg' i).1,fun i => (hg' i).2.2,hD,hC,by positivity,neg_ne_zero.mpr (by positivity)⟩

end CriticalFeedback.Dilation.Move
