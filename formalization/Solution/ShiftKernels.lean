module

public import Solution.LowerSymbols
public import Solution.SmallParts

/-! # Lower derivatives killed by the covector and by shifted insertion -/
public section
noncomputable section
open Matrix Polynomial Filter Topology
namespace CriticalFeedback.Dilation.Move
variable {s : Lists} {d : Size} {t n k m : ℕ} {q : ℕ → ℝ} {x : ℕ → Sample s}
  {v : Values s} {L : Submodule RPoly (Vec s.n)}

theorem inputs.lowerF (h : inputs s q x v) (hs : s.valid) (hc : cancels L)
    (he : shiftRange s.dF q (fun i => (x i).rows.F) L t (s.f-1+t)) :
    below v.rows.A (nA s) ⊔ below v.rows.B (nB s) ≤ L := by
  rcases Nat.even_or_odd s.f with hf|hf
  · obtain ⟨hf',hn⟩ := f_even hs hf
    have hh := h.evenF hs hf
    exact sup_le (hh.lower_even he hc (by omega) (by omega))
      (hh.lower_odd he hc le_rfl (by omega))
  obtain ⟨hf',hn⟩ := f_odd hf
  obtain ⟨hb,ha⟩ := (h.oddF hf).lower_equal he hc le_rfl (by omega)
  rw [hn]
  exact sup_le ha hb

theorem inputs.lowerG (h : inputs s q x v) (hs : s.valid) (hc : cancels L) (ht : t ≤ 1)
    (he : shiftRange s.dG q (fun i => (x i).rows.G) L t (s.g-1)) :
    below v.rows.C (nC s-t) ⊔ below v.rows.D (nD s-t) ≤ L := by
  rcases Nat.even_or_odd s.g with hg|hg
  · obtain ⟨hg',hn,hp⟩ := g_even hs hg
    obtain ⟨hc,hd⟩ := (h.evenG hs hg).lower_equal he hc (Nat.sub_le (nC s) t) (by omega)
    rw [hn]
    exact sup_le hc hd
  obtain ⟨hg',hn⟩ := g_odd hg
  have hh := h.oddG hg
  refine sup_le ?_ (hh.lower_even he hc (by omega) (by omega))
  by_cases hz : nC s-t = 0
  · simp [hz,below_zero]
  exact hh.lower_odd he hc (by omega) (by omega)

@[expose] def rowKer (U : Vec n) : Submodule RPoly (Vec n) where
  carrier := {Y | applyV U Y = 0}
  zero_mem' := applyV_zero _
  add_mem' := fun {Y Z} (hy : applyV U Y = 0) (hz : applyV U Z = 0) => by
    change applyV U (Y+Z) = 0
    rw [applyV_add,hy,hz,add_zero]
  smul_mem' := fun p Y (hy : applyV U Y = 0) => by
    change applyV U (scaleV p Y) = 0
    rw [applyV_scaleV,hy,mul_zero]

theorem rowKer_cancels (U : Vec n) : cancels (rowKer U) := by
  intro p Z hp hz
  change applyV U (scaleV p Z) = 0 at hz
  rw [applyV_scaleV] at hz
  exact (mul_eq_zero.mp hz).resolve_left hp

theorem apply_zero_limit {A B : Vec n} {u v : ℕ → Vec n} (hu : vlim k u A) (hv : vlim m v B)
    (he : ∀ i, applyV (u i) (v i) = 0) : applyV A B = 0 :=
  (hu.apply hv).coeffs.unique (CoeffTendsto.const _ 0) (Eventually.of_forall he)

theorem range_zero {U : Vec n} {u y : ℕ → Vec n} (hu : vlim m u U) (ht : 1 ≤ t)
    (he : ∀ i, ∀ j < t, applyV (u i) (step (q i) (y i) j) = 0) (k : ℕ) :
    shiftRange k q y (rowKer U) 0 (t-1) := by
  intro p Z hp hz
  exact apply_zero_limit hu hz (fun i => low_apply
    ((hp _).1.trans_lt (Nat.sub_lt ht (by decide))) (he i))

theorem parts_zero {P Q : RPoly} (he : sqSub P + X*sqSub Q = 0) : P = 0 ∧ Q = 0 :=
  ⟨by simpa using congrArg evenPart he,by simpa using congrArg oddPart he⟩

theorem rowKer_kills {U Y : Vec n} (h : below Y k ≤ rowKer U) :
    kills (part 0 U) (part 1 U) Y k := by
  intro i hi
  have hz : applyV U (sqV (deriv Y i)) = 0 := h (below_mem _ hi)
  rw [applyV_sqV] at hz
  exact parts_zero hz

variable {u : Bool} {y : ℕ → Sample (layout d)} {w : Values (layout d)}

theorem Actual.lower (h : Actual d u q y w) (hs : (layout d).valid) :
    let s := layout d
    (below w.rows.A (nA s) ⊔ below w.rows.B (nB s) ≤ rowKer w.U) ∧
    (below w.rows.C (nC s) ⊔ below w.rows.D (nD s) ≤ rowKer w.U) := by
  have ha := range_zero (q := q) h.values.1 hs.1 (fun i => (h.sample i).F) (layout d).dF
  have hb := range_zero (q := q) h.values.1 hs.2.1 (fun i => (h.sample i).G) (layout d).dG
  exact ⟨h.inputs.lowerF hs (rowKer_cancels _) (t := 0) ha,
    h.inputs.lowerG hs (rowKer_cancels _) (t := 0) (by decide) hb⟩

theorem Actual.kills (h : Actual d u q y w) (hs : (layout d).valid) :
    ∀ Y k, atRow w Y k → Dilation.kills w.R w.S Y k := by
  obtain ⟨hF,hG⟩ := h.lower hs
  intro Y k hy
  rcases hy with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact rowKer_kills (le_sup_left.trans hF)
  · exact rowKer_kills (le_sup_right.trans hF)
  · exact rowKer_kills (le_sup_left.trans hG)
  exact rowKer_kills (le_sup_right.trans hG)

end CriticalFeedback.Dilation.Move
