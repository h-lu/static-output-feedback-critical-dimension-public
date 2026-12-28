module

public import Solution.SimpleRoots

/-! # Separation of all the branches from their nontrivial dilates -/

public section
noncomputable section
open Polynomial Filter Topology
open scoped ComplexConjugate
namespace CriticalFeedback.Dilation

variable {n : ℕ} {q c : ℕ → ℝ} {r : Fin n → ℕ → ℂ}

theorem root_conj (p : RPoly) {z : ℂ} (hz : p.eval₂ Complex.ofRealHom z = 0) :
    p.eval₂ Complex.ofRealHom (conj z) = 0 := by
  have he : (starRingEnd ℂ).comp Complex.ofRealHom = Complex.ofRealHom := by ext;simp
  simpa only [hom_eval₂,he,map_zero] using congrArg (starRingEnd ℂ) hz

theorem dilate_conj_fixed {q c : ℝ} (hq : validQ q) {z : ℂ}
    (h : (c:ℂ) + q * (z-c) = conj z) : z = c := by
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  simp [Complex.mul_re,Complex.mul_im] at hr hi
  have hn : q-1 ≠ 0 := by linarith [hq.1]
  have hu : q+1 ≠ 0 := by intro e;apply hq.2;linarith
  apply Complex.ext
  · rw [Complex.ofReal_re]
    exact sub_eq_zero.mp ((mul_eq_zero.mp (show (q-1)*(z.re-c) = 0 by linarith)).resolve_left hn)
  rw [Complex.ofReal_im]
  exact (mul_eq_zero.mp (show (q+1)*z.im = 0 by linarith)).resolve_left hu

@[expose] def dilateGap (q c : ℝ) (z : ℂ) := (c:ℂ) + q*(z-c) - conj z

theorem approach.gap (h : approach q c) {y : ℝ} {z : ℕ → ℂ}
    (hz : Tendsto z atTop (𝓝 (Complex.I * y))) :
    Tendsto (fun i => dilateGap (q i) (c i) (z i)) atTop (𝓝 0) := by
  have hc := Complex.continuous_ofReal.continuousAt.tendsto.comp h.2.2
  have hq := Complex.continuous_ofReal.continuousAt.tendsto.comp h.2.1
  simpa [dilateGap,Function.comp_def] using (hc.add (hq.mul (hz.sub hc))).sub hz.star

theorem different_nodes (hr : ∀ j, Tendsto (r j) atTop (𝓝 (Complex.I * gaussNode j)))
    {z : ℕ → ℂ} (hz : Tendsto z atTop (𝓝 0)) (j k : Fin n) :
    ∀ᶠ i in atTop, r j i - r k i = z i → j = k := by
  by_cases he : j = k
  · exact Eventually.of_forall fun _ _ => he
  have hn : Complex.I * gaussNode j - Complex.I * gaussNode k ≠ 0 :=
    sub_ne_zero.mpr (fun e => he (gaussNode_strict.injective (axis_I_injective e)))
  have hu := ((hr j).sub (hr k)).sub hz
  rw [sub_zero] at hu
  exact (hu.eventually_ne hn).mono fun i hi e => (hi (sub_eq_zero.mpr e)).elim

theorem separated_nodes (hq : approach q c)
    (hr : ∀ j, Tendsto (r j) atTop (𝓝 (Complex.I * gaussNode j))) :
    ∀ᶠ i in atTop, Function.Injective (fun j => r j i) ∧
      ∀ a j k, r j i - r k i = dilateGap (q i) (c i) (r a i) → j = k := by
  have hi : ∀ᶠ i in atTop, ∀ j k, r j i - r k i = 0 → j = k :=
    eventually_all.mpr fun j => eventually_all.mpr fun k =>
      different_nodes hr tendsto_const_nhds j k
  have ht : ∀ᶠ i in atTop, ∀ a j k,
      r j i - r k i = dilateGap (q i) (c i) (r a i) → j = k :=
    eventually_all.mpr fun a => eventually_all.mpr fun j => eventually_all.mpr fun k =>
      different_nodes hr (hq.gap (hr a)) j k
  exact (hi.and ht).mono fun _ h => ⟨fun _ _ he => h.1 _ _ (sub_eq_zero.mpr he),h.2⟩

theorem rootSeparation : RootSeparation := by
  intro L ξ q c w hL hx hq hw
  choose r hr he using nodes_continue hL hx hw
  have hd := Converges.full_degree hw (by rw [natDegree_C_mul hx,P_degree])
    (mul_ne_zero (C_ne_zero.mpr hx) (P_shape L).1.ne_zero)
  filter_upwards [hd,separated_nodes hq hr,eventually_all.mpr he] with i hi hs hu
  have hd' : ((w i).map Complex.ofRealHom).natDegree = L := by rw [natDegree_map,hi]
  obtain ⟨hn,hv⟩ := roots_saturated hd' hL hs.1 hu
  have ht : (w i).map Complex.ofRealHom ≠ 0 := by intro e;rw [e,natDegree_zero] at hd';omega
  refine ⟨hi,((nodup_roots_iff_of_splits ht (IsAlgClosed.splits _)).mp hn).squarefree,?_⟩
  simp only [eval_map] at hv
  intro z hz hz'
  obtain ⟨a,ha⟩ := (hv _).mp hz
  obtain ⟨j,hj⟩ := (hv _).mp hz'
  obtain ⟨k,hk⟩ := (hv _).mp (root_conj _ hz)
  have hjk := hs.2 a j k (by rw [← hj,← hk,← ha];rfl)
  exact dilate_conj_fixed (hq.1 i) (hj.trans (hjk ▸ hk.symm))

end CriticalFeedback.Dilation
