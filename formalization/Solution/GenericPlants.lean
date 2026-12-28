module

public import Solution.ObserverCompanion

/-!
# The generic locus

Along a line to the pure shift, the determinant of the observability stack is
a polynomial nonzero at the far end. Its finitely many roots leave observable
plants in every neighborhood, including neighborhoods of singular plants.
-/

public section
noncomputable section
open Matrix Polynomial Filter Topology

namespace CriticalFeedback.Bridge
open Companion Degree
variable {m p r s : ℕ}

theorem shift_power (k : ℕ) (hk : k < p) (i : Fin m) (j : Fin (m*p)) :
    (readout ℝ m p * (shift ℝ m p)^k) i j =
      if (pos m p j).1.val = k ∧ i = (pos m p j).2 then 1 else 0 := by
  induction k generalizing j with
  | zero => rw [pow_zero, Matrix.mul_one]; rfl
  | succ k ih =>
    rw [pow_succ, ← Matrix.mul_assoc, Matrix.mul_apply,
      ← Equiv.sum_comp (pos m p).symm,Fintype.sum_prod_type]
    have h : k < p := by omega
    have he (a : Fin p) : a.val = k ↔ a = ⟨k,h⟩ := by rw [Fin.ext_iff]
    simp only [ih h, Equiv.apply_symm_apply, he, ite_and, ite_mul, zero_mul,
      one_mul]
    simp [shift, eq_comm,ite_and]

theorem observable_shift (m p : ℕ) :
    observability (shift ℝ m p,0,readout ℝ m p) = 1 := by
  ext i j
  change (readout ℝ m p * shift ℝ m p ^ (pos m p i).1.val) (pos m p i).2 j = _
  rw [shift_power _ (pos m p i).1.isLt, Matrix.one_apply]
  have h : i = j ↔ (pos m p j).1.val = (pos m p i).1.val ∧ (pos m p i).2 = (pos m p j).2 := by
    rw [← (pos m p).injective.eq_iff, Prod.ext_iff, Fin.val_inj]
    exact and_congr_left' eq_comm
  simp only [h]

@[expose] def lineMatrix (A B : Mat ℝ r s) : Mat RPoly r s :=
  Matrix.of fun i j => C (A i j) + X * C (B i j - A i j)

theorem eval_line (A B : Mat ℝ r s) (t : ℝ) :
    (lineMatrix A B).map (evalRingHom t) = A + t • (B-A) := by
  ext i j
  simp [lineMatrix]

theorem open_observer (m p : ℕ) :
    IsOpen {S : Plant m p | (observability S).det ≠ 0} := by
  apply isOpen_ne_fun _ continuous_const
  apply Continuous.matrix_det
  apply continuous_matrix
  intro i j
  exact (continuous_snd.snd.matrix_mul (continuous_fst.pow _)).matrix_elem _ _

theorem dense_observer (m p : ℕ) :
    Dense {S : Plant m p | (observability S).det ≠ 0} := by
  rw [dense_iff_inter_open]
  rintro U hu ⟨S,hs⟩
  let A := lineMatrix S.1 (shift ℝ m p)
  let R := lineMatrix S.2.2 (readout ℝ m p)
  let f : ℝ → Plant m p := fun t =>
    (S.1 + t • (shift ℝ m p-S.1), S.2.1,S.2.2 + t • (readout ℝ m p-S.2.2))
  have hf : Continuous f := by unfold f; fun_prop
  let Q : Mat RPoly (m*p) (m*p) := Matrix.of fun i j =>
    (R * A ^ (blockPos m p i).1.val) (blockPos m p i).2 j
  have he (t : ℝ) : Q.det.eval t = (observability (f t)).det := by
    change evalRingHom t Q.det = _
    rw [← det_map_ring]
    apply congrArg Matrix.det
    ext i j
    change ((R * A ^ (blockPos m p i).1.val).map (evalRingHom t)) (blockPos m p i).2 j = _
    rw [Matrix.map_mul, Matrix.map_pow, eval_line, eval_line]
    rfl
  have hq : Q.det ≠ 0 := by
    intro hz
    have ht := he 1
    rw [hz, eval_zero] at ht
    have h1 : f 1 = (shift ℝ m p,S.2.1,readout ℝ m p) := by simp [f]
    rw [h1, show observability (shift ℝ m p,S.2.1,readout ℝ m p) =
      observability (shift ℝ m p,0,readout ℝ m p) from rfl, observable_shift,det_one] at ht
    exact zero_ne_one ht
  have hi := infinite_of_mem_nhds (0 : ℝ) (hf.continuousAt.preimage_mem_nhds
    (hu.mem_nhds (show f 0 ∈ U by simpa [f] using hs)))
  by_contra hem
  apply hi
  apply (finite_setOfPred_isRoot hq).subset
  intro t ht
  show Q.det.eval t = 0
  rw [he]
  exact of_not_not fun hn => hem ⟨f t,ht,hn⟩

theorem companionCoordinates : CompanionCoordinates := by
  intro m p _ hp
  exact ⟨open_observer m p,dense_observer m p,companion_exists hp⟩

theorem genericPlants : GenericPlants := by
  intro m p hm hp
  obtain ⟨ho,hd,he⟩ := companionCoordinates m p hm hp
  obtain ⟨_,_,ho',hd'⟩ := exceptionalProjection m p hm hp
  refine ⟨ho'.inter ho,hd'.inter_of_isOpen_right hd ho,?_⟩
  rintro S ⟨hs,hs'⟩
  obtain ⟨W,hw⟩ := he S hs'
  have hb : BaseFree (complexRows W) := by
    intro Y hy hz
    exact hs ⟨Y,hy,(companion_complex hw Y).trans hz⟩
  have hm' : minorsLE (m*p) W :=
    minor_degree_of_plane fun Y _ => entriesLE_planeDet hw.1.1 Y
  exact ⟨W,hw,((complexSections m p hm hp).2 W hm' hb).1,hb⟩

end CriticalFeedback.Bridge
