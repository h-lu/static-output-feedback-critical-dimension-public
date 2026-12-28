module

public import Solution.Exceptional
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Topology.Algebra.MvPolynomial

/-! Real and complex points of principal Zariski open sets. -/

public section
noncomputable section
open Matrix Filter Topology
open scoped Classical

namespace CriticalFeedback.Degree

variable {ι : Type} {m p N k : ℕ}

/-- Interpolation on the product of infinite coordinate sets in a box. -/
theorem dense_nonzero {F : Type} [NontriviallyNormedField F]
    {f : F → ℂ} (hf : Function.Injective f) {D : MvPolynomial ι ℂ} (hd : D ≠ 0) :
    Dense {x : ι → F | MvPolynomial.eval (fun i => f (x i)) D ≠ 0} := by
  rw [dense_iff_inter_open]
  rintro U ho ⟨x,hx⟩
  have hu := ho.mem_nhds hx
  rw [nhds_pi, Filter.mem_pi] at hu
  obtain ⟨I,_,t,ht,hsub⟩ := hu
  by_contra hempty
  apply hd
  apply MvPolynomial.funext_set (fun i => f '' t i)
    (fun i => (infinite_of_mem_nhds _ (ht i)).image hf.injOn)
  intro y hy
  choose z hz hzy using fun i => hy i (Set.mem_univ i)
  have hU : z ∈ U := hsub (fun i _ => hz i)
  rw [← funext hzy, map_zero]
  by_contra hn
  exact hempty ⟨z,hU,hn⟩

theorem real_nonzero {D : MvPolynomial ι ℂ} (hd : D ≠ 0) :
    Dense {x : ι → ℝ | MvPolynomial.eval (fun i => (x i : ℂ)) D ≠ 0} :=
  dense_nonzero Complex.ofReal_injective hd

theorem complex_nonzero {D : MvPolynomial ι ℂ} (hd : D ≠ 0) :
    Dense {x : ι → ℂ | MvPolynomial.eval x D ≠ 0} :=
  dense_nonzero Function.injective_id hd

theorem continuous_fields :
    Continuous (fun S : Plant m p => fields (complexPlant S)) := by
  apply continuous_pi
  rintro (⟨i,j⟩|⟨i,j⟩|⟨i,j⟩)
  all_goals
    simp only [fields, complexPlant, Matrix.map_apply]
    fun_prop

theorem continuous_assemble : Continuous (assemble (m := m) (p := p) (R := ℝ)) := by
  apply Continuous.prodMk
  · apply continuous_matrix; intro i j; exact continuous_apply _
  apply Continuous.prodMk <;> apply continuous_matrix <;> intro i j <;> exact continuous_apply _

theorem assemble_surjective : Function.Surjective (assemble (m := m) (p := p) (R := ℝ)) := by
  intro S
  exact ⟨fun c => match c with
    | .inl (i,j) => S.1 i j
    | .inr (.inl (i,j)) => S.2.1 i j
    | .inr (.inr (i,j)) => S.2.2 i j, rfl⟩

theorem fields_assemble (s : PlantCoord m p → ℝ) :
    fields (complexPlant (assemble s)) = fun i => (s i : ℂ) := by
  funext i
  rcases i with (⟨i,j⟩|⟨i,j⟩|⟨i,j⟩) <;> rfl

theorem exceptionalProjection : ExceptionalProjection := by
  intro m p hm hp
  obtain ⟨E,hE⟩ := base_closed m p
  obtain ⟨S,hs⟩ := good_exists hm hp
  have iff_good (T : Plant m p) :
      T ∈ good m p ↔ ∃ D ∈ E, MvPolynomial.eval (fields (complexPlant T)) D ≠ 0 := by
    change complexPlant T ∉ exceptional m p ↔ _
    rw [hE]
    push Not
    rfl
  refine ⟨⟨E,hE⟩, ⟨S,hs⟩, ?_, ?_⟩
  · rw [isOpen_iff_forall_mem_open]
    intro T ht
    obtain ⟨D,hD,he⟩ := (iff_good T).mp ht
    exact ⟨_, fun W hw => (iff_good W).mpr ⟨D,hD,hw⟩,
      isOpen_ne_fun ((MvPolynomial.continuous_eval D).comp continuous_fields) continuous_const,
      he⟩
  obtain ⟨D,hD,he⟩ := (iff_good S).mp hs
  have hn : D ≠ 0 := fun hd => he (by rw [hd, map_zero])
  apply (assemble_surjective.denseRange.dense_image continuous_assemble (real_nonzero hn)).mono
  rintro _ ⟨s,hs',rfl⟩
  exact (iff_good _).mpr ⟨D,hD, by rw [fields_assemble]; exact hs'⟩

end CriticalFeedback.Degree
