module

public import Solution.PencilData

/-! # Pure components and projections of a plane in a direct sum -/

public section
noncomputable section
open Module
namespace CriticalFeedback.Pencil

abbrev Twin (ι : Type) := ι ⊕ ι
variable {ι κ : Type}

@[expose] def put (b : Bool) : L ι (Twin ι) where
  toFun x := if b then Sum.elim 0 x else Sum.elim x 0
  map_add' := by intro x y; funext i; cases b <;> cases i <;> simp
  map_smul' := by intro a x; funext i; cases b <;> cases i <;> simp

@[expose] def pick (b : Bool) : L (Twin ι) ι where
  toFun x := if b then x ∘ Sum.inr else x ∘ Sum.inl
  map_add' := by intro x y; cases b <;> rfl
  map_smul' := by intro a x; cases b <;> rfl

@[simp] theorem pick_put (b : Bool) (x : Space ι) : pick b (put b x) = x := by
  cases b <;> rfl
@[simp] theorem pick_other (b : Bool) (x : Space ι) : pick (!b) (put b x) = 0 := by
  cases b <;> rfl
@[simp] theorem other_put (b : Bool) (x : Space ι) : pick b (put (!b) x) = 0 := by
  cases b <;> rfl

theorem decomposition (b : Bool) (x : Space (Twin ι)) :
    put b (pick b x) + put (!b) (pick (!b) x) = x := by
  funext i
  cases b <;> cases i <;> simp [put,pick]

theorem components {x y : Space (Twin ι)} (h₁ : pick false x = pick false y)
    (h₂ : pick true x = pick true y) : x = y :=
  (decomposition false x).symm.trans (by
    rw [h₁,show (!false) = true by rfl,h₂]
    exact decomposition false y)

theorem dv_pick (D : Diff) (b : Bool) (x : Space (Twin ι)) :
    dv D (pick b x) = pick b (dv D x) := by cases b <;> rfl

theorem dv_put (D : Diff) (b : Bool) (x : Space ι) : dv D (put b x) = put b (dv D x) := by
  funext i
  cases b <;> cases i <;> simp [dv,put]

@[expose] def blocks (P Q : L ι κ) : L (Twin ι) (Twin κ) :=
  ((put false).comp (P.comp (pick false))) + ((put true).comp (Q.comp (pick true)))

@[simp] theorem pick_left (P Q : L ι κ) (x : Space (Twin ι)) :
    pick false (blocks P Q x) = P (pick false x) := by
  simp [blocks,show ∀ z : Space κ, pick false (put true z) = 0 from fun _ => rfl]

@[simp] theorem pick_right (P Q : L ι κ) (x : Space (Twin ι)) :
    pick true (blocks P Q x) = Q (pick true x) := by
  simp [blocks,show ∀ z : Space κ, pick true (put false z) = 0 from fun _ => rfl]

@[simp] theorem put_left (P Q : L ι κ) (x : Space ι) :
    blocks P Q (put false x) = put false (P x) := by
  simp [blocks,show ∀ z : Space ι, pick true (put false z) = 0 from fun _ => rfl]

@[simp] theorem put_right (P Q : L ι κ) (x : Space ι) :
    blocks P Q (put true x) = put true (Q x) := by
  simp [blocks,show ∀ z : Space ι, pick false (put true z) = 0 from fun _ => rfl]

theorem variation_blocks (P Q : L ι κ) (D : Diff) :
    variation (blocks P Q) D = blocks (variation P D) (variation Q D) := by
  apply LinearMap.ext
  intro x
  apply components <;> simp only [variation_apply,map_sub,← dv_pick,pick_left,pick_right]

@[expose] def inside (U : Plane (Twin ι)) (b : Bool) : Plane ι := U.comap (put b)
@[expose] def projected (U : Plane (Twin ι)) (b : Bool) : Plane ι := U.map (pick b)
@[expose] def includeInside (U : Plane (Twin ι)) (b : Bool) : inside U b →ₗ[ℂ] U :=
  ((put b).comp (inside U b).subtype).codRestrict U (fun x => x.property)

theorem includeInside_inj (U : Plane (Twin ι)) (b : Bool) :
    Function.Injective (includeInside U b) := by
  intro x y h
  have he : put b x.val = put b y.val := congrArg Subtype.val h
  exact Subtype.ext (by simpa using congrArg (pick b) he)

theorem ker_pick (U : Plane (Twin ι)) (b : Bool) :
    LinearMap.ker ((pick (!b)).domRestrict U) = LinearMap.range (includeInside U b) := by
  apply le_antisymm
  · intro x hx
    have hz : pick (!b) x.val = 0 := hx
    have he : put b (pick b x.val) = x.val := by
      have h := decomposition b x.val
      rw [hz,map_zero,add_zero] at h
      exact h
    exact ⟨⟨pick b x.val,show put b (pick b x.val) ∈ U from he.symm ▸ x.property⟩,Subtype.ext he⟩
  · rintro x ⟨y,rfl⟩
    exact pick_other _ _

theorem dim_projected [Fintype ι] (U : Plane (Twin ι)) (b : Bool) :
    finrank ℂ (projected U (!b)) + finrank ℂ (inside U b) = finrank ℂ U := by
  have h := ((pick (!b)).domRestrict U).finrank_range_add_finrank_ker
  rw [ker_pick,LinearMap.range_domRestrict,
      LinearMap.finrank_range_of_inj (includeInside_inj _ _)] at h
  exact h

theorem extend_pair {E : Type} [AddCommGroup E] [Module ℂ E] (U : Plane (Twin ι))
    (f : inside U false →ₗ[ℂ] E) (g : inside U true →ₗ[ℂ] E) :
    ∃ F : U →ₗ[ℂ] E, (∀ x, F (includeInside U false x) = f x) ∧
      ∀ x, F (includeInside U true x) = g x := by
  obtain ⟨F,hF⟩ := f.exists_extend
  obtain ⟨G,hG⟩ := g.exists_extend
  refine ⟨F.comp ((pick false).domRestrict U) + G.comp ((pick true).domRestrict U),?_,?_⟩
  · intro x
    change F (pick false (put false x.val)) + G (pick true (put false x.val)) = _
    rw [pick_put,show pick true (put false x.val) = 0 from rfl,map_zero,add_zero]
    exact LinearMap.congr_fun hF x
  · intro x
    change F (pick false (put true x.val)) + G (pick true (put true x.val)) = _
    rw [pick_put,show pick false (put true x.val) = 0 from rfl,map_zero,zero_add]
    exact LinearMap.congr_fun hG x

end CriticalFeedback.Pencil
