module

public import Solution.TwinMotions

/-!
# Excluding shrunk subspaces of the doubled pencil

The two independent block bounds control the loss of conditions from
complex subspaces in the real plane. They apply once to pure components
and once to the projections of the same three subspaces.
-/

public section
noncomputable section
open Matrix Module
open scoped ComplexConjugate
namespace CriticalFeedback.Pencil
variable {ι κ σ : Type}

@[expose] def Balanced (U : Plane (Twin ι)) : Prop :=
  finrank ℂ (inside U true) = finrank ℂ (inside U false)

abbrev pureDim (U : Plane (Twin ι)) := finrank ℂ (inside U false)
abbrev projDim (U : Plane (Twin ι)) := finrank ℂ (projected U true)

theorem Balanced.proj [Fintype ι] {U : Plane (Twin ι)} (h : Balanced U) :
    finrank ℂ (projected U false) = projDim U := by
  have he := dim_projected U true
  rw [show (!true) = false from rfl,h] at he
  exact Nat.add_right_cancel (he.trans (dim_projected U false).symm)

theorem Balanced.le [Fintype ι] {U : Plane (Twin ι)} (h : Balanced U) :
    pureDim U ≤ projDim U := by
  rw [← h.proj]
  exact Submodule.finrank_mono fun x hx =>
    ⟨put false x,show put false x ∈ U from hx,pick_put _ _⟩

theorem components_dim [Fintype ι] (U : Plane (Twin ι)) :
    projDim U + pureDim U = finrank ℂ U := dim_projected U false

theorem cost [Fintype ι] [Fintype κ] (U : Plane (Twin ι)) (V : Plane (Twin κ))
    (hu : Balanced U) (hv : Balanced V) :
    finrank ℂ (allowed U V) + 2 * pureDim U * (Fintype.card κ - projDim V) =
      finrank ℂ U * (2 * Fintype.card κ - finrank ℂ V) := by
  have h := allowed_dim U V
  rw [hu,hv.proj,← two_mul,← mul_assoc] at h
  simpa only [Twin,Fintype.card_sum,two_mul,projDim,pureDim] using h

theorem twin_arithmetic {n a b k v j l h s t u m y c : ℕ}
    (hn : n = 2*a*b) (hk : k ≤ 2*n) (hv : v < k+2*a)
    (hj : j+h ≤ l) (hst : t ≤ s)
    (hm : m + 2*j*s = k*(2*n-k)) (hu : u + 2*l*t = v*(2*(n+a)-v))
    (hy : y ≤ 2*a*(2*(a+b)-2*a))
    (hc : c + 2*(2*j+h)*t = (k+k+2*a)*(2*(n+a)-v))
    (hb : c ≤ m+u+y) : False := by
  have ht : 2*(2*j+h)*t ≤ 2*j*s + 2*l*t := by
    calc
      _ = 2*j*t + 2*(j+h)*t := by ring
      _ ≤ _ := Nat.add_le_add (Nat.mul_le_mul_left _ hst)
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hj))
  have he : 2*a*(2*(a+b)-2*a) = 2*n := by
    rw [show 2*(a+b)-2*a = 2*b by omega,hn]
    ring
  have hl : (k+1)*(2*n-k+1) ≤ (k+k+2*a-v)*(2*(n+a)-v) :=
    Nat.mul_le_mul (by omega) (by omega)
  have ha : (k+1)*(2*n-k+1) = k*(2*n-k)+2*n+1 := by
    rw [Nat.add_mul,one_mul,Nat.mul_add,mul_one]
    omega
  rw [ha,Nat.sub_mul] at hl
  omega

variable [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    {P Q : Matrix κ ι ℂ} {R : Matrix κ σ ℂ}

@[expose] def paired {ι κ : Type} [Fintype ι] [DecidableEq ι] (A : Matrix κ ι ℂ) :
    L (Twin ι) (Twin κ) := blocks A.toLin' (A.map conj).toLin'

theorem FreePair.bound [Fintype κ] (h : FreePair P Q R)
    {U : Plane (Twin ι)} {V : Plane (Twin κ)} {Y : Plane (Twin σ)}
    (hp : Set.MapsTo (paired P) U V) (hq : Set.MapsTo (paired Q) U V)
    (hr : Set.MapsTo (paired R) Y V) :
    finrank ℂ (allowed U V) + finrank ℂ (allowed U V) + finrank ℂ (allowed Y V) ≤
      finrank ℂ (allowed U U) + finrank ℂ (allowed V V) + finrank ℂ (allowed Y Y) := by
  apply incidence_bound U V Y _ _ _ _ _ (tangent_allowed U) (tangent_allowed V)
    (tangent_allowed Y) _ _ _ hp hq hr
  intro a ha b hb c hc
  obtain ⟨A,A',rfl⟩ := realize_motion U V a ha
  obtain ⟨B,B',rfl⟩ := realize_motion U V b hb
  obtain ⟨C,C',rfl⟩ := realize_motion Y V c hc
  obtain ⟨D,h1,h2,h3,h4,h5,h6⟩ := h A B C A' B' C'
  exact ⟨D,by rw [paired,variation_blocks,h1,h4],by rw [paired,variation_blocks,h2,h5],
    by rw [paired,variation_blocks,h3,h6]⟩

theorem inside_map {U : Plane (Twin ι)} {V : Plane (Twin κ)}
    (hp : Set.MapsTo (paired P) U V) :
    Set.MapsTo P.toLin' (inside U false) (inside V false) := by
  intro x hx
  change put false (P.toLin' x) ∈ V
  rw [← put_left P.toLin' (P.map conj).toLin']
  exact hp hx

theorem projected_map {U : Plane (Twin ι)} {V : Plane (Twin κ)}
    (hp : Set.MapsTo (paired P) U V) :
    Set.MapsTo (P.map conj).toLin' (projected U true) (projected V true) := by
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨_,hp hx,pick_right _ _ _⟩

theorem FreePair.growth [Fintype κ] (h : FreePair P Q R)
    {a b : ℕ} (hab : a ≤ b) (hn : Fintype.card ι = 2*a*b)
    (hk : Fintype.card κ = Fintype.card ι + a) (hs : Fintype.card σ = a+b)
    {U : Plane (Twin ι)} {V : Plane (Twin κ)} {Y : Plane (Twin σ)}
    (hu : Balanced U) (hv : Balanced V) (hy : Balanced Y) (hy' : finrank ℂ Y = 2*a)
    (hp : Set.MapsTo (paired P) U V) (hq : Set.MapsTo (paired Q) U V)
    (hr : Set.MapsTo (paired R) Y V) : finrank ℂ U + 2*a ≤ finrank ℂ V := by
  by_contra! hlt
  have hdy := components_dim Y
  have hle := hy.le
  have hj : pureDim U + pureDim Y ≤ pureDim V := by
    have hf := h.first.growth hab hn hk hs (show pureDim Y ≤ 2*a by omega)
      (inside_map hp) (inside_map hq) (inside_map hr)
    rwa [min_eq_left (show pureDim Y ≤ a by omega)] at hf
  have ht : Fintype.card κ - projDim V ≤ Fintype.card ι - projDim U := by
    have hf := h.second.growth hab hn hk hs (show projDim Y ≤ 2*a by omega)
      (projected_map hp) (projected_map hq) (projected_map hr)
    rw [min_eq_right (show a ≤ projDim Y by omega)] at hf
    change projDim U + a ≤ projDim V at hf
    omega
  have hdu : finrank ℂ U ≤ 2 * Fintype.card ι := by
    simpa only [Twin,Fintype.card_sum,two_mul] using plane_le U
  have h1 := cost U V hu hv
  have h2 := cost Y V hy hv
  have h3 := cost V V hv hv
  have h4 := cost Y Y hy hy
  rw [hk] at h1 h3
  rw [hk,hy'] at h2
  rw [hs,hy'] at h4
  rw [hk] at ht
  refine twin_arithmetic hn hdu hlt hj ht (cost U U hu hu) h3
    (Nat.le.intro h4) ?_ (h.bound hp hq hr)
  rw [add_mul,add_mul,← h1,← h2]
  ring

end CriticalFeedback.Pencil
