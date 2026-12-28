module

public import Support.Bridge
public import Support.Moments

/-!
# The two polynomial lists in §§5–15

Translation takes u to v+c and dilation acts on v. Substitution into
ℝ(t) is explicit. Negative grades contain only zero.
-/
@[expose] public section
noncomputable section
open Matrix Polynomial Filter Topology

namespace CriticalFeedback.Dilation

structure Size where
  a : ℕ
  b : ℕ
  e : ℕ

def Size.m (d : Size) := 2*d.a + d.e
def Size.p (d : Size) := 2*d.b + 1
def Size.N (d : Size) := d.m + d.p
def Size.n (d : Size) := d.m * d.p
def Size.L (d : Size) := d.n / 2
def Size.D (d : Size) := d.a + d.b
def Size.dG (d : Size) := d.D - 1 + d.e
def Size.g (d : Size) := d.a + d.e - 1

def Size.valid (d : Size) : Prop :=
  1 ≤ d.a ∧ 1 ≤ d.b ∧ d.e ≤ 1 ∧ 3 ≤ d.m

def Size.centered (d : Size) : Prop :=
  (d.e = 0 ∧ Even d.a) ∨ (d.e = 1 ∧ Odd d.a ∧ Even d.b)

def Size.typeO (d : Size) : Prop :=
  d.e = 1 ∧ 2 ≤ d.a ∧ d.a ≤ d.b ∧ d.a % 2 = d.b % 2

def Size.typeM (d : Size) : Prop := d.e = 0 ∧ Odd d.a ∧ d.a ≤ d.b
def Size.typeN (d : Size) : Prop := d.e = 0 ∧ Odd d.a ∧ d.b < d.a

def Size.moving (d : Size) : Prop := d.typeO ∨ d.typeM ∨ d.typeN

def Size.allowed (d : Size) : Prop := d.valid ∧ (d.centered ∨ d.moving)

def Dimensions : Prop :=
  ∀ d : Size, d.valid →
    d.n = 2*d.L + d.e ∧ d.D + 1 + (d.dG + 1) = d.N ∧
    d.a + d.g + 1 = d.m ∧ 1 ≤ d.g ∧ d.a < d.L ∧
    (d.allowed ↔ d.e = 0 ∨
      (d.e = 1 ∧ ((Odd d.a ∧ Even d.b) ∨
        (2 ≤ d.a ∧ d.a ≤ d.b ∧ d.a % 2 = d.b % 2)))) ∧
    ¬ (d.centered ∧ d.moving)

abbrev Vec (n : ℕ) := Fin n → RPoly
abbrev Form (n : ℕ) := Mat RPoly n n

structure Generators (n : ℕ) where
  F : Vec n
  G : Vec n

def grade (k : ℤ) (P : RPoly) : Prop := P = 0 ∨ (P.natDegree : ℤ) ≤ k
def gradeV {n : ℕ} (k : ℤ) (Y : Vec n) : Prop := ∀ i, grade k (Y i)
def gradeM {n : ℕ} (k : ℤ) (A : Form n) : Prop := ∀ i j, grade k (A i j)
def normV {n : ℕ} (Y : Vec n) : ℝ := Real.sqrt (∑ i, coeffNorm (Y i)^2)
def normM {n : ℕ} (A : Form n) : ℝ := Real.sqrt (∑ i, ∑ j, coeffNorm (A i j)^2)
def vlim {n : ℕ} (k : ℕ) (Y : ℕ → Vec n) (Z : Vec n) : Prop :=
  ∀ i, PolyLimit k (fun j => Y j i) (Z i)
def mlim {n : ℕ} (k : ℕ) (A : ℕ → Form n) (B : Form n) : Prop :=
  ∀ i j, PolyLimit k (fun l => A l i j) (B i j)

def coefficients {n : ℕ} (d : ℕ) (Y : Vec n) : Mat ℝ (d+1) n :=
  Matrix.of fun i j => (Y j).coeff i.val

def paired {n : ℕ} (dF dG : ℕ) (H : Generators n) : Prop :=
  gradeV dF H.F ∧ gradeV dG H.G ∧
  Frame (stack (coefficients dF H.F) (coefficients dG H.G))

def fromColumns (d : Size) (c₀ : ℝ) (Y : BasisMat ℝ d.m d.p) : Generators d.m :=
  ⟨fun j => ∑ i, if i.val ≤ d.D then C (Y i j) * (X - C c₀)^i.val else 0,
   fun j => ∑ i, if d.D < i.val then C (Y i j) * (X - C c₀)^(i.val - (d.D+1)) else 0⟩

def sign (i : ℕ) : ℝ := (-1)^i
def validQ (q : ℝ) : Prop := q < 0 ∧ q ≠ -1
def δ (q : ℝ) : ℝ := q^2 - 1
def φ (q c : ℝ) (j : ℕ) : RPoly := C c + C (q^j) * (X - C c)
def diff (q c : ℝ) (P : RPoly) : RPoly := (P.comp (φ q c 1) - P) /ₘ (X - C c)
def entry (q c ε : ℝ) (i : ℕ) (P : RPoly) : RPoly := C (ε^i) * (diff q c)^[i] P

def fullStack {m : ℕ} (N : ℕ) (q c ε : ℝ) (H : Generators m) : Mat RPoly (N+N) m :=
  stack (Matrix.of fun (i : Fin N) j => entry q c ε i.val (H.F j))
    (Matrix.of fun (i : Fin N) j => entry q c ε i.val (H.G j))

def cover : RF := Bridge.t - Bridge.t⁻¹
def pull (P : RPoly) : RF := P.eval₂ (algebraMap ℝ RF) cover

/-- One row of (5.2). The correction sum is multiplied by u, independent of c. -/
def rowValue (m : ℕ) (q c ε : ℝ) (i : Fin m) (F G : RPoly) : RF :=
  let A := fun j => pull (entry q c ε j F)
  let B := fun j => pull (entry q c ε j G)
  let k := m - 1 - i.val
  A i.val + algebraMap ℝ RF (sign i.val) *
    (Bridge.t * B k + cover * ∑ j ∈ Finset.range (i.val/2), B (k+2*(j+1)))

def matrix (d : Size) (c₀ q c ε : ℝ) : Mat RF d.m d.N :=
  Matrix.of fun i j =>
    let F : RPoly := if j.val ≤ d.D then (X - C c₀)^j.val else 0
    let G : RPoly := if d.D < j.val then (X - C c₀)^(j.val - (d.D+1)) else 0
    rowValue d.m q c ε i F G

def response (d : Size) (q c ε : ℝ) (H : Generators d.m) : RF :=
  Bridge.t^(d.L - d.a) *
    (Matrix.of fun i j => rowValue d.m q c ε i (H.F j) (H.G j)).det

def FrameCoordinates : Prop :=
  ∀ d : Size, d.valid → ∀ c₀ q c ε : ℝ,
    (∀ H : Generators d.m, gradeV d.D H.F → gradeV d.dG H.G →
      ∃! Y : BasisMat ℝ d.m d.p, fromColumns d c₀ Y = H) ∧
    ∀ Y : BasisMat ℝ d.m d.p,
      (Frame Y ↔ paired d.D d.dG (fromColumns d c₀ Y)) ∧
      Bridge.scaled (d.L - d.a : ℕ) (matrix d c₀ q c ε) Y =
        response d q c ε (fromColumns d c₀ Y)

def DifferenceRule : Prop :=
  ∀ (q c ε : ℝ) (i k : ℕ), i ≤ k →
    entry q c ε i ((X - C c)^k) =
      C (ε^i * ∏ j ∈ Finset.range i, (q^(k-j)-1)) * (X - C c)^(k-i)

def ν (k l : ℕ) := Nat.choose k 2 + Nat.choose l 2
def excess (a b : ℕ) (I : Fin a → ℕ) (J : Fin b → ℕ) : ℤ :=
  ((∑ i, I i) : ℤ) + (∑ j, J j : ℕ) - (ν a b : ℤ)

def gradeBound (d : Size) (x η : ℤ) : ℤ := d.L + (1+(d.e : ℤ))*x - 2*x^2 - η

def listMinor {m k l : ℕ} (q c ε : ℝ) (H : Generators m)
    (I : Fin k → ℕ) (J : Fin l → ℕ) : RPoly :=
  (Matrix.of fun (i : Fin m) j =>
    if hi : i.val < k then entry q c ε (I ⟨i.val,hi⟩) (H.F j)
    else if hj : i.val-k < l then entry q c ε (J ⟨i.val-k,hj⟩) (H.G j)
    else 0).det

def shiftedDet {m : ℕ} (k : ℕ) (q c : ℝ) (H : Generators m) : RPoly :=
  (Matrix.of fun (i : Fin m) j => if i.val < k then (H.F j).comp (φ q c i.val)
    else (H.G j).comp (φ q c (i.val-k))).det

def prefixPoly {m : ℕ} (k l : ℕ) (q c : ℝ) (H : Generators m) : RPoly :=
  shiftedDet k q c H /ₘ ((X - C c)^(ν k l))

def Grades : Prop :=
  ∀ d : Size, d.valid → ∀ (q c ε : ℝ) (H : Generators d.m),
    gradeV d.D H.F → gradeV d.dG H.G →
    (∀ (k l : ℕ) (I : Fin k → ℕ) (J : Fin l → ℕ), k+l = d.m →
      grade (gradeBound d ((k:ℤ)-d.a) (excess k l I J)) (listMinor q c ε H I J)) ∧
    ∃ P : RPoly, P.natDegree ≤ d.n ∧ response d q c ε H = embed P

/-- At each row take A, the principal B summand, or a correction B summand. -/
abbrev Selection (m : ℕ) := (i : Fin m) → Option (Fin (i.val/2 + 1))

def topSelection (d : Size) : Selection d.m :=
  fun i => if i.val < d.a then none else some 0

def firstCount {m : ℕ} (z : Selection m) : ℕ :=
  ∑ i, if (z i).isNone then 1 else 0

def corrections {m : ℕ} (z : Selection m) : ℕ :=
  ∑ i, match z i with
    | none => 0
    | some j => if j.val = 0 then 0 else 1

def summand (d : Size) (q c ε : ℝ) (H : Generators d.m) (z : Selection d.m) : RF :=
  Bridge.t^(d.L-d.a) *
    (Matrix.of fun (i j : Fin d.m) =>
      match z i with
      | none => pull (entry q c ε i.val (H.F j))
      | some l => algebraMap ℝ RF (sign i.val) *
        (if l.val = 0 then Bridge.t else cover) *
        pull (entry q c ε (d.m - 1 - i.val + 2*l.val) (H.G j))).det

/-- The lower Laurent exponent, the upper grade and the unique possible
top-degree contribution in Lemma 5.2, with the row-order sign restored. -/
def TopPrefix : Prop :=
  ∀ d : Size, d.valid → ∀ (q c ε : ℝ) (H : Generators d.m),
    gradeV d.D H.F → gradeV d.dG H.G →
    ∃ F : Selection d.m → RPoly, (∀ z, embed (F z) = summand d q c ε H z) ∧
      response d q c ε H = embed (∑ z, F z) ∧
      (∀ z, let x := (firstCount z : ℤ) - d.a
            let r := (corrections z : ℤ)
            grade ((d.n : ℤ) - x*(2*x-d.e) - 2*r) (F z) ∧
            (∀ j : ℕ, (j : ℤ) < (2*x-d.e)*(x-1) → (F z).coeff j = 0) ∧
            (z ≠ topSelection d → (F z).coeff d.n = 0)) ∧
      (F (topSelection d)).coeff d.n =
        sign (d.a*(d.m-d.a)) *
          (listMinor q c ε H (Fin.val : Fin d.a → ℕ) (Fin.val : Fin (d.m-d.a) → ℕ)).coeff d.L

def PrefixIdentity : Prop :=
  ∀ d : Size, d.valid → ∀ (q c ε : ℝ) (H : Generators d.m), validQ q →
    ∀ k l : ℕ, k+l = d.m →
      shiftedDet k q c H = (X - C c)^ν k l * prefixPoly k l q c H ∧
      listMinor q c ε H (Fin.val : Fin k → ℕ) (Fin.val : Fin l → ℕ) =
        C (ε^(ν k l) / q^(Nat.choose k 3 + Nat.choose l 3)) * prefixPoly k l q c H

def P : ℕ → RPoly
  | 0 => 1
  | 1 => X
  | n+2 => X * P (n+1) + P n

def Jdet (d : Size) (q c : ℝ) (H : Generators d.m) :=
  prefixPoly (d.a+1) d.g q c H

def Wdet (d : Size) (q c : ℝ) (H : Generators d.m) :=
  prefixPoly d.a (d.g+1) q c H

/-- Two independently varying nonzero scalar sequences on one and the same frame. -/
def adjacentLimit (d : Size) (q c : ℝ) (H : ℕ → Generators d.m) : Prop :=
  ∃ α β : ℕ → ℝ, (∀ i, α i ≠ 0 ∧ β i ≠ 0) ∧
    PolyLimit d.L (fun i => C (α i)⁻¹ * Jdet d q c (H i)) (P (d.L-1)) ∧
    PolyLimit d.L (fun i => C (β i)⁻¹ * Wdet d q c (H i)) (P d.L)

def adjacent (d : Size) (q c : ℝ) : Prop :=
  ∃ H : ℕ → Generators d.m, (∀ i, paired d.D d.dG (H i)) ∧ adjacentLimit d q c H

/-- Failure allows zero response and an arbitrary real multiplier at every index. -/
def failure (d : Size) (q c : ℝ) (ε : ℕ → ℝ) (H : ℕ → Generators d.m) : Prop :=
  Tendsto ε atTop (𝓝[>] 0) ∧
  ∀ i, 0 < ε i ∧ paired d.D d.dG (H i) ∧
    ∃ ξ : ℝ, response d q c (ε i) (H i) = algebraMap ℝ RF ξ * Bridge.t^d.n

def Reduction : Prop :=
  ∀ d : Size, d.valid → ∃ r : ℝ, 0 < r ∧
    ∀ q c : ℝ, validQ q → |q+1| < r → |c| < r →
    ∀ (ε : ℕ → ℝ) (H : ℕ → Generators d.m), failure d q c ε H →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ adjacentLimit d q c (H ∘ ψ)

end CriticalFeedback.Dilation
