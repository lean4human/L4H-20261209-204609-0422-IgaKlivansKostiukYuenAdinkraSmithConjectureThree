import Mathlib

/- The graph predicate and matrix definitions follow TrureTuring (Apache-2.0),
   AdinkraPrismGraph.lean and AdinkraSmithRefutation.lean at
   0bfd2147cbda680ea2e9b4872abf86ad8ca7d1e5. -/

open Matrix Polynomial
open scoped BigOperators

/-- In cyclic order, the vertices visited by alternating colors `c` and `d`. -/
def AdinkraSmithThree.alternatingSquare {W K : Type*} (neighbor : K → W → W)
    (c d : K) (v : W) : Fin 4 → W :=
  ![v, neighbor c v, neighbor d (neighbor c v), neighbor d v]

/-- Definition 3 in matching form. Each pair of distinct colors
closes an alternating square and exhausts the incident edges of those colors
at its four distinct vertices. -/
structure AdinkraSmithThree.IsAdinkra {W : Type*} [Fintype W] {N : ℕ}
    (graph : SimpleGraph W) (step : Fin N → W → W) (sign : Fin N → W → ℤ)
    (height : W → ℤ) : Prop where
  colorsPos : 0 < N
  nonempty : Nonempty W
  bipartite : graph.IsBipartite
  matching : ∀ c v, step c (step c v) = v
  loopless : ∀ c v, step c v ≠ v
  adj_iff : ∀ v w, graph.Adj v w ↔ ∃ c, step c v = w
  uniqueColor : ∀ v w, graph.Adj v w → ∃! c, step c v = w
  symmetricSign : ∀ c v, sign c (step c v) = sign c v
  signUnit : ∀ c v, sign c v = 1 ∨ sign c v = -1
  squareDistinct : ∀ c d v, c ≠ d → Function.Injective (AdinkraSmithThree.alternatingSquare step c d v)
  squareCloses : ∀ c d v, step c (step d (step c v)) = step d v
  oddDash : ∀ c d v, c ≠ d →
    sign c v * sign d (step c v) * sign c (step d (step c v)) * sign d (step d v) = -1
  heightStep : ∀ c v, |height (step c v) - height v| = 1

/-- The signed adjacency matrix for one color in §6.1 of arXiv:2202.02821v1. -/
def AdinkraSmithThree.colorMatrix {W : Type*} [DecidableEq W] {N : ℕ}
    (neighbor : Fin N → W → W) (sign : Fin N → W → ℤ) (c : Fin N) : Matrix W W ℤ :=
  Matrix.of fun v w => if neighbor c v = w then sign c v else 0

/-- The degree matrix uses the ordinary, unsigned degree (N). -/
def AdinkraSmithThree.signedLaplacian {W : Type*} [DecidableEq W] {N : ℕ}
    (neighbor : Fin N → W → W) (sign : Fin N → W → ℤ) : Matrix W W ℤ :=
  (N : ℤ) • (1 : Matrix W W ℤ) - ∑ c, AdinkraSmithThree.colorMatrix neighbor sign c

/-- §6.2 specializes the colored Laplacian by giving the distinguished color weight
`X` and every other color weight one. The diagonal is the sum of the color weights. -/
noncomputable def AdinkraSmithThree.polynomialLaplacian {W : Type*} [DecidableEq W] {N : ℕ}
    (neighbor : Fin N → W → W) (sign : Fin N → W → ℤ) (distinguished : Fin N) :
    Matrix W W ℤ[X] :=
  let weight (c : Fin N) : ℤ[X] := if c = distinguished then X else 1
  (∑ c, weight c) • (1 : Matrix W W ℤ[X]) -
    ∑ c, weight c • (AdinkraSmithThree.colorMatrix neighbor sign c).map C

/-- Row and column operations over the input ring exhibit these ordered Smith factors. -/
def AdinkraSmithThree.HasSmithFactors {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (factors : Fin n → R) : Prop :=
  ∃ (U V : Matrix (Fin n) (Fin n) R),
    IsUnit U.det ∧ IsUnit V.det ∧ U * M * V = diagonal factors ∧
      ∀ ⦃i j⦄, i ≤ j → factors i ∣ factors j

/-- The first half of the factors are one. -/
def AdinkraSmithThree.halfFactors {R : Type*} [One R] (n : ℕ) (tail : R) (i : Fin n) : R :=
  if i.val < n / 2 then 1 else tail

def AdinkraSmithThree.integerFactors (n N : ℕ) : Fin n → ℤ :=
  AdinkraSmithThree.halfFactors n ((N : ℤ)^2 - N)

noncomputable def AdinkraSmithThree.polynomialFactors (n N : ℕ) : Fin n → ℤ[X] :=
  AdinkraSmithThree.halfFactors n
    (C (2 * ((N : ℤ) - 1)) * X + C (((N : ℤ) - 1) * ((N : ℤ) - 2)))

/-- Conjecture 3 of Iga–Klivans–Kostiuk–Yuen, arXiv:2202.02821v1, p. 33,
including both existence and the specified polynomial factors. -/
def wishpool_target_prop : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (q : ℕ) (G : SimpleGraph W)
    (neighbor : Fin (q + 1) → W → W) (sign : Fin (q + 1) → W → ℤ)
    (height : W → ℤ) (order : W ≃ Fin (Fintype.card W)),
    AdinkraSmithThree.IsAdinkra G neighbor sign height →
    AdinkraSmithThree.HasSmithFactors (Matrix.reindex order order (AdinkraSmithThree.signedLaplacian neighbor sign))
      (AdinkraSmithThree.integerFactors (Fintype.card W) (q + 1)) →
    AdinkraSmithThree.HasSmithFactors (Matrix.reindex order order (AdinkraSmithThree.polynomialLaplacian neighbor sign (Fin.last q)))
      (AdinkraSmithThree.polynomialFactors (Fintype.card W) (q + 1))
