import Statements.PriceFrame
import Statements.TreePrice

/-! WA C.2, Lemma D. Constant prices for projected changes.
A term's price only has to agree with the common price on its
space. Shrinking all spaces produces bounded representatives
simultaneously, including on trees with arbitrarily many sites. -/

namespace VASS.Ordinary.Travel.Pricing

open Linear Finset Matrix Shorten

variable {d p n L B C D E M R k : ℕ} {I J K O : Type}
  {S : Setup} {t : K → Term d I J} {F U : K → Frame I}
  {c : K → Finset O} {T : K → O → I → ℤ} {ρ q : O → ℝ} {x : K → ℝ}
  {θ b : ℝ} {a : K} {w : List (Arc d)}

def nextSpace (p L : ℕ) (S : Setup) := frameSize p (S.removal*L)

def constant (p L : ℕ) (S : Setup) :=
  priceWeight S.coeff +
    Tree.treeCost p p (p*(1*nextSpace p L S)) * Shorten.threshold S.coeff + 1

structure Level (S : Setup) (d i j p L B E M D R : ℕ) : Prop where
  prepared : S.Prepared d j i p p E M D R
  width : i ≤ p
  input : L ≤ S.input
  copy : p*(1*L) ≤ S.input
  equations : p*(B*L) ≤ S.input
  old : p*S.input + p*S.input ≤ S.coeff
  new : p*(p*(nextSpace p L S*L)) ≤ S.coeff

def applyInt [Fintype I] (T : O → I → ℤ) (v : I → ℤ) (i : O) := dot (T i) v

def changeOf (t : Term d I J) := readings t.map t.query.word

def Term.vector (t : Term d I J) (w : List (Arc d)) (i : I) := reading (t.map i) w

structure Supported (T : O → I → ℤ) (c : Finset O) : Prop where
  fits : Fits 1 T
  outside : ∀ i ∉ c, T i = 0

variable [Fintype I] [Fintype O]

def Agree (t : Term d I J) (F : Frame I) (T : O → I → ℤ) (ρ : O → ℝ) :=
  ∀ i, evaluate (F.gen i) t.price = evaluate (applyInt T (F.gen i)) ρ

noncomputable def wear (t : Term d I J) (F : Frame I) (E : ℕ) :=
  F.error (changeOf t) + (t.query.word.length : ℝ) / E

structure Shrink (t : Term d I J) (F U : Frame I) (B L : ℕ) (r : ℝ) : Prop where
  valid : U.Valid L
  smaller : U.smaller F
  cheap : ∀ i, |evaluate (U.gen i) t.price| ≤ r
  contains : ∀ v, F.contains v → (∀ i, (v i).natAbs ≤ B) →
    |evaluate v t.price| ≤ r → U.contains v

variable [Fintype K]

noncomputable def flow (t : K → Term d I J) (T : K → O → I → ℤ)
    (x : K → ℝ) (i : O) := ∑ a, x a * evaluate (T a i) (changeOf (t a))

noncomputable def bill (t : K → Term d I J) (F : K → Frame I) (T : K → O → I → ℤ)
    (E : ℕ) (x : K → ℝ) :=
  (∑ i, |flow t T x i|) + ∑ a, x a * wear (t a) (F a) E

def ConstantPrice : Prop :=
  ∀ {d : ℕ} {I J K O : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype O]
    (S : Setup) (t : K → Term d I J) (F : K → Frame I) (c : K → Finset O)
    (T : K → O → I → ℤ) (ρ : O → ℝ) (x : K → ℝ) (θ b : ℝ)
    (p L B E M D R : ℕ),
    Level S d (Fintype.card I) (Fintype.card J) p L B E M D R →
    Tree.Shape p c p ∅ univ → 0 ≤ x → 0 ≤ b → b ≤ θ →
    (∀ a, Supported (T a) (c a)) → (∀ a, (F a).Valid B) →
    (∀ a, Agree (t a) (F a) (T a) ρ) →
    (∀ a, (t a).Ready L R b) → (∀ a, (t a).query.guard.card ≤ S.counters) →
    (∀ a, (t a).query.Small M) →
    ∃ (U : K → Frame I) (q : O → ℝ),
      (∀ a, Shrink (t a) (F a) (U a) (S.removal*L) (nextSpace p L S)
        (Shorten.threshold S.coeff*θ)) ∧
      (∀ a, Agree (t a) (U a) (T a) q) ∧ (∀ i, |q i| ≤ constant p L S * θ) ∧
      θ * (∑ a, x a * (U a).error (changeOf (t a))) ≤
        2 * ((∑ a, x a * costs t a) + constant p L S * θ * bill t F T E x)

end VASS.Ordinary.Travel.Pricing
