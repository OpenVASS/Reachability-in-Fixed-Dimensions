import Statements.AccessGrowth

/-! TQ Appendix A.5 with the first-hit relaxation. The old comparison
may go negative after the first hit on each site. A section ends at
a cut, before any action there. -/

namespace VASS.Ordinary.Travel

variable {d : ℕ}

def Before (x : Row d) (w : List (Arc d)) (i : Fin d) (H : ℕ) :=
  ∀ u a v, w = u ++ a::v → x i + effect u i < H

structure Relaxed (G : List (Arc d)) (p q : ℕ) (S I : Finset (Fin d)) (x b : Row d)
    (w : List (Arc d)) (H : ℕ) : Prop where
  walk : Walk G p w q
  inside : I ⊆ S
  hits : ∀ i ∈ I, Reaches x w i H
  legal : ∀ u v, w = u ++ v → ∀ i ∈ S, Before x u i H → 0 ≤ x i + effect u i
  small : ∀ i ∈ S, ¬Reaches x w i H → b i ≤ x i + effect w i

/-- Paired sections witness the reserves. The left word is the
comparison, the right word the selected travel. The two cuts in a
pair have the same control. On each newly added site, the new stock
pays for all later travel, the request and the small target. -/
inductive Sections (G : List (Arc d)) (b : Row d) (H R : ℕ) :
    ℕ → ℕ → Finset (Fin d) → Row d → Row d → List (Arc d) → List (Arc d) → Prop
  | tail {p q S x y u v} :
      Walk G p u q → Walk G p v q → (∀ i ∈ S, ¬Reaches x u i H) →
      Legal S y v → (∀ i ∈ S, b i ≤ y i + effect v i) →
      Sections G b H R p q S x y u v
  | step {p q r S x y u v w t} (U : Finset (Fin d)) :
      U.Nonempty → U ⊆ S → Walk G p u r → Walk G p v r →
      (∀ i ∈ S, Before x u i H) → (∀ i ∈ S \ U, ¬Reaches x u i H) →
      Legal S y v →
      (∀ i ∈ U, (R : ℤ) + max 0 (b i) + effort t ≤ y i + effect v i) →
      Sections G b H R r q (S \ U) (x + effect u) (y + effect v) w t →
      Sections G b H R p q S x y (u ++ w) (v ++ t)

structure SectionPlan (G : List (Arc d)) (p q : ℕ) (S I : Finset (Fin d)) (x b g : Row d)
    (u : List (Arc d)) (H T K A : ℕ) : Prop where
  direction : Direction G S I g K
  travel : ∀ R ≤ T, ∃ v, Sections G b H R p q S x (clip x A) u v ∧ Meter g v R K A

def FirstHit : Prop :=
  ∃ c, ∀ {d : ℕ} (G : List (Arc d)) (p q l z N X T H : ℕ) (S I : Finset (Fin d))
    (x b : Row d) (w : List (Arc d)),
    let W := elementary c (d+l+z)
    2 ≤ N → G.length ≤ N → BoundUpdates G N → Native G l z → T ≤ 2^N →
    Peak N X W ≤ H → (∀ i ∈ S, x i ≤ X) → (∀ i ∈ S, b i ≤ N) →
    Relaxed G p q S I x b w H →
    ∃ g, SectionPlan G p q S I x b g w H T W (N^W)

end VASS.Ordinary.Travel
