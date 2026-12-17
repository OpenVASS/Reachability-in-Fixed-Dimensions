import Statements.Paste
import Proofs.Upper.Capped.Guard

namespace VASS.Ordinary.Travel

variable {d p q r B L V : ℕ} {G H w u v : List (Arc d)} {S F C U : Finset (Fin d)}
    {x y : Row d} {i j : Fin d} {a : Arc d}
variable {A D E X Y Z M k m n : ℕ} {t g : List (Arc d)} {cs : List (List (Arc d))}
variable {K P R T l z : ℕ} {I J : Finset (Fin d)} {b f g₁ g₂ : Row d}
variable {N O W : ℕ}


theorem clipped_bridge (hw : Legal S y w) (he : effort w ≤ V)
    (hb : ∀ i ∈ S, clip y (A+V) i ≤ x i) :
    Legal S x w ∧ ∀ i ∈ S, clip (y + effect w) A i ≤ x i + effect w i := by
  constructor
  · intro u v e i hi
    have hv : 0 ≤ (V : ℤ) + effect u i := protected_effort (S := S) he u v e i hi
    have := hw u v e i hi
    have := hb i hi
    unfold clip at *
    omega
  · intro i hi
    have := (effect_effort w i).trans he
    have := hb i hi
    simp only [clip,Pi.add_apply] at *
    omega

theorem Meets.funded (h : Meets (S \ U) J y b R w) (hj : J ⊆ S \ U)
    (hi : I ⊆ U ∪ J) (hb : ∀ i ∈ S, b i ≤ B) (he : effort w ≤ E)
    (h₁ : ∀ i ∈ S, y i ≤ x i)
    (h₂ : ∀ i ∈ U, (R : ℤ) + B + E ≤ x i) : Meets S I x b R w := by
  have hh := h.mono hj (fun i ht => h₁ i (Finset.mem_sdiff.mp ht).1)
  have large (i) (ht : i ∈ U) : (R : ℤ) + B ≤ x i + effect w i := by
    have := h₂ i ht
    have := (effect_effort w i).trans he
    omega
  constructor
  · intro u v e i ht
    by_cases hu : i ∈ U
    · have : 0 ≤ (E : ℤ) + effect u i := protected_effort (S := S) he u v e i ht
      have := h₂ i hu
      omega
    · exact hh.legal u v e i (Finset.mem_sdiff.mpr ⟨ht,hu⟩)
  · intro i ht
    by_cases hu : i ∈ U
    · have := large i hu
      have := hb i ht
      omega
    · exact hh.small i (Finset.mem_sdiff.mpr ⟨ht,hu⟩)
  · intro i ht
    rcases Finset.mem_union.mp (hi ht) with hu|hj
    · have := large i hu
      omega
    · exact hh.large i hj

theorem Meets.before (h : Meets S I (x + effect w) b R v) (hw : Legal S x w) :
    Meets S I x b R (w ++ v) := by
  refine ⟨hw.append h.legal,?_,?_⟩
  · intro i hi
    rw [effect_append,← add_assoc];exact h.small i hi
  · intro i hi
    rw [effect_append,← add_assoc];exact h.large i hi

theorem Meets.paste (h : Meets S U x (clip y (A+V)) (request K A B V R) u)
    (hw : Legal S y w) (he : effort w ≤ V)
    (hv : Meets (S \ U) J (clip (y + effect w) A) b R v)
    (ht : effort v ≤ K*R+A) (hj : J ⊆ S \ U)
    (hi : I ⊆ U ∪ J) (hb : ∀ i ∈ S, b i ≤ B) :
    Meets S I x b R (u ++ (w ++ v)) := by
  obtain ⟨hl,hm⟩ := clipped_bridge (x := x + effect u) hw he h.small
  apply Meets.before _ h.legal
  apply Meets.before _ hl
  refine hv.funded hj hi hb ht hm ?_
  intro i hu
  have := h.large i hu
  rw [request,Nat.add_mul,Nat.one_mul] at this
  have := (effect_effort w i).trans he
  rw [Pi.add_apply,Pi.add_apply]
  omega

end VASS.Ordinary.Travel
