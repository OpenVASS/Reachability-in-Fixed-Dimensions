import Statements.HighTravel
import Proofs.Upper.Rounds.Doubling
import Proofs.Upper.ZeroGain.Supply

namespace VASS.Ordinary.Travel

variable {d p q r B L V : ℕ} {G H w u v : List (Arc d)} {S F C U : Finset (Fin d)}
    {x y : Row d} {i j : Fin d} {a : Arc d}
variable {A D E X Y Z M k m n : ℕ} {t g b : List (Arc d)} {cs : List (List (Arc d))}
variable {K P R T l z : ℕ} {I J : Finset (Fin d)} {f g₁ g₂ : Row d}


theorem slope_mono (M : ℕ) : Monotone (slope M) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [slope]
  exact Nat.le_add_left ..

theorem scale_read (k : ℕ) (x : Row d) (i : Fin d) : (k • x) i = (k : ℤ) * x i := by
  rw [Pi.smul_apply,nsmul_eq_mul]

theorem Generated.mono (h : Generated G x) (hs : G ⊆ H) : Generated H x := by
  induction h with
  | zero => exact .zero
  | cycle hw => exact .cycle (hw.mono hs)
  | add _ _ ih ig => exact .add ih ig
  | scale k _ ih => exact .scale k ih

theorem Supply.generated (hs : Supply G p C U cs) : Generated G (effect cs.flatten) := by
  have h := hs.1
  clear hs
  induction cs with
  | nil =>
    rw [show effect ([] : List (List (Arc d))).flatten = 0 by ext; simp]
    exact .zero
  | cons w cs ih =>
    obtain ⟨_,_,_,hw⟩ := h _ List.mem_cons_self
    rw [List.flatten_cons,show effect (w ++ cs.flatten) = effect w + effect cs.flatten by
      ext;rw [effect_append,Pi.add_apply]]
    exact .add (.cycle hw) (ih fun _ ha => h _ (List.mem_cons_of_mem _ ha))

theorem Direction.mono (h : Direction G S I x K) (hk : K ≤ P) : Direction G S I x P :=
  { h with norm := fun i => (h.norm i).trans hk }

theorem Direction.zero (G : List (Arc d)) (S : Finset (Fin d)) (K : ℕ) :
    Direction G S ∅ 0 K := ⟨.zero,by simp,by simp,by simp⟩

namespace Meter

theorem mono (h : Meter x w R K A) (hk : K ≤ P) (ha : A ≤ B) : Meter x w R P B :=
  ⟨h.price.trans (Nat.add_le_add (Nat.mul_le_mul_right _ hk) ha),
    fun _ => (h.error _).trans ha⟩

theorem fixed (h : effort w ≤ A) (R : ℕ) : Meter 0 w R 0 A := by
  refine ⟨by simpa using h,?_⟩
  intro i
  simpa using (effect_effort w i).trans h

theorem join (h : Meter x u R K A) (e : Meter y v R P B) :
    Meter (x+y) (u ++ v) R (K+P) (A+B) := by
  constructor
  · rw [effort_append,Nat.add_mul]
    have := h.price
    have := e.price
    omega
  · intro i
    rw [effect_append,Pi.add_apply,mul_add,add_sub_add_comm]
    exact (Int.natAbs_add_le ..).trans (Nat.add_le_add (h.error i) (e.error i))

theorem scale (h : Meter x w (m*R) K A) : Meter (m • x) w R (K*m) A := by
  constructor
  · rw [Nat.mul_assoc];exact h.price
  · intro i
    rw [scale_read,← mul_assoc,mul_comm (R : ℤ),← Int.natCast_mul]
    exact h.error _

theorem shift (h : Meter x w (R+m) K A) (hn : ∀ i, (x i).natAbs ≤ K) :
    Meter x w R K (K*m+A) := by
  constructor
  · have := h.price
    rw [Nat.mul_add,add_assoc] at this
    exact this
  · intro i
    have he := h.error i
    rw [Int.natCast_add,add_mul,← sub_sub] at he
    have hu : ((m : ℤ) * x i).natAbs ≤ K*m := by
      rw [Int.natAbs_mul,Int.natAbs_natCast,Nat.mul_comm]
      exact Nat.mul_le_mul_right _ (hn _)
    omega

end Meter

theorem High.mono (h : High G p q S I x T K A) (hk : K ≤ P) (ha : A ≤ B) :
    High G p q S I x T P B := by
  refine ⟨h.direction.mono hk,h.quiet,?_⟩
  intro R hr
  obtain ⟨w,hw,he,hm⟩ := h.travel R hr
  exact ⟨w,hw,he.mono ha,hm.mono hk ha⟩

theorem High.before (h : High G q r S I x T K A) (hw : Walk G p w q) (he : effort w ≤ B) :
    High G p r S I x T K (B+A) := by
  refine ⟨h.direction,h.quiet,?_⟩
  intro R hr
  obtain ⟨u,hu,hs,hm⟩ := h.travel R hr
  have ht := (Meter.fixed he R).join hm
  rw [zero_add,zero_add] at ht
  exact ⟨_,hw.append hu,(protected_effort he).add hs,ht⟩

end VASS.Ordinary.Travel
