import Statements.SignedRays
import Proofs.Upper.SplitResidual.Theorem

/-! Keep both the signed form of the total and the signed forms
for individual positions in the integral decomposition. -/

namespace VASS.Linear.Ledger

open Ordered Selection

variable {d n k : ℕ} {I X : Type} {f : X → I} {S : Finset I} {C : I → Stock d → Prop}
    {x y z b c v : Stock d} {D T R : Finset (Fin d)} {i : Fin d}
    {p q r s t u w m : List (Stock d)} {a a' : X} {cs ds es : List X}
variable {B K N M E : ℕ} {α β ε : ℝ} {ts vs us : List X}
    {p₁ p₂ q₁ q₂ r₁ r₂ t₁ t₂ : List (Stock d)}

namespace IntegralChange

theorem zero : IntegralChange (0 : Stock d) := fun _ => ⟨0,by simp⟩

theorem add (hx : IntegralChange x) (hy : IntegralChange y) : IntegralChange (x+y) := by
  intro i
  obtain ⟨a,ha⟩ := hx i
  obtain ⟨b,hb⟩ := hy i
  exact ⟨a+b,by simp [ha,hb]⟩

theorem neg (hx : IntegralChange x) : IntegralChange (-x) := by
  intro i
  obtain ⟨a,ha⟩ := hx i
  exact ⟨-a,by simp [ha]⟩

theorem total (h : ∀ v ∈ p, IntegralChange v) : IntegralChange p.sum := by
  induction p with
  | nil => exact zero
  | cons v p ih =>
    rw [List.sum_cons]
    exact (h _ List.mem_cons_self).add (ih fun _ hv => h _ (List.mem_cons_of_mem _ hv))

theorem gap (hx : IntegralChange x) (h : x i ≠ 0) : 1 ≤ |x i| := by
  obtain ⟨a,ha⟩ := hx i
  rw [ha] at h ⊢
  have h' : (0:ℤ) < |a| := abs_pos.mpr (by exact_mod_cast h)
  exact_mod_cast (show (1:ℤ) ≤ |a| by omega)

end IntegralChange

namespace Ray

variable {J : Type} [Fintype J] {A A' : Form d J} {L : List (Form d J)} {w₀ w' : J → ℝ}

theorem integral_change (h : Small (matrix T A L w₀) B w') (he : A' ∈ L) :
    IntegralChange (value A' w') := by
  intro i
  obtain ⟨k,rfl⟩ := List.mem_iff_get.mp he
  obtain ⟨n,_,h'⟩ := h.2 (.inr (k,i))
  change evaluate (signed _ _) _ = _ at h'
  rw [signed_eval] at h'
  change ∃ z : ℤ, evaluate _ _ = (z : ℝ)
  split at h'
  · exact ⟨-(n:ℤ),by rw [Int.cast_neg,Int.cast_natCast,← h',neg_neg]⟩
  exact ⟨n,by rw [h',Int.cast_natCast]⟩

theorem signed_blend (hc : Conic (Small (Residual.tests L w₀) B) w₀)
    (ha : ∀ z, (∀ j, 0 ≤ z j) → Assigned f C cs (word L z))
    (hb : d*((L.length+1+1)*B) ≤ E) : SignedBlend f C E cs (word L w₀) := by
  let P (z : J → ℝ) := Weak (Residual.tests L w₀) z ∧ SignedBlend f C E cs (word L z)
  have base (z) (h : Small (Residual.tests L w₀) B z) : P z := by
    refine ⟨h.weak,.small (ha _ h.1) ?_ ((Residual.cost h).trans (Nat.cast_le.mpr hb))⟩
    intro v hv
    obtain ⟨F,hF,rfl⟩ := List.mem_map.mp hv
    exact integral_change h (List.mem_cons_of_mem _ hF)
  suffices P w₀ from this.2
  apply hc.induction (Q := P)
  · exact base 0 ⟨fun _ => le_rfl,fun _ => ⟨0,Nat.zero_le _,by simp [evaluate]⟩⟩
  rintro z y a hz ⟨hy,hy'⟩ ha'
  have h := weak_scale hz.weak ha'
  have hs := SignedBlend.scale ha' (base z hz).2
  rw [← word_scale] at hs
  have ht := Residual.total_add h hy
  simp only [sum_word] at ht
  exact ⟨weak_add h hy,.add hs hy' (word_add ..) (Residual.cost_add h hy) ht⟩

end Ray

theorem signed_rays : SignedRays := by
  obtain ⟨c,hc⟩ := Residual.size
  refine ⟨c,?_⟩
  intro d n M X I f C cs p hm hn hp
  obtain ⟨J,fJ,A,L,w,hJ,hL,_,hl,hw,_,rfl,ha⟩ :=
    Ray.represent hm hp (x := 0) (fun _ => le_rfl)
  obtain ⟨B,hb,h⟩ := Residual.rays (hL.le.trans hn)
    (hJ.trans (Nat.mul_le_mul_right _ (Nat.succ_le_succ hn))) hl hw
  exact Ray.signed_blend h ha (hb.trans (hc d n M))

end VASS.Linear.Ledger
