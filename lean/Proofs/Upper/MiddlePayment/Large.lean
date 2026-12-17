import Statements.LargePayment
import Proofs.Upper.MiddlePayment.Peak
import Proofs.Upper.MiddlePayment.Overlay

/-! The lower entrance suffices both before and after the extra
change. An endpoint estimate pays for the possible loss at that change.
The projected stock calculation is independent of the choice of pool. -/

namespace VASS.Linear.Ledger

open Ordered Selection

variable {d n k : ℕ} {I X : Type} {f : X → I} {S : Finset I} {C : I → Stock d → Prop}
    {x y z b c v : Stock d} {D T R : Finset (Fin d)} {i : Fin d}
    {p q r s t u w m : List (Stock d)} {a a' : X} {cs ds es : List X}
variable {B K N : ℕ} {α β ε : ℝ} {ts vs us : List X}
    {p₁ p₂ q₁ q₂ r₁ r₂ t₁ t₂ : List (Stock d)}

variable {M E : ℕ}



variable {δ h : Stock d}

theorem cushion.eq (hz : δ i = 0) : cushion y δ i = y i := by
  simp [cushion,hz]

theorem cushion.paid (hu : Preserves [δ] u) : Paid T (y-cushion y δ) u := by
  apply FreeOrder.paid
  apply FreeOrder.replace _ hu
  intro i hi
  have h₁ : cushion y δ i ≤ y i := min_le_left _ _
  have h₂ : cushion y δ i ≤ y i + δ i := min_le_right _ _
  have he : expense [δ] i = |δ i| := by simp [expense,variation]
  rw [he,List.sum_singleton,Pi.sub_apply,sub_le_iff_le_add]
  exact abs_le.mpr ⟨by linarith only [h₂],by linarith only [h₁]⟩

theorem cushion.bound {A : ℝ}
    (hp : travel Finset.univ p ≤ A)
    (he : h i = (y+p.sum+δ) i)
    (h₁ : A + α*h i ≤ y i)
    (h₂ : 2*A + α*h i ≤ h i) :
    A + α*h i ≤ cushion y δ i := by
  apply le_min h₁
  rw [Pi.add_apply,Pi.add_apply] at he
  have hm := ((le_abs_self (p.sum i)).trans (abs_sum p i)).trans
    ((le_travel (Finset.mem_univ i) p).trans hp)
  linarith only [he,h₂,hm]

theorem large_payment : LargePayment := by
  obtain ⟨c,hc⟩ := peak_payment
  refine ⟨c,fun d n M => ?_⟩
  intro E
  obtain ⟨hE,hpeak⟩ := hc d n M
  refine ⟨hE,?_⟩
  intro X I f S C T R D cs ds es vs y h δ w a b p q v α s C₁ C₂
    hd hr hu hf ha hb hp hq h₀ hs he hm hn hv hds hva hvp hα hα' hmass hw hcost hz ht ho hj
  have hy : Paid R (cushion y δ) (w++a++b) := h₀.mono (fun _ hi => (cushion.eq (hz _ hi)).ge)
  have hl (k : ℕ) (i) (hi : i ∈ D) :
      0 ≤ (cushion y δ+(w++a).sum) i + (b.take k).sum i + p.sum i + (q.take k).sum i := by
    rw [Pi.add_apply,cushion.eq (hz _ (hd hi))]
    exact he k i hi
  have hcost' : travel Finset.univ (w++a++b++p++q) ≤ (C₁+C₂)*s := by
    rw [List.append_assoc (w++a++b),travel_append,add_mul]
    exact add_le_add hw hcost
  have hx (i) (hi : i ∈ T \ R) : (C₁+C₂)*s + α*h i ≤ cushion y δ i :=
    cushion.bound hcost' (ht _ (Finset.mem_sdiff.mp hi).1) (ho i hi).1 (ho i hi).2
  obtain ⟨r,t,a',b',had,he'⟩ := hpeak f S C T R D cs ds es vs (cushion y δ) h
    w a b p q v α s C₁ C₂ hd hr hu hf ha hb hp hq hy hs hl hm hn hv hds hva hvp hα hα'
    hmass hw hcost hx hj
  refine ⟨r,t,a',b',had,he',?_⟩
  intro u z hδ hzu
  obtain ⟨hpaid,hpr⟩ := he'.overlay (y := y) (cushion.paid hδ) hzu (by
    intro i hi
    rw [List.sum_append,hδ.1,List.sum_singleton,← add_assoc]
    exact (ht i hi).le)
  exact ⟨hpaid,(((Preserves.refl _).append hδ).append (Preserves.refl v)).trans hpr⟩

end VASS.Linear.Ledger
