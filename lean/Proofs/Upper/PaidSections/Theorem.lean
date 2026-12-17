import Proofs.Upper.PaidSections.Block
import Proofs.Upper.SplitRequest.Final

/-! Charge the peak condition on actual visit boundaries. The realized
suffix retains the same letters as the original supply, payment and
suffix visits. -/

namespace VASS.Ordinary.Raw.Terminal.Retain

open Travel Linear Linear.Ordered Linear.Ledger Linear.Selection

variable {d P n K E B a b j k l : ℕ} {G : List (Arc d)} {A : Chunk d}
    {T R D : Finset (Fin d)} {x y z : Stock d} {p q r t f g w m u : List (Stock d)}
    {C : Visit d P} {cs ds es fs us vs : List (Visit d P)} {α s : ℝ}
    {Ω : Finset (Letter d P)}


theorem paid_sections : PaidSections := by
  obtain ⟨c,hc⟩ := section_request
  obtain ⟨c',hc'⟩ := large_payment
  refine ⟨c,c',?_⟩
  intro d P n a b j k l K G A T R D x cs us es vs Ω s α E B F J h
    hk hf hd hr hcs hus hes hvs hn hp hu hu' hds he hα hα' hs hlow hx hy ho hj
  have hn₀ : (cs++us++es).length ≤ n := (List.prefix_append _ vs).length_le.trans hn
  have hn₁ : vs.length ≤ n := by
    rw [List.length_append] at hn
    exact (Nat.le_add_left ..).trans hn
  rw [moves_append (cs++us++es)] at hp
  obtain ⟨fs,f,g,p,q,r,hsec⟩ := hc G A R D x cs us es s hk hf hd hcs hus hes hn₀
    (hp.first.sub hr) hs hlow hx hy
  have hfree : FreeOrder (T \ R) x (moves fs) := by
    apply hsec.free_order
    intro i hi
    apply le_trans _ (ho _ hi).1
    have hh : 0 ≤ h i := hp.last.start (Finset.mem_sdiff.mp hi).1
    have hl : 0 ≤ (F:ℝ)*s := mul_nonneg (Nat.cast_nonneg _) hs
    unfold J
    rw [add_mul]
    exact (le_add_of_nonneg_right hl).trans (le_add_of_nonneg_right (mul_nonneg hα hh))
  obtain ⟨_,ha⟩ := hc' d n (columnBound d P)
  obtain ⟨w,t,m₁,m₂,hadv,hm,hadj⟩ := ha Visit.letter Ω Letter.generates T R D (cs++us)
    us es vs x h r.sum (moves fs) f g p q (pooled vs) α s
    ((requestCost d K n + F:ℕ):ℝ) F hd hr hu he hsec.supply hsec.payment hsec.early hsec.late
    hsec.paid hsec.signs hsec.balance (letter_columns d P) hn₁ hu' hds hvs.coarsens.2
    (paid_coarsen hvs.coarsens.1 hp.last) hα hα' hy hsec.allowance hsec.small
    hsec.zero (fun i _ => congrFun hsec.entrance i) ho
    (fun i hi => suffix_peak (hj i hi))
  exact ⟨_,_,_,_,hsec.block hvs hfree hadv.late hm hadj⟩

end VASS.Ordinary.Raw.Terminal.Retain
