import Proofs.Upper.PositiveReply.Sites

/-! When the rank sum is already low, defer the whole ledger.
In the remaining case spend the first tests on letters of the
entering alphabet, and defer the resulting lists together. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger
open Retain Greedy Redemption

namespace RankSelection

variable {d L M P n a b i j r k p q s h B N z c f g X Y e l w t u v : ℕ}
    {G K : List (Arc d)} {A C : Chunk d} {H V : Space d} {S T W D : Finset (Fin d)}
    {x y : Stock d} {m m' m₁ m₂ : List (Stock d)} {R μ ν : ℕ → ℕ}
    {cs ds : List (Visit d P)} {F : Visit d P} {α : ℝ}
variable {U E F₀ : ℕ} {J : Finset (Fin d)}

theorem defer (hr : 3 ≤ r) (ih : Ranked e c (r-1)) (sc : Scene G A H L)
    (hs : SmallKernel (silentSpace H A.waiting) L)
    (hz : ∃ z ∈ silentSpace H A.waiting, Available T z)
    (hd : rankOn H A.waiting + rankOn (silentSpace H A.waiting) T ≤ 2*r)
    (ho : OfferedList G A 0 A.word.length m)
    (hx : x ∈ silentSpace H A.waiting) (hp : Ledger.Paid T x m) (he : e ≤ f) :
    Choice G A T x 0 A.word.length m c (r-1) (fun B => price f (L+B)) R k 1 := by
  intro p q z hw
  refine ⟨p,q,⟨le_rfl,le_rfl,?_⟩,?_⟩
  · exact (Nat.add_le_add_left (Scan.width_mono d (Nat.le_add_left ..)) p).trans hw
  rw [one_mul]
  exact ih G A H T x m sc hs hz (by omega) le_rfl ho hx hp
    (price.mono he (Nat.le_add_right ..))

end RankSelection

open RankSelection

theorem positive_requests : PositiveRequests := by
  intro b
  obtain ⟨e,he⟩ := actual_ledger
  obtain ⟨u,shift⟩ := shifted b e
  obtain ⟨a,c,ih⟩ := positive_selection
  obtain ⟨f,_,hword⟩ := word a
  obtain ⟨g,hg⟩ := simple_letters
  obtain ⟨w,hw⟩ := first_reply c (a+f) e u
  refine ⟨w,g,?_⟩
  intro d r G H J C n L s h U hr hd hd' hl hv hG hj hw' h₀ hs hlevel hsign hdim
  let T := J \ C.waiting
  let V := silentSpace H C.waiting
  let X := L+L*L+s
  have hdH : dimension H ≤ d := by simpa [dimension,Stock] using H.finrank_le
  have hL : r ≤ L := by
    have := h₀.projected hG
    omega
  have good := h₀.good.relax le_rfl le_rfl (Nat.le_add_left U s)
  obtain ⟨m,hm⟩ := he G H C _ _ _ L hd' hl hv hG good
  obtain ⟨z,hz,hz',ht⟩ := hsign
  have hb := hz.mono (elementary_mono b (Nat.add_le_add_left (Nat.le_add_right s U) L))
  obtain ⟨x,hx,hx'⟩ := shift H C T hd' hs hlevel
    (fun i hi => (h₀.good.entry i hi).trans (Nat.le_add_right ..)) ⟨_,hb,hz',ht⟩
  apply hw G H J C x m hr hL good hm (fun i hi => (hx' i hi).2)
  intro R hR
  have hX : L ≤ X := by unfold X;omega
  have sc : Scene G C H X := ⟨hd'.trans hX,hl.trans hX,fun _ h i => (hv _ h i).trans hX,
    hG,good.run,fun _ h => (h₀.good.entry _ h).trans (Nat.le_add_left ..),
    fun _ h => hw' _ (h₀.waiting h)⟩
  have hK : SmallKernel V X :=
    (show SmallKernel V (L+L*L) from ⟨H,C.waiting,hs,rfl⟩).mono (Nat.le_add_right ..)
  have hp : Ledger.Paid T x m := (hm.paid _).mono (fun i hi => (hx' i hi).1)
  have hq : rankOn V T = dimension V := rank_supported (silent_support hj _)
  have h₁ : rankOn H C.waiting + rankOn V T = dimension H := hq ▸ rank_sum H _
  have h₂ : 0 < rankOn V T := by
    rw [hq]
    exact lt_of_lt_of_le (by decide : 0 < 3) h₀.silent
  have ih' : Ranked a c (r-1) := ih (r-1) (by omega)
  rcases hdim with hd₀|⟨hd₀,P,hP,hP',hAl⟩
  · exact defer hr ih' sc hK ⟨_,hz',ht⟩ (h₁.le.trans hd₀) hm.source hx hp (Nat.le_add_right ..)
  obtain ⟨cs,hcs,hn,rfl⟩ := visit_word G C P good.run hAl.1
    (fun Z hZ => (hAl.2 G (List.Subset.refl _) Z hZ).1) m hm.source
  have h := hword G C H T x cs R hr ih' sc (hP'.trans hX) hK ⟨_,hz',ht⟩ h₂
    (h₁.le.trans hd₀) (Nat.zero_le _) hcs (hn.trans (Nat.succ_le_succ sc.length))
    hx hp hR (Or.inl (hg d P n hd hP))
  exact h.relax le_rfl (fun _ => price.mono (Nat.le_add_left ..) le_rfl)
    (fun _ => Nat.mul_le_mul_left _ (price.mono (Nat.le_add_left ..) le_rfl))

end VASS.Ordinary.Raw.Terminal.Outer
