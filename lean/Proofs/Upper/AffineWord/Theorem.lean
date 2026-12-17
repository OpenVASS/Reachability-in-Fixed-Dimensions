import Proofs.Upper.AffineWord.Routes

/-! Clamp the opening to zero on waiting rows. It agrees with the
original opening on every tested row. This is enough for payment
and for the conversion to a nested reply. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger
open Retain Greedy Redemption

namespace RankSelection

variable {d L M P n a b i j r k p q s h B N z c f g X Y e l w t u v : ℕ}
    {G K : List (Arc d)} {A C : Chunk d} {H V : Space d} {S T W D : Finset (Fin d)}
    {x y : Stock d} {m m' m₁ m₂ : List (Stock d)} {R μ ν : ℕ → ℕ}
    {cs ds : List (Visit d P)} {F : Visit d P} {α : ℝ}

variable {U E n' : ℕ} {J : Finset (Fin d)}

theorem affine_of_word (hw : AffineWord) : AffineRequests := by
  obtain ⟨c,w,g,hword⟩ := hw
  obtain ⟨f,k,hslot⟩ := hword.short
  obtain ⟨l,hnative⟩ := hword.native
  obtain ⟨e,he⟩ := actual_ledger
  obtain ⟨u,hu⟩ := first_reply c (w+f) e e
  have ee := elementary_start (id : ℕ → ℕ)
  obtain ⟨j,hj⟩ := (ee.elementary k).pair (ee.elementary l)
  refine ⟨u,j,?_⟩
  intro d r G H J C n L s h U hr hd hd' hl hv hG hj' hw' hsrc h₀
  let T := J \ C.waiting
  let X := L+L*L+s
  have hdH : dimension H ≤ d := by simpa [dimension,Stock] using H.finrank_le
  have hL : r ≤ L := by
    have := h₀.projected hG
    omega
  have good := h₀.good.relax le_rfl le_rfl (Nat.le_add_left U s)
  obtain ⟨m,hm⟩ := he G H C _ _ _ L hd' hl hv hG good
  let y := opening C (elementary e (L+(s+U)))
  let x : Stock d := fun i => if i ∈ C.waiting then 0 else y i
  have hx : x ∈ silentSpace ⊤ C.waiting :=
    ⟨Submodule.mem_top,fun _ hi => if_pos hi⟩
  have heq : ∀ i ∈ T, x i = y i := fun _ hi => if_neg (Finset.mem_sdiff.mp hi).2
  have hp : Ledger.Paid T x m := (hm.paid _).mono (fun i hi => (heq i hi).ge)
  apply hu G H J C x m (by omega) hL good hm (fun i hi => (heq i hi).le)
  intro R hR
  have hX : L ≤ X := by unfold X;omega
  have sc : Scene G C H X := ⟨hd'.trans hX,hl.trans hX,fun _ h i => (hv _ h i).trans hX,
    hG,good.run,fun _ h => (h₀.good.entry _ h).trans (Nat.le_add_left ..),
    fun _ h => hw' _ (h₀.waiting h)⟩
  have hs := silent_support hj' C.waiting
  cases hsrc with
  | short _ hh hlen hup =>
    exact (hslot G C H T x m R hr sc hd hlen hup hs hh hm.source hx hp hR).relax
      ((hj n).1.trans (Nat.le_succ _)) (fun _ => price.mono (Nat.le_add_left ..) le_rfl)
      (fun _ => Nat.mul_le_mul_left _ (price.mono (Nat.le_add_left ..) le_rfl))
  | letters P hh hP hP' ha =>
    exact (hnative G C H T x m R hr sc hd hs hh (Or.inl ⟨P,hP,hP'.trans hX,ha⟩)
      hm.source hp hR).relax ((hj n).2.trans (Nat.le_succ _))
      (fun _ => price.mono (Nat.le_add_right ..) le_rfl)
      (fun _ => Nat.mul_le_mul_left _ (price.mono (Nat.le_add_right ..) le_rfl))
  | few P hh hP hf =>
    exact (hnative G C H T x m R hr sc hd hs hh (Or.inr ⟨P,hP,hf⟩)
      hm.source hp hR).relax ((hj n).2.trans (Nat.le_succ _))
      (fun _ => price.mono (Nat.le_add_right ..) le_rfl)
      (fun _ => Nat.mul_le_mul_left _ (price.mono (Nat.le_add_right ..) le_rfl))

end RankSelection
end VASS.Ordinary.Raw.Terminal.Outer

namespace VASS.Ordinary

theorem even_from_word : EvenFromWord := fun h =>
  even_from_affine (Raw.Terminal.Outer.RankSelection.affine_of_word h)

end VASS.Ordinary
