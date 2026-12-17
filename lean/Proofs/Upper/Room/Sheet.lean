import Proofs.Upper.Room.Port
import Proofs.Upper.Room.Large

namespace VASS.Ordinary.Raw.Reward.Space

open Rounding Journey Travel
variable {d m L M N B D E F K T X H p q r b : ℕ} {J : Journey d}
    {G W w u v c f g : List (Arc d)} {i j k l : Fin d} {π : Raw.Price d}
    {x y z a : Config d} {S U : Finset (Fin d)} {σ : ℤ}
    {C : Fin m → List (Arc d)} {n : Fin m → ℕ}

theorem complete (h : Served L J) (hB : norm b ≤ B) (hp : provision d L ≤ b)
    (hs : L + L*(2*L+1) ≤ b)
    (hC : Catalogue J.graph C) (hm : m ≤ L) (hS : single C ≤ L)
    (hW : Walk J.graph J.start.pc W J.finish.pc) (hW' : W.length ≤ L)
    (he : Balance C W J.start J.finish n) (hn : ∀ i, T ≤ n i)
    (hi : BothSigns J.graph i)
    (hh : ∀ l, ¬Silent J.graph l → l ≠ i →
      height L T ≤ max (J.start.stock l) (J.finish.stock l)) :
    ShallowAt J B ∨ ∃ P : Sheet d, P.Describes J B T := by
  classical
  obtain ⟨hl,hv,hc,hw,hf⟩ := h
  have hL : L ≤ b := by omega
  let S := Finset.univ.filter fun i => ¬ Silent J.graph i
  have hi' (i) (h : i ∉ S) : Silent J.graph i :=
    Classical.byContradiction fun e => h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩)
  have hx (i) (h : i ∉ S) := (hf i (hi' _ h)).1
  have hy (i) (h : i ∉ S) := (hf i (hi' _ h)).2
  have ht (l) (h : l ∈ S) := hh l (Finset.mem_filter.mp h).2
  have hlim (l) (h : l ∈ S) (he : Limited J.graph J.start J.word l b) : ShallowAt J B := by
    have ha : ¬Silent J.graph l := (Finset.mem_filter.mp h).2
    unfold Silent at ha
    push Not at ha
    exact ⟨l,ha,fun _ _ _ e g => (he _ _ _ e g).trans (by unfold norm at hB;omega)⟩
  obtain ⟨h₁,h₂,h₃⟩ := links (G := J.graph) (x := J.start) (y := J.finish) hc
  obtain ⟨⟨c,hc',hi⟩,⟨v,hv',hv''⟩⟩ := hi
  obtain ⟨q,hq⟩ := hc'.1
  obtain ⟨p,hp'⟩ := hv'.1
  rcases port hw h₁ h₃ hl hv hx hq (hc'.length_le.trans hl)
      (j := i) (by omega) ht hp with ⟨l,ha,hb⟩|⟨A,hA,hx',hk⟩
  · exact .inl (hlim l ha hb)
  rcases port hw.reverse h₂ (across h₃) (by rw [back_length];exact hl)
      (reverse_update hv) hy hp'.reverse (by rw [back_length];exact hv'.length_le.trans hl)
      (j := i) (T := T) (by rw [effect_back];omega)
      (fun l h hl => by rw [max_comm];exact ht l h hl) hp with ⟨l,ha,hb⟩|⟨D,hD,hy',hk'⟩
  · exact .inl (hlim l ha (hb.of_back hw))
  obtain ⟨R,hR,hR'⟩ := short_tour hc hl
  have hvb : BoundUpdates J.graph b := fun _ h i => (hv _ h i).trans hL
  right
  refine ⟨sheet J.start J.finish S A D C W b,
    sheet_size (hl.trans hL) hvb hC (hm.trans hL) hW (hW'.trans hL) hB,
    sheet_holds he hk hk' hn b,?_⟩
  intro x y k t ht he hm' hk
  exact sheet_restore (hl.trans hL) hvb hi' hC (hS.trans hL) hR (by omega) hW
    (hW'.trans hL) hA hD hx' hy' hB x y k ht he hm' hk

end VASS.Ordinary.Raw.Reward.Space
