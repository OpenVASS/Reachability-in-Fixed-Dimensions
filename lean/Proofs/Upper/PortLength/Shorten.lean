import Proofs.Upper.PortLength.Floors
import Proofs.Upper.Gap.Top

namespace VASS.Ordinary.Raw.Chain

open Linear

variable {d B T b t k : ℕ} {s r : Chain d} {x y a e : Stocking d} {J : Journey d}

variable {L N M i j : ℕ} {u v : Chain d} {K : Journey d}


variable {P R Q : ℕ} {A F : Model d} {H : Type} [Fintype H]

open Journey Bounds

def replaced (J : Journey d) (x y : Stocking d) (w : List (Arc d)) : Journey d :=
  ⟨J.graph,w,atStock J.start x,atStock J.finish y⟩

theorem Ready.top (h : Ready L (visit J)) (hk : cycleRank J.graph ≤ k)
    (hx : ∀ i, clip L J.start i ≤ x i) (hy : ∀ i, clip L J.finish i ≤ y i)
    (w : List (Arc d)) : TopSlot (replaced J x y w).instanceOf k := by
  obtain ⟨hl,hv,hs,hw,he⟩ := h
  have hh := (links (x := J.start) (y := J.finish) (G := J.graph) hs).2.2
  refine ⟨hk,fun _ => ⟨hs,fun i hi => ?_⟩⟩
  have hg : Silent J.graph i := hi
  exact ⟨floor_clip (floor_of_visit hw he hh hg) hg hl hv (hx i),
    floor_clip (floor_of_visit hw.reverse (back_subset he) (across hh) hg.reverse)
      hg.reverse (by rw [back_length];exact hl) (Travel.reverse_update hv) (hy i)⟩

def Shorten (k b : ℕ) : Prop :=
  ∀ {d : ℕ} (J : Journey d) (L R : ℕ), 0 < L → d ≤ L → L ≤ R →
    Ready L (visit J) → cycleRank J.graph ≤ k →
    ∀ x y w, Bounded (portLimit R) x → Bounded (portLimit R) y →
      (∀ i, clip L J.start i ≤ x i) → (∀ i, clip L J.finish i ≤ y i) →
      Run J.graph (atStock J.start x) w (atStock J.finish y) →
      Connects J x y (elementary b R)

theorem Strategy.shorten (h : Strategy k) : ∃ b, Shorten (k+1) b := by
  obtain ⟨a,ha⟩ := cap_bound h
  have he := elementary_start (id : ℕ → ℕ)
  have hv : Within (elementaryFamily id) portLimit :=
    (Within.const 2).pow (he.add (he.lower fun n => Nat.div_le_self n 2))
  obtain ⟨b,hb⟩ := ((he.add hv).elementary a).iterate 1
  refine ⟨b,?_⟩
  intro d J L R hL hd hr h hk x y w hx hy he hf hw
  have ht := Ready.top h hk he hf w
  let U := R+portLimit R
  have h₁ : L ≤ U := hr.trans (Nat.le_add_right ..)
  have h₂ : portLimit R ≤ U := Nat.le_add_left ..
  obtain ⟨hl,hv,_⟩ := h
  have h₃ : Data (replaced J x y w) U := ⟨hl.trans h₁,fun _ m _ => (hv _ m _).trans h₁,
    hw,hx.mono h₂,hy.mono h₂⟩
  obtain ⟨v,hw,hm⟩ := ha _ U (k+1) (hL.trans_le h₁) (hd.trans h₁) h₃ ht
  rw [show baseIndex k (k+1-1) = 2 by unfold baseIndex;omega] at hm
  exact ⟨v,hw,hm.trans (hb R)⟩

end VASS.Ordinary.Raw.Chain
