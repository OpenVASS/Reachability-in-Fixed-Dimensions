import Proofs.Upper.CommonGap.Sites
import Proofs.Upper.TapeCode.Theorem

namespace VASS.Ordinary.Raw.Terminal

open Chain Travel
variable {I J : Type} {d n a b c e g k l u X Y H : ℕ} {f : Finset ℕ} {Y₀ : Site d}
    {P R W K S Q T B A D L V U M E t r i j : ℕ}

open Finset

theorem larger_ports {A : Model d} {J : Journey d}
    (h : A.Ports J P R (elementary c R)) (hp : P ≤ X) (hc : c ≤ a) :
    A.Ports J X R (elementary a R) :=
  ⟨h.cols.trans (Nat.mul_le_mul_left _ hp),h.rows.trans (Nat.mul_le_mul_left _ hp),
    fun j i => (h.coeff j i).trans (Gap.exp_mono hp),
    fun j => (h.rhs j).trans (Gap.exp_mono (Nat.add_le_add_left hp R)),h.start,h.finish,
    fun v he hv => by
      obtain ⟨w,hw,hl⟩ := h.restore v he hv
      exact ⟨w,hw,hl.trans (Budget.elementary_index hc R)⟩⟩

theorem common_gap : CommonGap := by
  obtain ⟨e,he⟩ := sites
  obtain ⟨u,hu⟩ := Reward.rank_three_ports
  let a := u+e
  obtain ⟨c,hc⟩ := gap_bound a
  refine ⟨a,c,?_⟩
  intro I J fi fj d F Y g L W k hl hd hi hj hg hF hY
  choose s hs ha using fun i => hu (F i) L hl hd (hF i).1 (hF i).2
  let D := degree a (L+W+k)
  let Z := g ∪ univ.biUnion s ∪ (univ.biUnion fun j => (Y j).risks)
  have hm := Budget.elementary_index (show u ≤ a by unfold a;omega) L
  have hn : Z.card ≤ D*D := union_count Y s hi hj hg (fun i => (hs i).trans hm)
    (counts a L W k hd).1 (counts a L W k hd).2
  obtain ⟨B,R,hB,hD,hR,hZ,_,h₀⟩ := Gap.choose hn
  have hp := parameters hl hD hR
  obtain ⟨T,ht,hs'⟩ := he (Nat.le_add_left e u) hd hp
  have hh := hp.enough.2.1
  refine ⟨B,R,T,hp.base,hp.power,hh,h₀.trans (hc _),
    fun n h => hZ n (mem_union_left _ (mem_union_left _ h)),ht,?_,?_⟩
  · intro i
    have hf : Avoids (s i) B R := fun n h =>
      hZ n (mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,h⟩)))
    have hw := Nat.pow_le_pow_right (show 0 < B by omega) hm
    obtain ⟨A,hA⟩ := ha i B R hB (hm.trans hp.degree) (hw.trans hh) hf
    exact ⟨A,larger_ports hA hw (Nat.le_add_right ..)⟩
  · exact fun j => hs' (Y j) (hY j) fun n h =>
      hZ n (mem_union_right _ (mem_biUnion.mpr ⟨j,mem_univ _,h⟩))

end VASS.Ordinary.Raw.Terminal
