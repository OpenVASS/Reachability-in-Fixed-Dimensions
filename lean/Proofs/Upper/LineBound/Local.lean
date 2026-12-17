import Statements.Compact
import Proofs.Upper.Variation.Fixed
import Proofs.Upper.PortJoin.Model

namespace VASS.Ordinary.Raw

open Chain Rounding Journey
variable {d L M N B D E F K T X R H p q r b n : ℕ} {J U : Journey d}
    {G W w u v c f g : List (Arc d)} {i j k l : Fin d} {π : Raw.Price d}
    {x y z a : Config d} {σ : ℤ}

theorem Compact.realizes (h : Compact J.graph J.start J.finish N R) :
    ∃ A : Model d, A.Realizes J N R := h

theorem Compact.from_model {A : Model d} (h : A.Realizes J N R) :
    Compact J.graph J.start J.finish N R := ⟨A,h⟩

theorem Compact.enlarge (h : Compact G x y N R) (hn : N ≤ M) : Compact G x y M R := by
  obtain ⟨A,hA⟩ := h
  exact ⟨A,hA.enlarge hn⟩

theorem Compact.join (h : Compact G x y N R) (h' : Compact G y z M R) :
    Compact G x z (N+M) R := by
  classical
  obtain ⟨A,hA⟩ := h
  obtain ⟨C,hC⟩ := h'
  exact ⟨_,hA.join hC⟩

theorem Compact.lift (h : Compact U.graph U.start U.finish N R)
    (hx : U.start.stock = J.start.stock) (hy : U.finish.stock = J.finish.stock)
    (he : ∀ a b k, Connects U a b k → Connects J a b k) :
    Compact J.graph J.start J.finish N R := by
  obtain ⟨A,hA,h'⟩ := h
  refine ⟨A,?_,?_⟩
  · change A.Local J.start.stock J.finish.stock N R
    rw [← hx,← hy];exact hA
  intro v hv hv'
  obtain ⟨w,hw⟩ := h' v hv hv'
  obtain ⟨u,hu,_⟩ := he _ _ w.length ⟨w,hw,le_rfl⟩
  exact ⟨_,hu⟩

theorem Compact.reduce (h : Compact U.graph U.start U.finish N R) (hr : Reduced J U L B) :
    Compact J.graph J.start J.finish N R :=
  h.lift hr.start hr.finish hr.project

theorem Compact.mono (h : Compact G x y N R) (hs : G ⊆ W) :
    Compact W x y N R := by
  obtain ⟨A,hA,h'⟩ := h
  refine ⟨A,hA,?_⟩
  intro v hv hv'
  obtain ⟨u,hu⟩ := h' v hv hv'
  exact ⟨_,hu.mono hs⟩

theorem Compact.word (hw : Run G x w y) (hd : d ≤ N) (hN : 0 < N)
    (hv : BoundUpdates G L) (hl : w.length*L ≤ 2^(R+N)) : Compact G x y N R := by
  apply Reward.Range.fixed_model ⟨G,w,x,y⟩ N R hN hd hw
  change Reward.Variation w _
  rintro u v rfl i
  obtain ⟨_,hu,_⟩ := hw.cut
  exact (effect_bound hu.walk.subset i _ (fun _ h => hv _ h i)).trans
    ((Nat.mul_le_mul_right L (by rw [List.length_append];omega)).trans hl)

end VASS.Ordinary.Raw
