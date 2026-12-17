import Proofs.Upper.FreeTape.Divide
import Proofs.Upper.FreeTape.Append
import Proofs.Upper.Literal.Split

namespace VASS.Ordinary.Raw.Reward.Layers.Tape

open Journey Finset
variable {d p q k n b t L H M N X Y K : ℕ} {G E w u v c : List (Arc d)}
    {x y z : Config d} {π : Price d} {i j l : Fin d}
    {A B : Tape d} {f g : ℕ → ℕ} {a : Arc d}

theorem Sequence.more (h : Sequence G π i j p q K L x y) (he : L ≤ M) :
    Sequence G π i j p q K M x y := by
  obtain ⟨A,ha,h⟩ := h
  exact ⟨A,ha.trans he,h⟩

theorem Sequence.append (h : Sequence G π i j p q K L x y)
    (h' : Sequence G π i j p q K M y z) :
    Sequence G π i j p q K (L+M) x z := by
  obtain ⟨A,ha,h⟩ := h
  obtain ⟨B,hb,h'⟩ := h'
  exact ⟨_,Nat.add_le_add ha hb,h.append h'⟩

theorem scheme (h : Grains G π i j p q L)
    (hv : BoundUpdates G (costBound p L)) (hb : Line.dataSize (costBound p L) ≤ K)
    (hs : Scheme (unpaid π G) x y n) (hn : n ≤ L) :
    Sequence G π i j p q K n x y := by
  induction hs with
  | power hs hw => exact (divide h hs hw (by omega) hv hb).more (by omega)
  | join _ _ ih jh => exact (ih (by omega)).append (jh (by omega))

theorem split (hp : π.Proper G) (h : Grains G π i j p q L) (hL : 0 < L)
    (hv : BoundUpdates G (costBound p L)) (hb : Line.dataSize (costBound p L) ≤ K)
    (he : ∀ {x y w}, Run (unpaid π G) x w y → Flat (unpaid π G) x y L)
    (hw : Run G x w y) :
    Sequence G π i j p q K ((π.total x y+1)*(L+1)) x y := by
  have hs {x y w} (hu : Run (unpaid π G) x w y) :
      Sequence G π i j p q K L x y := by
    obtain ⟨n,hn,hm⟩ := he hu
    exact (scheme h hv hb hm hn).more hn
  suffices ∀ t, ∀ {x y w}, Run G x w y → π.total x y = t →
      Sequence G π i j p q K ((t+1)*(L+1)) x y from this _ hw rfl
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro x y w hu ht
    rcases hp.first hu with hw|⟨u,a,v,z,r,rfl,hw,ha,hf,hw',hr⟩
    · exact (hs hw).more (by rw [Nat.succ_mul];omega)
    rw [ht] at hr
    have h₁ := ih _ hr hw' rfl
    have h₂ := fixed_path π i j p q (.single ha hf) hv hb
      (by rw [List.length_singleton,costBound];omega)
    apply (((hs hw).append h₂).append h₁).more
    have := Nat.mul_le_mul_right (L+1) (show π.total r y+1 ≤ t from hr)
    rw [Nat.succ_mul t]
    omega

end VASS.Ordinary.Raw.Reward.Layers.Tape
