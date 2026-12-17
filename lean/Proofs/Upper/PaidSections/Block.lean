import Proofs.Upper.PaidSections.Account
import Proofs.Upper.MiddlePayment.Large

/-! The final suffix is a single assigned word following the retained
visits. The projected change is optional when it vanishes on T. -/

namespace VASS.Ordinary.Raw.Terminal.Retain

open Travel Linear Linear.Ordered Linear.Ledger Linear.Selection

variable {d P n K E B a b j k l : ℕ} {G : List (Arc d)} {A : Chunk d}
    {T R D : Finset (Fin d)} {x y z : Stock d} {p q r t f g w m u : List (Stock d)}
    {C : Visit d P} {cs ds es fs us vs : List (Visit d P)} {α s : ℝ}
    {Ω : Finset (Letter d P)}


variable {m₁ m₂ : List (Stock d)}

theorem Sections.block (hs : Sections G A R D n K E a b x s cs us es fs f g p q r)
    (hv : Visits G A k l vs) (hf : FreeOrder (T \ R) x (moves fs))
    (ht : Assigned Visit.letter Letter.generates vs t)
    (hm : Ledger.Middle Visit.letter Letter.generates T us es (cushion x r.sum)
      (x+(moves (cs++us++es)).sum) (moves fs) f g p q w (pooled vs) t m₁ m₂)
    (hadj : ∀ u z, Preserves [r.sum] u → Together (m₁++m₂) u z →
      Ledger.Paid T x (moves fs++z++t) ∧ Preserves
        (moves fs++f++g++p++q++[r.sum]++pooled vs) (moves fs++z++t)) :
    PaidBlock G A T R D a b x cs us es vs fs (m₁++m₂) t r := by
  refine ⟨hs.visits,hs.aligned,hs.paid.first.first,hf,hm.supply.append hm.payment,
    ht,hs.large,hs.silent,hs.zero,hs.pooled_account hv ?_,?_,?_,?_⟩
  · rw [← List.append_assoc (moves fs) m₁ m₂]
    exact hm.account
  · intro hz
    rw [← List.append_assoc (moves fs) m₁ m₂]
    apply hm.finish x (fun _ _ => min_le_left ..)
    intro i hi
    rw [hs.entrance,Pi.add_apply,hz i hi,add_zero]
  · intro u z hu hpay hz
    obtain ⟨hpaid,hpres⟩ := hm.overlay hpay hz (by
      intro i hi
      rw [List.sum_append,hu.1,← add_assoc,hs.entrance])
    refine ⟨hpaid,?_⟩
    rw [moves_append (cs++us++es)]
    exact (hs.account.append hv.coarsens.1.preserves).trans
      ((((Preserves.refl _).append hu).append (Preserves.refl _)).trans hpres)
  intro u z hu hz
  obtain ⟨hpaid,hpres⟩ := hadj u z hu hz
  exact ⟨hpaid,hs.adjust_account hv hpres⟩

theorem suffix_peak {i : Fin d} {L : ℝ}
    (h : ∃ ys, ys <+: vs ∧ L ≤ α * (x+(moves ys).sum) i) :
    ∃ u, u <+: pooled vs ∧ L ≤ α * (x i + u.sum i) := by
  obtain ⟨ys,⟨zs,rfl⟩,hh⟩ := h
  refine ⟨pooled ys,⟨pooled zs,(List.map_append ..).symm⟩,?_⟩
  have he : (pooled ys).sum = (moves ys).sum := by
    clear hh
    induction ys with
    | nil => rfl
    | cons C ys ih =>
      rw [moves_cons,List.sum_append,← ih]
      rfl
  rw [he]
  exact hh

end VASS.Ordinary.Raw.Terminal.Retain
