import Proofs.Upper.FormalShare.Fees
import Proofs.Upper.SharedVisit.Theorem

/-! The formal destination is the unrestricted physical cone.
The alphabet of width one already contains the signed units in
every physical dimension. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain

variable {d P L M U a b n h i j k l N z e c B r : ℕ} {G K : List (Arc d)} {A C : Chunk d}
    {H V : Space d} {D T R S W : Finset (Fin d)} {I : Letter d P} {Z : Reservation d}
    {x y : Stock d} {p q t m u v f g s w p' q' u' v' m' : List (Stock d)}
    {α β δ ε σ : ℝ} {cs ds : List (Visit d P)} {F : Visit d P}

theorem univ_letter (x : Stock d) : Letter.admits (L := 1) Finset.univ x := by
  have hk : 1 ≤ columnBound d 1 := by
    unfold columnBound blockSize chunkSize Linear.box
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  let u : Fin d → Fin d → ℤ :=
    fun i j => if j = i then (if 0 ≤ x i then 1 else -1) else 0
  have hgen (i : Fin d) : Letter.generates (L := 1) Finset.univ (liftRow (u i)) := by
    let a : Fin d → Fin (2*columnBound d 1+1) :=
      fun j => ⟨(u i j + columnBound d 1).toNat,by unfold u;split_ifs <;> omega⟩
    refine ⟨a,Finset.mem_univ _,congrArg liftRow ?_⟩
    funext j
    simp only [Letter.row,a]
    unfold u
    split_ifs <;> omega
  have he : ∑ i, |x i| • liftRow (u i) = x := by
    funext j
    rcases le_or_gt 0 (x j) with h|h
    · simp [Finset.sum_apply,liftRow,u,h,abs_of_nonneg h]
    simp [Finset.sum_apply,liftRow,u,not_le.mpr h,abs_of_neg h]
  rw [←he]
  exact Conic.sum _ (fun i _ => (Conic.single (hgen i)).scale (abs_nonneg _))

theorem Exchanges.append (h : Exchanges V T f g) (h' : Exchanges V T u v) :
    Exchanges V T (f++u) (g++v) := by
  induction h with
  | nil => exact h'
  | cons h _ ih => exact .cons h ih

namespace Reservation

theorem start (G : List (Arc d)) (A : Chunk d) (V : Space d) (T : Finset (Fin d))
    (x : Stock d) (a b L : ℕ) (m : List (Stock d)) :
    (openPool T m).Ready G A V T x a b m L := by
  refine ⟨?_,fun _ _ _ v _ => univ_letter v,univ_letter _,?_⟩
  · simp [Sized,openPool]
  refine ⟨Finset.Subset.refl T,le_rfl,⟨zero_lt_one,le_rfl⟩,⟨zero_lt_one,le_rfl⟩,?_,?_⟩
  · intro U _ _ i hi
    simpa [openPool] using hi
  exact fun _ _ _ _ _ _ _ h => h

theorem Ready.immediate (hz : Z.Ready G A V T x a b m L) (hp : Preserves m t) :
    Z.Settles V T m t := by
  refine ⟨[],[],[],[],⟨hz.grant.subset,.nil,.nil,by simpa using hp⟩,
    unused_budget hz.funds,by simp,?_⟩
  simpa using mul_nonneg hz.grant.fraction.1.le hz.grant.credit

theorem Settles.account (h : Z.Settles V T m t) : Account V T m t := by
  obtain ⟨f,g,u,v,hg,_⟩ := h
  refine ⟨f++u,g++v,?_,hg.balance⟩
  exact Exchanges.append (hg.free.lift (fun _ _ _ _ he i hi => he i (hg.subset hi))) hg.limited

end Reservation

theorem formal_share : FormalShare := by
  intro d G A V T x a b L m B
  have h : B.Ready G A V T x a b m L := Reservation.start ..
  exact ⟨h,fun hs _ => ⟨fun ht => ht.account.cancel hs,h.immediate⟩⟩

end VASS.Ordinary.Raw.Terminal.Redemption
