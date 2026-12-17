import Proofs.Upper.RenewalPrice.Tests

/-! A common upper bound for the number of fragments, shares
and all costs used before the first trial. The variation ratio
is chosen after the support cost. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain
open Outer hiding price
open Outer.RankSelection Outer.Alphabet Greedy Bounds

namespace RR

variable {I : Type} {F : Family I} {D P K X : I → ℕ}

def family (X : I → ℕ) : Family I where
  bound b i := price b (X i)
  grow b i := by
    apply (F_index (by decide : 2 ≤ 3) _).trans
    unfold RankSelection.price selectionCost
    rw [Nat.mul_one,Nat.mul_one,Function.iterate_succ_apply']
    exact F_mono 3 (iterate_nat_mono (F_mono 3) _ (by omega))

theorem start (X : I → ℕ) : Within (family X) X :=
  ⟨0,fun i => price.base 0 (X i)⟩

theorem nested {Y : I → ℕ} (hy : Within (family X) Y) (e : ℕ) :
    Within (family X) (fun i => price e (Y i)) := by
  obtain ⟨b,hb⟩ := hy
  exact ⟨b+e+1,fun i => price.nested le_rfl (hb i)⟩

structure Input where
  d : ℕ
  P : ℕ
  L : ℕ
  width : ℕ
  k : ℕ
  dim : d ≤ L
  visits : P ≤ L
  older : width ≤ L+1
  tests : k ≤ d

def ratio (t w L : ℕ) := (price t L+2)*(price w L+1)

def cost (k g : ℕ) (p : Input) :=
  elementary g (p.d+supportSize p.d (p.L+1)+p.P+p.width+price k p.L)

def bands (k g u t w : ℕ) (p : Input) :=
  elementary u (p.d+cost k g p+ratio t w p.L)

noncomputable def size (k g u t w : ℕ) (p : Input) :=
  let C := cost k g p
  let W := bands k g u t w p
  (p.L+1)*(p.L+1) + supportSize p.d (p.L+1) + C + W + (p.L+1)*(2*W+1) +
    allUnits p.d p.P p.k + Fintype.card (Kind p.d p.P)

theorem size_bound (k g u t w : ℕ) :
    Within (family Input.L) (size k g u t w) := by
  have hl := start Input.L
  have hd : Within (family Input.L) Input.d := hl.lower Input.dim
  have hp : Within (family Input.L) Input.P := hl.lower Input.visits
  have hh := hl.add (.const 1)
  have hz : Within (family Input.L) Input.width := hh.lower Input.older
  have hk : Within (family Input.L) Input.k := hd.lower Input.tests
  have hs : Within (family Input.L) (fun p => supportSize p.d (p.L+1)) :=
    (((Within.const 2).mul hd).add (.const 4)).mul (hh.add (.const 1))
  have hc : Within (family Input.L) (cost k g) :=
    ((((hd.add hs).add hp).add hz).add (nested hl k)).elementary g
  have hr := ((nested hl t).add (.const 2)).mul ((nested hl w).add (.const 1))
  have hb : Within (family Input.L) (bands k g u t w) :=
    ((hd.add hc).add hr).elementary u
  have h₁ := (((hh.mul hh).add hs).add hc).add hb
  have h₂ := h₁.add (hh.mul (((Within.const 2).mul hb).add (.const 1)))
  exact (h₂.add (allocations hd hp hk)).add (kinds hd hp)

theorem later (k g u t w z : ℕ) :
    ∃ h, ∀ (p : Input) (x : ℕ),
      let J := size k g u t w p
      let N := allUnits p.d p.P p.k
      let M := price z (creditSize J + x)
      M ≤ price h (p.L+x) ∧ (donorSites J N p.L+(p.L+1))*M ≤ price h (p.L+x) := by
  let X := fun i : Input × ℕ => i.1.L+i.2
  have hx := start X
  have hl : Within (family X) (fun i => i.1.L) := hx.lower fun _ => Nat.le_add_right ..
  have hu : Within (family X) Prod.snd := hx.lower fun _ => Nat.le_add_left ..
  obtain ⟨j,hj⟩ := size_bound k g u t w
  have hJ : Within (family X) (fun i => size k g u t w i.1) :=
    ⟨j,fun i => (hj i.1).trans (price.mono le_rfl (Nat.le_add_right ..))⟩
  have hN : Within (family X) (fun i => allUnits i.1.d i.1.P i.1.k) := by
    apply hJ.lower
    intro i
    unfold size
    exact (Nat.le_add_left ..).trans (Nat.le_add_right ..)
  have hC := ((Within.const 2).mul (hJ.add (.const 1))).pow (.const 7)
  have hM := nested (hC.add hu) z
  have hF := (((hN.add (.const 1)).mul (hJ.add (.const 1))).add (hl.add (.const 1))).add
    (hl.add (.const 1))
  obtain ⟨h,hh⟩ := hM.pair (hF.mul hM)
  exact ⟨h,fun p x => hh (p,x)⟩

end RR
end VASS.Ordinary.Raw.Terminal.Redemption.Plain
