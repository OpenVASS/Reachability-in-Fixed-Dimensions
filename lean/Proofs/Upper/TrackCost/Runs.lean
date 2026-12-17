import Statements.TrackCost
import Proofs.Upper.SiteForest.Theorem
import Proofs.Upper.SiteVariation.Theorem
import Proofs.Upper.MovingPrices.Theorem

namespace VASS.Ordinary.Travel.Pricing

open Linear Finset Matrix Span
open scoped Classical

variable {s r u v : Span} {t a j n h : ℕ} {d L B D E M R p : ℕ}
    {I J K O : Type} {X Y : Track d I J K O} {A : Data} {G H : Layout O}
    {U V P : Finset O} {i k : O} {b δ θ ρ : ℝ} {z q : ℕ → O → ℝ}

theorem Follows.sub (h : Follows X G s U) (hr : r.inside s) : Follows X G r U :=
  ⟨h.regular.sub hr Subset.rfl,fun _ ht => h.live _ (hr.times ht),
    fun _ hi _ ht => h.joins _ hi _ (hr.links ht),
    fun _ hi _ ht => h.left _ hi _ (hr.times ht),fun _ hi _ ht => h.right _ hi _ (hr.times ht)⟩

theorem Follows.refines (h : Follows X G s U) (hr : H.Refines G s U) (hp : H.peak = G.peak) :
    Follows X H s U := by
  have he (i) (hi : i ∈ U) (t) (ht : t ∈ s.links) (hv : ¬ H.cut i t) : ¬ G.cut i t :=
    fun e => hv (hr i hi t ht e)
  refine ⟨⟨?_,?_⟩,h.live,fun i hi t ht hv => h.joins i hi t ht (he i hi t ht hv),?_,?_⟩
  · rw [hp]
    exact fun i hi t ht hv => h.regular.steady i hi t ht (he i hi t ht hv)
  · rw [hp]; exact h.regular.nonneg
  · rw [hp]; exact h.left
  · rw [hp]; exact h.right

theorem Follows.rising (h : Follows X G s U) (i : O) (hi : i ∈ U) :
    s.rising (G.cut i) (X.rate i) :=
  fun _ ht hz => (h.joins _ hi _ ht hz).order

theorem Layout.fixed.moves (h : G.fixed s U z) (X : Track d I J K O) : G.moves s U X z :=
  fun _ hi _ ht hv _ => h _ hi _ ht hv

theorem Layout.fixed.eq (h : G.fixed s U z) (hi : i ∈ U)
    (ht : t ∈ s.times) (ha : a ∈ s.times) (he : label (G.cut i) t = label (G.cut i) a) :
    z t i = z a i := by
  obtain ⟨r,hr,ht'⟩ := exists_block (G.cut i) ht
  have ha' := (hr.fiber ht' ha).mpr he.symm
  exact ((h _ hi).sub hr.2.1).eq hr.2.2.1 ht' ha'

theorem Layout.fixed.sub (h : G.fixed s U z) (hr : r.inside s) (hv : V ⊆ U) :
    G.fixed r V z := fun _ hi => (h _ (hv hi)).sub hr

theorem Layout.moves.edge (hm : G.moves s U X z) (hx : Follows X G s U)
    (hi : i ∈ U) (ht : t ∈ s.links) (hc : ¬G.cut i t) :
    z t i * (X t).output i = z (t+1) i * (X (t+1)).input i := by
  have hu := hx.joins _ hi _ ht hc
  rw [← hu.matchStock]
  by_cases he : (X t).price i = (X (t+1)).price i
  · rw [hm i hi t ht hc he]
  · rw [hu.jump he,mul_zero,mul_zero]

variable [Fintype I] [Fintype O]

theorem Runs.sub (h : Runs X G s U A b) (hr : r.inside s) (hg : r.good) : Runs X G r U A b :=
  ⟨h.toFollows.sub hr,hg,h.width,fun _ ht => h.valid _ (hr.times ht)⟩

theorem Runs.refines (h : Runs X G s U A b) (hr : H.Refines G s U) (hp : H.peak = G.peak) :
    Runs X H s U A b := ⟨h.toFollows.refines hr hp,h.good,h.width,h.valid⟩

theorem Runs.weaken (h : Runs X G s U A b) (hb : b ≤ δ) : Runs X G s U A δ :=
  {h with valid := fun t ht => (h.valid t ht).weaken hb}

theorem Runs.card (h : Runs X G s U A b) : U.card < A.width :=
  (card_le_univ U).trans_lt h.width

variable [Fintype K]

theorem Runs.load_nonneg (h : Runs X G s U A b) (E : ℕ) : 0 ≤ X.load s E :=
  total_nonneg fun _ ht => Moment.load_nonneg (h.valid _ ht).count E

theorem Runs.bill_nonneg (h : Runs X G s U A b) (E : ℕ) : 0 ≤ X.bill G s U E :=
  add_nonneg (h.load_nonneg E) h.regular.sum_nonneg

theorem Runs.bill_sub (h : Runs X G s U A b) (hr : r.inside s) (hv : V ⊆ U) (E : ℕ) :
    X.bill G r V E ≤ X.bill G s U E := add_le_add
  (total_inside hr (fun _ ht => Moment.load_nonneg (h.valid _ ht).count E))
  (h.regular.sum_le hr hv)

end VASS.Ordinary.Travel.Pricing
