import Statements.RootRemoval
import Proofs.Upper.TrackTransform.Theorem

namespace VASS.Ordinary.Travel.Pricing

open Linear Finset Matrix Span
open scoped Classical

variable {s r u v : Span} {t a j n h : ℕ} {d L B D E M R p : ℕ}
    {I J K O : Type} {X Y : Track d I J K O} {A : Data} {G H : Layout O}
    {U V P : Finset O} {i k : O} {b δ θ ρ : ℝ} {z q : ℕ → O → ℝ}
    {S : Shorten.Setup} {F : ℕ → K → Frame I}
    {W : Finset O}
    {y w : O → ℝ} {m : ℕ}
    {l u' : O → ℝ} {c : ℝ}
    {R₀ : ℕ → Finset O} {T : ℝ}

theorem Follows.root_le (hx : Follows X G s U) (hi : i ∈ G.roots s U)
    (ha : a ∈ s.times) (ht : t ∈ s.times) (he : a ≤ t) :
    (X a).price i ≤ (X t).price i := by
  obtain ⟨hu,hw⟩ := Layout.mem_roots.mp hi
  exact (hx.rising _ hu).le ha ht (hw.eq ha ht) he

theorem Layout.fixed.plus (hz : G.fixed s U z) (hq : G.fixed s U q) : G.fixed s U (z+q) := by
  intro i hi t ht he
  simp only [Pi.add_apply,hz i hi t ht he,hq i hi t ht he]

theorem Layout.fixed.calm (hz : G.fixed s U (fun a => (X a).price)) :
    G.calm s U X.rate 0 := by
  intro i hi t ht a ha he
  exact sub_nonpos.mpr (hz.eq hi ht ha he).le

theorem Span.good.parts_single {g : ℕ → Prop} (hs : s.good) (hw : s.whole g) :
    s.parts g = {s} := by
  have h : s.block g s := ⟨hs,inside.refl _,hw,.inl rfl,.inl rfl⟩
  ext r
  rw [mem_parts,mem_singleton]
  exact ⟨fun hr => h.unique hr (hr.2.1.times hr.1.lo_mem) hr.1.lo_mem,fun e => e.symm ▸ h⟩

theorem Layout.sum_roots (hs : s.good) (hp : P ⊆ G.roots s U) :
    G.sum s P = ∑ i ∈ P, G.peak i s.lo :=
  sum_congr rfl fun _ hi => hs.fee_one (mem_roots.mp (hp hi)).2 _

variable [Fintype I] [Fintype O]

theorem Close.sub (hc : Close X G s U P t δ) (hr : r.inside s) : Close X G r U P t δ := by
  obtain ⟨z,hz,he⟩ := hc
  exact ⟨z,hz.sub hr,he⟩

theorem Runs.first (hx : Runs X G s U A b) (hp : P ⊆ G.roots s U) :
    X.start s P ≤ G.sum s P := by
  rw [Layout.sum_roots hx.good hp]
  exact sum_le_sum fun i hi => hx.left i (Layout.mem_roots.mp (hp hi)).1 _ hx.good.lo_mem

theorem Runs.last (hx : Runs X G s U A b) (hp : P ⊆ G.roots s U) :
    X.finish s P ≤ G.sum s P := by
  rw [Layout.sum_roots hx.good hp]
  apply sum_le_sum
  intro i hi
  obtain ⟨hu,hw⟩ := Layout.mem_roots.mp (hp hi)
  exact (hx.right i hu _ hx.good.last_mem).trans_eq
    ((hx.regular.steady i hu).eq hw hx.good.last_mem hx.good.lo_mem)

theorem Close.centre (hp : P ⊆ G.roots s U) (ht : t ∈ s.times)
    (hc : G.calm s P X.rate δ) (he : Close X G s U P t ρ) :
    ∃ z, Admissible X G s U z ∧ (∀ i ∈ P, |(X.shift z t).price i| ≤ ρ) ∧
      ∀ a ∈ s.times, ∀ i ∈ P, |(X.shift z a).price i| ≤ δ + ρ := by
  obtain ⟨z,hz,hq⟩ := he
  refine ⟨-z,hz.neg,fun i hi => hq i hi,?_⟩
  intro a ha i hi
  have h := (hc i hi).abs ha ht ((Layout.mem_roots.mp (hp hi)).2.eq ha ht)
  change |X.rate i a - z a i| ≤ _
  rw [hz.1.root (hp hi) ha ht]
  exact (abs_sub_le _ (X.rate i t) _).trans (add_le_add h (hq i hi))

end VASS.Ordinary.Travel.Pricing
