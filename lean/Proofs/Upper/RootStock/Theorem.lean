import Proofs.Upper.RootStock.Pairing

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

theorem stock_nonneg (h : 0 ≤ w) (P : Finset O) : 0 ≤ stock P w :=
  sum_nonneg fun _ _ => h _

theorem stock_le_pairing (h : 0 ≤ w) (hc : ∀ i ∈ P, 1 ≤ y i) :
    stock P w ≤ pairing P y w :=
  sum_le_sum fun i hi => le_mul_of_one_le_left (h i) (hc i hi)

theorem pairing_le_stock (h : 0 ≤ w) (hc : ∀ i ∈ P, y i ≤ c) :
    pairing P y w ≤ c * stock P w := by
  rw [stock,mul_sum]
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hc i hi) (h i)

variable [Fintype I] [Fintype O]

theorem Close.low_site (hc : Close X G s U P t δ) (ht : t ∈ s.times)
    (hp : P ⊆ G.roots s U) (hn : ¬ PositiveShift X G s U P) :
    ∃ i ∈ P, (X t).price i ≤ δ := by
  obtain ⟨z,hz,he⟩ := hc
  by_contra! h
  have hm (i) (hi : i ∈ P) : 0 < z s.lo i := by
    rw [hz.1.root (hp hi) (mem_good ht).lo_mem ht]
    linarith only [h _ hi,(abs_le.mp (he i hi)).2]
  apply hn
  by_cases hp' : P.Nonempty
  · obtain ⟨i,hi,hmin⟩ := P.exists_min_image (z s.lo) hp'
    refine ⟨_,hz.smul (z s.lo i)⁻¹,?_⟩
    intro j hj
    simp only [Pi.smul_apply,smul_eq_mul,inv_mul_eq_div]
    exact (one_le_div (hm i hi)).mpr (hmin j hj)
  exact ⟨z,hz,fun i hi => False.elim (hp' ⟨i,hi⟩)⟩

variable [Fintype K] [DecidableEq O]

theorem Runs.root_pairing_sub (hx : Runs X G s U A b) (hp : P ⊆ G.roots s U)
    (hz : Admissible X G s U z) (hb : ∀ t ∈ s.times, ∀ i, |z t i| ≤ A.extension)
    (he : ∀ i ∈ P, z s.lo i = y i) (hr : r.inside s) (hg : r.good) :
    |pairing P y (X r.last).output - pairing P y (X r.lo).input| ≤
      A.comparison * X.bill G r (U \ P) A.precision :=
  (hx.sub hr hg).root_pairing (hp.trans (Layout.roots_inside hr)) (hz.sub hr)
    (fun _ ht => hb _ (hr.times ht))
    (fun i hi => (hz.1.root (hp hi) (hr.times hg.lo_mem) hx.good.lo_mem).trans (he i hi)) _

theorem root_stock : RootStock := by
  intro d I J K O _ _ _ _ X G s U P A b hx hn hp
  have hu := hp.trans (G.roots_sub s U)
  constructor
  · intro y hy hm r hr hg
    obtain ⟨z,hz,he,hb⟩ := hx.extension_eq hn hx.good.lo_mem hu hy hm
    exact hx.root_pairing_sub hp hz hb he hr hg
  intro h r hr hg
  obtain ⟨z,hz,he,hb⟩ := h.bounded hx hn hu
  have hc (i) (_ : i ∈ P) : z s.lo i ≤ (A.comparison:ℝ) :=
    (le_abs_self _).trans ((hb _ hx.good.lo_mem i).trans (Nat.cast_le.mpr A.extension_le))
  have h' := hx.root_pairing_sub hp hz hb (y:=z s.lo) (fun _ _ => rfl) hr hg
  have hl := (hx.valid _ (hr.times hg.lo_mem)).left
  have hh := (hx.valid _ (hr.times hg.last_mem)).right
  unfold Track.finish Track.start
  constructor
  · linarith only [(abs_le.mp h').2,stock_le_pairing hh he,pairing_le_stock hl hc]
  · linarith only [(abs_le.mp h').1,stock_le_pairing hl he,pairing_le_stock hh hc]

end VASS.Ordinary.Travel.Pricing
