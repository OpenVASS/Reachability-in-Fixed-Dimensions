import Proofs.Upper.TrackRows.Charge

namespace VASS.Ordinary.Travel.Pricing

open Linear Finset Matrix Span
open scoped Classical

variable {s r u v : Span} {t a j n h : ℕ} {d L B D E M R p : ℕ}
    {I J K O : Type} {X Y : Track d I J K O} {A : Data} {G H : Layout O}
    {U V P : Finset O} {i k : O} {b δ θ ρ : ℝ} {z q : ℕ → O → ℝ}
    {S : Shorten.Setup} {F : ℕ → K → Frame I}
    {y : Layout.Key s O → ℝ}

open Track

variable [Fintype I] [Fintype K] [Fintype O]

omit [Fintype K] in
theorem Runs.supported (hx : Runs X G s U A b) (ht : t ∈ s.times) (a : K) :
    Supported ((X t).copy a) U :=
  ⟨(hx.valid _ ht).copy a,fun i hi => (hx.live _ ht i hi).2.2 a⟩

omit [Fintype K] in
theorem Runs.packed (hx : Runs X G s U A b)
    (he : G.fixed s U (fun t => (X t).price)) :
    ∃ y, ∀ a : Slots s K, Agree (X.terms s a) (X.frames s a) (X.columns G s a) y := by
  obtain ⟨y,hy⟩ := he.pack
  refine ⟨y,fun a => Layout.agree_put.mpr ?_⟩
  exact ((hx.valid _ a.1.property).prices a.2).supported
    (hx.supported a.1.property a.2).outside (fun i hi => (hy _ a.1.property i hi).symm)

omit [Fintype K] in
theorem repack {W : Slots s K → Frame I}
    (hw : ∀ a, Shrink (X.terms s a) (X.frames s a) (W a) B L θ)
    (hy : ∀ a, Agree (X.terms s a) (W a) (X.columns G s a) y)
    (hb : ∀ i, |y i| ≤ δ) : Refinement X s (rebuild W) (G.unpack s y) L δ where
  valid t ht a := by simp only [rebuild,dif_pos ht]; exact (hw (⟨t,ht⟩,a)).valid
  smaller t ht a := by simp only [rebuild,dif_pos ht]; exact (hw (⟨t,ht⟩,a)).smaller
  agree t ht a := by
    simp only [rebuild,dif_pos ht]
    exact Layout.agree_put.mp (hy (⟨t,ht⟩,a))
  bound _ _ i := hb _

theorem track_rows : TrackRows := by
  classical
  intro d I J K O iI iJ iK iO X G s U A S D θ b hx hn he hl hb hθ
  let c := fun a : Slots s K => G.path s U a.1.val
  have hc : Tree.Shape A.width c A.width ∅ univ :=
    hn.shape _ (fun a : Slots s K => a.1.val) _ hx.card (fun a _ => a.1.property)
  obtain ⟨y,hy⟩ := hx.packed he
  obtain ⟨W,q,hw,hq,hb',hest⟩ :=
    constant_price S (X.terms s) (X.frames s) c (X.columns G s) y (X.weights s)
      θ b A.width A.entry A.space A.precision A.size D A.power hl.2 hc
      (fun a => (hx.valid _ a.1.property).count a.2) hb hθ
      (fun a => Layout.put_supported (hx.supported a.1.property a.2) G s a.1.val)
      (fun a => (hx.valid _ a.1.property).spaces _) hy (fun a => (hx.valid _ a.1.property).ready _)
      (fun a => ((hx.valid _ a.1.property).counters a.2).trans_eq hl.1.symm)
      (fun a => (hx.valid _ a.1.property).size _)
  refine ⟨rebuild W,G.unpack s q,G.fixed_unpack s q U,repack hw hq hb',?_⟩
  rw [sum_costs,sum_deviation] at hest
  exact hest.trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (Track.bill_le hx.toFollows _)
      (mul_nonneg (Nat.cast_nonneg _) (hb.trans hθ)))) (by norm_num))

end VASS.Ordinary.Travel.Pricing
