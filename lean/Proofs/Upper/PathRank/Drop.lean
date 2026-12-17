import Proofs.Upper.PathRank.Rows

namespace VASS.Ordinary.Travel.Pricing

open Linear Finset Matrix Span
open scoped Classical

variable {s r u v : Span} {t a j n h : ℕ} {d L B D E M R p : ℕ}
    {I J K O : Type} {X Y : Track d I J K O} {A : Data} {G H : Layout O}
    {U V P : Finset O} {i k : O} {b δ θ ρ : ℝ} {z q : ℕ → O → ℝ}
    {S : Shorten.Setup} {F : ℕ → K → Frame I}
    {W : Finset O}
    {y w : O → ℝ} {m : ℕ}

variable [Fintype I] [Fintype O]

theorem Close.mono (hc : Close X G s U P t δ) (hv : V ⊆ P) (hd : δ ≤ θ) :
    Close X G s U V t θ := by
  obtain ⟨z,hz,he⟩ := hc
  exact ⟨z,hz,fun _ hi => (he _ (hv hi)).trans hd⟩

theorem Close.of_rows (hc : Close Y H r U P t δ)
    (hp : (Y t).price = (X t).price) (he : Y.rows H r U P t ≤ X.rows G s U P t) :
    Close X G s U P t δ := by
  obtain ⟨z,hz,hb⟩ := hc
  obtain ⟨q,hq,hq'⟩ := mem_rows.mp (he (hz.mem P t))
  exact ⟨q,hq,fun i hi => by rw [hq' i hi,←hp]; exact hb i hi⟩

theorem Track.rows_mono (e : ∀ z, Admissible X G s U z → Admissible Y H r U z)
    (P : Finset O) (t : ℕ) : X.rows G s U P t ≤ Y.rows H r U P t := by
  intro y hy
  obtain ⟨z,hz,he⟩ := mem_rows.mp hy
  exact mem_rows.mpr ⟨z,e _ hz,he⟩

theorem Track.rank_le (h : X.rows G s U P t ≤ Y.rows H r U P t) :
    Y.rank H r U P t ≤ X.rank G s U P t :=
  Nat.sub_le_sub_left (Submodule.finrank_mono h) _

theorem Track.rank_lt (h : X.rows G s U P t < Y.rows H r U P t) :
    Y.rank H r U P t < X.rank G s U P t := by
  have h₁ := Submodule.finrank_lt_finrank_of_lt h
  have h₂ := Submodule.finrank_mono (show Y.rows H r U P t ≤ ⊤ from le_top)
  rw [finrank_top,Module.finrank_pi] at h₂
  unfold rank
  omega

theorem Track.Rank.mono (he : X.Rank G s U n) (hn : n ≤ m) :
    X.Rank G s U m := fun _ ht => (he _ ht).trans hn

theorem Track.Rank.sub (he : X.Rank G s U n) (hr : r.inside s) :
    X.Rank G r U n := fun t ht =>
  (rank_le (rows_mono (fun _ h => h.sub hr) U t)).trans (he _ (hr.times ht))

theorem Runs.rank (hx : Runs X G s U A b) : X.Rank G s U A.width :=
  fun _ _ => (Nat.sub_le _ _).trans hx.width.le

theorem Reduced.rank (hx : Runs X G s U A b) (hr : r.inside s) (hh : H.Refines G r U)
    (hf : Reduced X H r U A S b F) (t : ℕ) (P : Finset O)
    (hc : Close (X.refine F) H r U P t δ) :
    (X.refine F).rank H r U P t ≤ X.rank G s U P t ∧
    (¬ Close X G s U P t δ → (X.refine F).rank H r U P t < X.rank G s U P t) := by
  have hs := hx.sub hr hf.runs.good
  have he : X.rows G s U P t ≤ (X.refine F).rows H r U P t :=
    Track.rows_mono (fun _ h => ((h.sub hr).refine hs hf.smaller).refines hh) _ _
  exact ⟨Track.rank_le he,fun hn =>
    Track.rank_lt ⟨he,fun h => hn (hc.of_rows rfl h)⟩⟩

end VASS.Ordinary.Travel.Pricing
