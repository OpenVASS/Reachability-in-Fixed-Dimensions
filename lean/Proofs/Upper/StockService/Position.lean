import Proofs.Upper.StockService.Scale

/-! Select the supported coefficients in chronological order, retaining repeated
occurrences at one cut and dropping all zero coefficients. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping

variable {d L M N h F P B U k a b c i j p q : ℕ} {J T D W : Finset (Fin d)} {H : Space d}
  {G : List (Arc d)} {C : Chunk d} {u v m : List (Stock d)} {x y : Stock d}

theorem place_weights {n : ℕ} (hl : G.length ≤ L) (hv : BoundUpdates G L)
    (f : Fin n → Stock d) (w : Fin n → ℝ)
    (ho : OfferedList G C a b (List.ofFn f)) (hw : ∀ k, 0 ≤ w k)
    (hp : Ledger.Paid T x (List.ofFn (rescale f w))) :
    Service G C T x a b L h (charges w) (List.ofFn (rescale f w)) := by
  classical
  induction n generalizing x a with
  | zero =>
    rw [List.ofFn_zero] at ho ⊢
    cases ho with
    | nil hab => exact Service.nil hab (fun _ hi => hp.start hi)
  | succ n ih =>
    rw [List.ofFn_succ] at ho hp ⊢
    cases ho with
    | cons h₁ _ hz hm =>
      let u := [w 0 • f 0]
      let g : Fin n → Stock d := fun i => f i.succ
      let v : Fin n → ℝ := fun i => w i.succ
      change Ledger.Paid T x (u ++ List.ofFn (rescale g v)) at hp
      have hs := scaled_one (h := h) hl hv h₁ hz (hw 0) hp.first
      have ht := ih g v hm (fun i => hw i.succ) hp.last
      rw [charges,Fin.sum_univ_succ]
      exact hs.append ht

end VASS.Ordinary.Raw.Terminal.Outer
