import Proofs.Upper.StockService.Eases
import Proofs.Upper.StockService.Line
import Proofs.Upper.OuterLetters.Geometry

/-! When at most two tests are imposed, every proper subset has rank at most
one. Floor and variation estimates then suffice for selection at a fixed threshold. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping

variable {d L M N h F P B U k a b c i j p q : ℕ} {J T D W : Finset (Fin d)} {H : Space d}
  {G : List (Arc d)} {C : Chunk d} {u v m : List (Stock d)} {x y : Stock d}

theorem eased_lines {n : ℕ} (hl : G.length ≤ L) (hv : BoundUpdates G L)
    (ho : OfferedList G C a b m) (hp : Ledger.Paid T x m) (hm : ∀ z ∈ m, z ∈ H)
    (hs : ∃ z ∈ H, Available T z) (hr : ∀ D, D ⊂ T → rankOn H D ≤ 1)
    (he : Ledger.Eases T x m n) : Service G C T x a b L h (n*(4*d+2)) m := by
  obtain ⟨z,hz,ht⟩ := hs
  have req : Scales.Request d 0 (Scan.width d (n*0+0)) (n*0)
      (fun _ _ => Service G C T x a b L h (n*(4*d+2)) m) := by
    refine serve_eases (A := fun _ => L) (R := fun _ => h) (B := fun _ => 4*d+2)
      ho hp he monotone_const monotone_const monotone_const ?_
    intro i j D y u _ _ _ hd _ hu hu' _ hy
    have hD : Available D z := ⟨ht.1,fun k hk => ht.2 k (hd.1 hk)⟩
    have h₀ := line_service (h := h) hl hv hu' hy (fun _ h => hm _ (hu h)) (hr D hd) ⟨z,hz,hD⟩
    exact Scales.fixed h₀ (fun _ _ ht => ht)
  obtain ⟨_,_,_,h⟩ := req 0 _ 0 le_rfl le_rfl (by simp)
  exact h

theorem pair_service {A : ℝ} {n : ℕ} (hl : G.length ≤ L) (hv : BoundUpdates G L)
    (ho : OfferedList G C a b m) (hp : Ledger.Paid T x m) (hm : ∀ z ∈ m, z ∈ H)
    (hs : ∃ z ∈ H, Available T z) (ht : T.Nonempty) (hc : T.card ≤ 2)
    (ha : 0 ≤ A) (hf : Ledger.Floor T x m A) (hn : Ledger.travel T m ≤ n*A) :
    Service G C T x a b L h ((2*T.card*n+1)*(4*d+2)) m := by
  obtain ⟨l,h₁,h₂⟩ := Ledger.omit_tests.1 T x m A n ht ha hp hf hn
  have hr : ∀ D, D ⊂ T → rankOn H D ≤ 1 := by
    intro D hd
    have hh := Finset.card_lt_card hd
    exact (full_on_support (projected_support H D)).1.trans (by omega)
  exact (eased_lines (h := h) hl hv ho hp hm hs hr h₂).relax le_rfl le_rfl
    (Nat.mul_le_mul_right _ h₁)

end VASS.Ordinary.Raw.Terminal.Outer
