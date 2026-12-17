import Statements.InternalReturn
import Proofs.Upper.PieceChoices.Theorem
import Proofs.Upper.DonorClose.Theorem

/-! Execute the suffix with one site per visit. The total of
the prefix is still correct on all active tests by the outside
receipt. Thus the internal debts can be moved by the stock ledger. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain
open Outer hiding price
open Outer.RankSelection Outer.Alphabet Greedy Bounds
open Greedy.Marks hiding price

variable {d P n a b c e h i j k l r L M X N : ℕ} {G : List (Arc d)}
    {A : Chunk d} {V H : Space d} {Z : Reservation d} {T R S : Finset (Fin d)}
    {x y z : Stock d} {p q m : List (Stock d)} {F E : Visit d P}
    {cs ds fs : List (Visit d P)} {α β γ δ ε ρ σ : ℝ}
    {B : Thresholds} {C W : ℕ} {U₀ H₀ : ℝ} {i₀ : Fin d}
    {D : ℕ} {Ω Ω' : Finset (Mark d P)} {τ : Kind d P} {Λ : Finset (GapLabel d P)}
    {u v w t : List (View d P)} {Y Y' : View d P}
    {gs hs : List (List (View d P))} {tag : View d P → Finset (Kind d P)}
variable {kinds : Finset (Kind d P)} {funds : List (Sponsor d P)} {debt : Sponsor d P}
variable {k' n' h' M' c' o J : ℕ} {μ ν R₀ : ℕ → ℕ}
open Reservation (units units_le units_nonneg units_add units_bound scene_mono)
variable {g f s K : ℕ} {U : ℝ} {us es vs : List (View d P)}
variable {i' b' : ℕ} {us' : List (View d P)}
variable {t₀ : ℕ} {Z' : Reservation d}
variable {K₀ v₀ i₁ i₂ m₀ n₀ j₀ : ℕ} {U₁ : ℝ} {I : Letter d P}
    {Γ : Finset (Letter d P)} {m₁ m₂ u₁ v₁ : List (Stock d)}
variable {t₁ s₀ s₁ u₀ : ℕ} {G' K' : List (Arc d)} {A' : Chunk d}

theorem internal_return : InternalReturn := by
  intro d P a b l c j k L h G A Z V T x cs us ds F p hl hv ht hfind hc hp hL hcap hs
  obtain ⟨v,hv',he⟩ := PayAt.original hv T zero_le_one
  have he' : Preserves (moves (F::ds)) v := by simpa [scaled] using he
  apply (NestedWindows.relax hs Reservation.service_stable le_rfl
    (Nat.le_add_right _ (F::ds).length) le_rfl le_rfl).map
  rintro M H hm hh ⟨w,hw,hn,hz,hq⟩
  have ht' : AllRaised G A H F.last := fun _ hi => (ht _ hi).lower hh
  obtain ⟨t,ha,hb,hpaid⟩ := close_returns hc (hz.right he') hfind hp hq
    (fun _ hi => (hz.account.on_tests hi).1) hv'
  obtain ⟨ys,hy,hy'⟩ := visit_pools G A _ _ _ _ hv ht' t ha
  refine ⟨w++ys,(hw.sub le_rfl hl).append (hy.relax (hcap.trans hm) le_rfl),?_,?_⟩
  · rw [List.length_append,← List.length_map (as := ys) (f := Site.move),hy',
      ← List.Forall₂.length_eq ha,Nat.add_mul]
    exact Nat.add_le_add hn (Nat.le_mul_of_pos_right _ (Nat.pow_pos (hL.trans hm)))
  rw [List.map_append,hy']
  exact ⟨hb,hpaid⟩

end VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR
