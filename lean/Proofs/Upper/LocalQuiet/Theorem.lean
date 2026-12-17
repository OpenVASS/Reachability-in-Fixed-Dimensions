import Proofs.Upper.LocalQuiet.Range

/-! Meeting the letters with the outside cone increases the
entering bound by an elementary amount. The height chosen in
the failed test still affects only the later allowance. -/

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

theorem enlarge_word (g : ℕ) :
    ∃ g', ∀ f, ∃ f', ∀ r c, RestrictedAt r c f g → WordAt r c f' g' := by
  obtain ⟨u,hu⟩ := meet_word
  have e := elementary_start (id : ℕ → ℕ)
  obtain ⟨v,hv⟩ := (e.add ((((e.add e).add e).add (.const 1)).elementary u)).add e
  refine ⟨v+g+1,fun f => ⟨v+f+1,?_⟩⟩
  intro r c hw d D L a b P G A H Z T x cs R sc hD V hd hab hcs hpool hn hp hz hR
  obtain ⟨M,hM,ds,hds,hdp,hdc,heq,hmove⟩ := hu G A Z cs hcs hpool hz.cover
  let X := L+M
  have hL : L ≤ X := Nat.le_add_right ..
  have h' : Entry G A H Z M (D+M) X a b := by
    refine ⟨hD.dim.trans (Nat.le_add_right ..),Nat.le_add_left ..,
      hD.width.trans (Nat.succ_le_succ (Nat.le_add_right ..)),Nat.add_le_add_right hD.size M,
      fun _ he j => (hD.updates _ he j).trans (Nat.le_add_right ..),
      hD.small.mono (Nat.le_add_right ..),hD.graphs.mono (Nat.le_add_right ..)⟩
  have hh (i j : ℕ) (hi : D ≤ i) : i+M+j ≤ price v (i+j) := by
    have hd := hD.dim
    have hp := hD.visits
    have hw := hD.width
    have h₁ : d+P+Z.width ≤ i+j+(i+j)+(i+j)+1 := by omega
    exact (Nat.add_le_add (Nat.add_le_add (Nat.le_add_right ..) (hM.trans (elementary_mono _ h₁)))
      (Nat.le_add_left ..)).trans ((hv _).trans (price.pad le_rfl le_rfl))
  rw [←hmove] at hp hz ⊢
  have hlen : ds.length ≤ X+1 := by rw [heq];exact hn.trans (Nat.succ_le_succ hL)
  have ht : price g (D+M) ≤ price (v+g+1) D := price.nested le_rfl (hh D 0 le_rfl)
  have he (i) : price f (X+i) ≤ price (v+f+1) (L+i) := price.nested le_rfl (hh L i hD.size)
  exact (hw G A H Z T x ds R (scene_mono sc hL) h' hd hab hds hdp hdc hlen hp
    (hz.mono hL) hR).relax ht he (fun _ => Nat.mul_le_mul_left _ (he _))

theorem from_quiet : FromQuiet := by
  intro h s
  obtain ⟨g,hg⟩ := h s
  obtain ⟨z,w,hz⟩ := restrict_step g
  obtain ⟨t,ht⟩ := enlarge_word z
  refine ⟨t,?_⟩
  intro e u
  obtain ⟨f,c₀,hf⟩ := hg e w u
  obtain ⟨f',hf'⟩ := hz e f
  obtain ⟨f'',hf''⟩ := ht f'
  refine ⟨f'',c₀,?_⟩
  intro r c hr hc ih hw d D L a b P G
  exact hf'' r c (hf' r c hr ih.2 (hf r c hr hc ih hw)) G

end VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR

namespace VASS.Ordinary

theorem even_from_local_quiet : EvenFromLocalQuiet :=
  fun h => even_from_local_word (Raw.Terminal.Redemption.Plain.HR.from_quiet h)

end VASS.Ordinary
