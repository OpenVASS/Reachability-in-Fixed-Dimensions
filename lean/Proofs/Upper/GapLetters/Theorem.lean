import Proofs.Upper.GapLetters.Hit

/-! Find the shortest suffix containing every letter. This
uses the original letters since no new inside grants are
requested, only returns from the separate visit optimizations. -/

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
variable {w₀ : ℕ} {Γ' : Finset (Letter d P)}

theorem on_letters (h : LetterRules G A H T P D L e r c w₀ k n μ) :
    OnLetters G A H Z T D L r c w₀ k n μ Γ := by
  induction Γ using Finset.strongInductionOn with
  | _ Γ ih =>
    intro a b x cs V hD hab hv hp hc ho hl hq hz β hβ hr ht R hR
    by_cases hfull : Greedy.Full Visit.letter Γ cs
    case neg =>
      obtain ⟨Γ',hs,ho'⟩ := ho.smaller hfull
      exact (ih _ hs hD hab hv hp hc ho' hl hq hz hβ hr ht R hR).relax
        (Nat.add_le_add_right (Finset.card_lt_card hs).le _) (fun _ => le_rfl) (fun _ => le_rfl)
    have hne : cs ≠ [] := by
      intro he
      subst cs
      have := end_eq hv (.nil _)
      omega
    obtain ⟨F,hF⟩ := List.exists_mem_of_ne_nil _ hne
    obtain ⟨us,E,ds,rfl,hd,Γ',hss,hds⟩ := shortest (show Γ.Nonempty from ⟨_,ho F hF⟩) ho hfull
    have hn := Finset.card_lt_card hss
    apply Reservation.Choice.relax (k := Γ'.card+k+1)
      (n := n+(us++E::ds).length) (μ := μ) _ (by omega)
      (fun _ => le_rfl) (fun _ => le_rfl)
    obtain ⟨l,hu,hv'⟩ := hv.divide
    obtain ⟨rfl,hvalid,_⟩ := hv'.bounds
    apply reserved_trial (l := E.last) hR
    · intro R hR hit
      have hdon : ∀ Y ∈ us, ∃ F ∈ E::ds, F.letter = Y.letter :=
        fun _ hY => hd _ (ho _ (List.mem_append_left _ hY))
      obtain ⟨vs,p,l,h₁,h₂,h₃⟩ := earlier_prefix h hD hu hv' hp hc hl hz hq hβ rfl hr ht hR
      intro i j z hw
      obtain ⟨i',j',hwin,hplan⟩ := h₃ i j z
        ((Nat.add_le_add_left (Scan.width_mono d (Nat.add_le_add_right
          (Nat.le_add_left k Γ'.card) z)) i).trans hw)
      have hclose := internal_return G A _ V T x us vs ds E p h₁ hv' (hit j') hdon h₂ hq
        (h.positive _) (h.cap _) hplan
      refine ⟨i',j',hwin,hclose.relax le_rfl ?_ le_rfl le_rfl⟩
      rw [Nat.add_mul]
      exact Nat.add_le_add_left ((by simp : (E::ds).length ≤ (us++E::ds).length).trans
        (Nat.le_mul_of_pos_right _ (h.positive _))) _
    intro R hR hmiss
    have hi : Visits G A a (E.last+1) (us++[E]) := hu.append (.cons hvalid (.nil _))
    rw [show us++E::ds = (us++[E])++ds by simp] at hv hp hc hl hz hq hr ht ⊢
    exact letter_miss h hD hv hp hc hl hz hq hβ rfl hr ht hi (by simp) hvalid.end_le hds
      (ih Γ' hss) hR hmiss

theorem gap_letters : GapLetters := by
  intro d P D a b L e r c w k n G A H Z T x cs μ R V h hD hab hv hp hc hl hq hz β hβ hr ht hR
  have h₁ := on_letters (Γ := Finset.univ) h hD hab hv hp hc
    (fun _ _ => Finset.mem_univ _) hl hq hz hβ hr ht R hR
  rw [Finset.card_univ] at h₁
  exact (h₁.widen hz (units_nonneg ..) (units_le hl)).relax le_rfl
    (fun _ => le_rfl) (fun _ => Nat.mul_le_mul_right _ (Nat.add_le_add_left hl _))

end VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR
