import Proofs.Upper.DonorChoices.Failure

/-! The shortest complete suffix supplies every earlier
refined letter. The suffix after its first visit always
loses a letter, whether or not the test succeeds. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain
open Outer hiding price
open Outer.RankSelection Outer.Alphabet Greedy Greedy.Marks

variable {d P n a b c e h i j k l r L M X N : ℕ} {G : List (Arc d)}
    {A : Chunk d} {V H : Space d} {Z : Reservation d} {T R D S : Finset (Fin d)}
    {x y z : Stock d} {p q m : List (Stock d)} {F E : Visit d P}
    {cs ds fs : List (Visit d P)} {α β γ δ ε ρ σ : ℝ}
    {B : Thresholds} {C W : ℕ} {U₀ H₀ : ℝ} {i₀ : Fin d}
    {Ω Ω' : Finset (Mark d P)} {τ : Kind d P} {Λ : Finset (GapLabel d P)}
    {u v w t : List (View d P)} {Y Y' : View d P}
    {gs hs : List (List (View d P))} {tag : View d P → Finset (Kind d P)}
variable {kinds : Finset (Kind d P)} {funds : List (Sponsor d P)} {debt : Sponsor d P}
variable {k' n' h' M' c' o J : ℕ} {μ ν R₀ : ℕ → ℕ}
open Reservation (units units_le units_nonneg units_add units_bound scene_mono)
variable {g f s K : ℕ} {U : ℝ} {us es vs : List (View d P)}
variable {i' b' : ℕ} {us' : List (View d P)}
variable {t₀ : ℕ} {Z' : Reservation d}

theorem on_marks (h : FirstRules G A H Z T B U β P L J N c r e f s g t₀ μ) :
    OnMarks G A H Z T y U β L J N c r s t₀ μ Ω := by
  induction Ω using Finset.strongInductionOn with
  | _ Ω ih =>
    intro a b x cs V hx hab hv hp hc ho hl hz hq hf hm R hR
    by_cases hfull : Greedy.Full (mark V y) Ω cs
    case neg =>
      obtain ⟨Ω',hs,ho'⟩ := ho.smaller hfull
      exact (ih _ hs hx hab hv hp hc ho' hl hz hq hf hm R hR).relax
        (Nat.add_le_add_right (Finset.card_lt_card hs).le _) (fun _ => le_rfl) (fun _ => le_rfl)
    have hne : cs ≠ [] := by
      intro he
      subst cs
      have := end_eq hv (.nil _)
      omega
    have hpos := List.length_pos_of_ne_nil hne
    obtain ⟨F,hF⟩ := List.exists_mem_of_ne_nil _ hne
    obtain ⟨us,E,ds,rfl,hd,Ω',hss,hds⟩ := shortest (show Ω.Nonempty from ⟨_,ho F hF⟩) ho hfull
    have hn := Finset.card_lt_card hss
    apply Reservation.Choice.relax (k := Ω'.card+donorTests d P s N+1)
      (n := donorSites J N L + (us++E::ds).length) (μ := μ) _ (by omega)
      (fun _ => le_rfl) (fun _ => le_rfl)
    apply reserved_trial (l := E.last) hR
    · intro R hR hit
      have hdon : ∀ Y ∈ us, ∃ F ∈ E::ds, Qualifies V x Y F := by
        intro Y hY
        obtain ⟨F,hF,he⟩ := hd _ (ho _ (List.mem_append_left _ hY))
        exact ⟨F,hF,(Qualifies.of_equal he).shift hx⟩
      have hcost := (add_le_add (le_refl (mass T x))
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1))
          (travel_nonneg T (moves (us++E::ds))))).trans hm
      have h₁ := donor_renewal G A H _ T x B U β μ R us ds E
        (h.part (units L (us++E::ds).length)) hv hp hc hl
        ((hz.units hpos hl).mono h.sizes) hq hf hcost hdon hR hit
      exact h₁.relax (Nat.le_add_left ..) (fun _ => le_rfl)
        (fun _ => Nat.mul_le_mul_right _ (Nat.le_add_right ..))
    intro R hR hmiss
    obtain ⟨l,hu,hv'⟩ := hv.divide
    obtain ⟨rfl,hvalid,_⟩ := hv'.bounds
    have hi : Visits G A a (E.last+1) (us++[E]) := hu.append (.cons hvalid (.nil _))
    rw [show us++E::ds = (us++[E])++ds by simp] at hv hp hc hl hz hq hf hm ⊢
    exact donor_miss h hx hv hp hc hl hz hq hf hm hi (by simp) hvalid.end_le hds
      (ih Ω' hss) hR hmiss

theorem donor_choices : DonorChoices := by
  intro d P L J N c r e f s g t a b G A H Z T x B U β μ R cs V
    h hab hv hp hc hl hz hq hf hm hR
  have h₁ := on_marks (Ω := Finset.univ) (y := x) h (by simp : x-x ∈ V)
    hab hv hp hc (fun _ _ => Finset.mem_univ _) hl hz hq hf hm R hR
  rw [Finset.card_univ] at h₁
  exact (h₁.widen hz (units_nonneg ..) (units_le hl)).relax le_rfl
    (fun _ => le_rfl) (fun _ => Nat.mul_le_mul_right _ (Nat.add_le_add_left hl _))

end VASS.Ordinary.Raw.Terminal.Redemption.Plain
