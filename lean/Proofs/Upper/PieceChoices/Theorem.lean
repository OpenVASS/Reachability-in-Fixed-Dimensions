import Proofs.Upper.PieceChoices.Join

/-! A proper subset of tests either loses rank or retains
the same restriction kernel. The first branch uses an ordinary
call. Only the second needs another reserved word. -/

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

theorem Entry.interval (h : Entry G A H Z P D L a b) (hz : Z'.width = Z.width)
    (ha : a ≤ i) (hb : l ≤ b) (hl : L ≤ X) : Entry G A H Z' P D X i l :=
  ⟨h.dim,h.visits,hz.trans_le h.width,h.size.trans hl,h.updates,h.small,
    h.graphs.sub ha (Nat.succ_le_succ hb)⟩

theorem one_share (hz : Z.Ready G A V T x a b p L) (hl : (L+1)*(N+1) ≤ X)
    (hsub : R ⊆ T) (hr : rankOn V R = rankOn V T) :
    (Z.part (1/(N+1:ℝ))).Ready G A V R x a b p X := by
  apply hz.portion hsub hr le_rfl le_rfl (by simp) (budget_iff.mpr le_rfl)
    (by positivity) (by rw [div_le_iff₀ (by positivity)]; simp) _ (hl.trans (Nat.le_succ _))
  simpa [Reservation.units] using (units_bound (L := N) (n := 1) le_rfl)

theorem piece_calls : PieceCalls := by
  intro d P D a b L N X r c f g u s w k o n G A H Z T x p α U μ R₀ V
    sc hD ho hrank hr hab hcom hcut hz hp hr₁ ht hw hn hl hα hU hfloor hlong ih
    h₁ h₂ hf hu hm hR
  have hL : L ≤ X :=
    (Nat.le_succ L).trans ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans hl)
  have hsc := scene_mono sc hL
  have hP := hD.visits.trans (hD.size.trans hL)
  have hs := hD.small.mono (hD.size.trans hL)
  apply piece_choices G A H Z T x p α U μ R₀ sc.space hab hcut hz hp hr₁ ht hw hn hm hR
  intro i l y q ha hi hb hc hz' hp' hx' ht' hq
  obtain ⟨cs,hv,hpo,hsub,hlen,rfl⟩ := hcom.slice ha hi (Nat.lt_succ_of_le hb) hc
  have hlen' := hlen.trans (Nat.succ_le_succ hL)
  rcases hq with hq|⟨S,hS,he⟩
  · have h := hfloor G A H (Z.part (1/(N+1:ℝ))) T y cs α R₀ hsc hs hrank hr hP hi
      hv hpo hlen' hp' (one_share hz' hl (Finset.Subset.refl _) rfl) hα hq
      (hx'.trans hU) (ht'.trans hU) hR
    exact h.relax h₁ hf fun _ => Nat.mul_le_mul_left _ (hf _)
  have hfund := (one_share hz' hl (Finset.Subset.refl _) rfl).funded
  have hpaid := hp'.sub hS.1
  rcases (rankOn_mono V hS.1).eq_or_lt with heq|hlt
  · apply restore_choice hfund.subset hS.1 heq he
    have hcard := Finset.card_lt_card hS
    exact ih hsc (hD.interval (Z' := Z.part (1/(N+1:ℝ))) rfl ha hb hL) (by omega) (by rw [heq];exact hr)
      hi hv hpo hsub hlen' hpaid (one_share hz' hl hS.1 heq)
  apply ordinary_choice hfund he
  have hafter : After r (rankOn H A.waiting) V S := by unfold After; omega
  intro i' l' z hw'
  obtain ⟨i'',l'',hwin,h⟩ := hlong G A H S y cs R₀ hsc hafter hP hi hv hpo hlen' hpaid hR
    i' l' z ((Nat.add_le_add_left (Scan.width_mono _ (Nat.add_le_add_right h₂ _)) _).trans hw')
  refine ⟨i'',l'',hwin,?_⟩
  rw [one_mul]
  exact h.relax le_rfl (hu _) (hu _) le_rfl

end VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR
