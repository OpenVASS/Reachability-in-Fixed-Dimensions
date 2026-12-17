import Statements.DonorRenewal
import Proofs.Upper.InitialRegion.Theorem

/-! The constants are unchanged by allocating a portion
of the outside reservation. Refined comparisons can use
the nominal entrance of any subsequent interval. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain
open Outer hiding price
open Outer.RankSelection Outer.Alphabet Greedy Greedy.Marks

variable {d P n a b c e h i j k l r L M X N : ℕ} {G : List (Arc d)}
    {A : Chunk d} {V H : Space d} {Z : Reservation d} {T R D S : Finset (Fin d)}
    {x y z : Stock d} {p q m : List (Stock d)} {F E : Visit d P}
    {cs ds fs : List (Visit d P)} {α β γ δ ε ρ σ : ℝ}
    {B : Thresholds} {C W : ℕ} {U₀ H₀ : ℝ} {i₀ : Fin d}
    {Ω : Finset (Letter d P)} {τ : Kind d P} {Λ : Finset (GapLabel d P)}
    {u v w t : List (View d P)} {Y Y' : View d P}
    {gs hs : List (List (View d P))} {tag : View d P → Finset (Kind d P)}
variable {kinds : Finset (Kind d P)} {funds : List (Sponsor d P)} {debt : Sponsor d P}
variable {k' n' h' M' c' o J : ℕ} {μ ν R₀ : ℕ → ℕ}
open Reservation (units units_le units_nonneg units_add units_bound scene_mono)
variable {g f s K : ℕ} {U : ℝ} {us es vs : List (View d P)}
variable {i' b' : ℕ} {us' : List (View d P)}
variable {t₀ : ℕ} {Z' : Reservation d}

theorem FirstRules.part (h : FirstRules G A H Z T B U β P L J N c r e f s g t₀ μ)
    (α : ℝ) :
    FirstRules G A H (Z.part α) T B U β P L J N c r e f s g t₀ μ := by
  have hd := h.trial.data
  have hs : SupportData G A H (Z.part α) T B U P (L+1) J N g :=
    ⟨hd.space,hd.nonempty,hd.rows,hd.parts,hd.size,hd.prices⟩
  have ht := h.trial
  exact ⟨⟨hs,ht.support,ht.scene,ht.small,ht.range,ht.index,ht.width,ht.joint,
    ht.ordinary,ht.increasing,ht.positive,ht.cap,ht.lower,ht.stored,ht.immediate⟩,
    h.initial,h.scene,h.width,h.rank,h.units,h.kinds,h.sizes,h.bands⟩

theorem Qualifies.shift (h : Qualifies V x F E) (hy : y-x ∈ V) : Qualifies V y F E := by
  refine ⟨h.1,?_⟩
  intro S i
  have hr : Represents V S (y - (1:ℝ) • x) := ⟨_,hy,fun _ _ => by simp⟩
  rw [gap_move zero_lt_one hr,one_mul]
  exact h.2 S i

theorem donor_list (hv : Visits G A a b ds)
    (hd : ∀ E ∈ cs, ∃ Y ∈ ds, Qualifies V x E Y) :
    ∃ funds, Donors ds funds ∧ Supplied V x funds cs := by
  obtain ⟨bs,hb⟩ := Donors.exists_of_visits hv
  refine ⟨bs,hb,?_⟩
  intro F hF
  obtain ⟨Y,hY,hq⟩ := hd F hF
  obtain ⟨A,hA,he,_⟩ := hb.find hY
  exact ⟨_,hA,by rw [he];exact hq⟩

theorem rank_floor_split (hf : RankFloor V T x (p++q) β) :
    RankFloor V T x p β ∧ RankFloor V T (x+p.sum) q β :=
  ⟨fun _ h he => first_floor (hf _ h he),fun _ h he => (hf _ h he).last⟩

theorem donor_renewal : DonorRenewal := by
  intro d P L J N c r e f s g t a b G A H Z T x B U β μ R cs ds F V ws
    h hv hp hc hl hz hq hf hm hd hR hit
  unfold ws at hv hp hc hl hz hq hf hm ⊢
  obtain ⟨i,hu,hv'⟩ := hv.divide
  obtain rfl := hv'.bounds.1
  obtain ⟨funds,hfund,hsup⟩ := donor_list hv' hd
  rw [moves_append] at hz hq hf hm
  rw [List.length_append] at hl
  have h₀ := hv'.le
  have hz' := part_ready hz le_rfl (show F.first-1 ≤ b by omega)
    (by simp : x-x ∈ V) (omit_right (hc.right.total hv'))
  have hm' : mass T x + (selectionCost t 3 1 L : ℝ)*travel T (moves cs) ≤ U :=
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (first_travel le_rfl)
      (Nat.cast_nonneg _))).trans hm
  obtain ⟨C,W,hB,hJ⟩ := h.bands
  obtain ⟨us,p,w,hp',he,hreg⟩ := h.initial G A H Z T x B cs funds U β h.scene h.width
    h.rank hu hp.divide.1 hc.left (by omega) hJ hz' hq.first hB (rank_floor_split hf).1
    hm' hsup
  have hw := scheduled_renewal G A H Z T x x B U μ R funds w h.trial h.units h.kinds hreg hR
  intro p₀ q₀ z hlen
  obtain ⟨i,l,hwin,hplan⟩ := hw p₀ q₀ z hlen
  rw [he] at hplan
  rw [← moves_append] at hq
  have hclose := donor_close G A Z V T x cs us ds F funds p _ hv' (hit l)
    (fun E hE => by
      obtain ⟨Y,hY,hq'⟩ := hd E hE
      exact ⟨Y,hY,hq'.1⟩) hfund hp' hq (h.trial.positive (R i)) (h.trial.cap _)
    (grant_nonneg _ _) ((grant_upper hreg.length).trans (by norm_num)) hplan
  refine ⟨i,l,hwin,hclose.relax le_rfl ?_ le_rfl le_rfl⟩
  rw [donorSites,Nat.add_mul _ (L+1) (μ (R i))]
  exact Nat.add_le_add_left ((Nat.le_add_left _ _).trans
    (hl.trans (Nat.le_mul_of_pos_right _ (h.trial.positive _)))) _

end VASS.Ordinary.Raw.Terminal.Redemption.Plain
