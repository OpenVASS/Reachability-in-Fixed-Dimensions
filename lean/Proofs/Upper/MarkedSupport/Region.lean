import Statements.MarkedSupport
import Proofs.Upper.CreditRates.Theorem

/-! Inheritance on both sides of a cut between fragments.
The stock shift and restriction of the old grant take
place before any of its shares are allocated. -/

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

theorem visits_silent (hg : cycleSpace G ≤ H) (hv : Visits G A a b cs) :
    (moves cs).sum ∈ silentSpace H A.waiting := by
  by_cases he : cs = []
  · simp [he]
  exact sum_mem_space (silent_offers hg (hv.source (hv.nonnil he)))

theorem split_roof (h : Roof T y (p++q) U) : Roof T y p U ∧ Roof T (y+p.sum) q U := by
  refine ⟨fun _ hu => h _ (List.prefix_append_of_prefix hu),?_⟩
  intro u hu
  have he := h (p++u) ((List.prefix_append_right_inj p).mpr hu)
  rwa [List.sum_append,← add_assoc] at he

theorem part_ready (h : Z.Ready G A V T y a b p J) (hi : a ≤ i) (hl : l ≤ b)
    (hx : x-y ∈ V) (hb : Budget Z.cone p q) :
    Z.Ready G A V T x i l q J := by
  simpa using h.portion (Finset.Subset.refl _) rfl hi hl hx hb zero_lt_one
    le_rfl (k := 1) (by simp) (M := J) (by simp)

namespace Region

theorem divide (h : Region G A (silentSpace H A.waiting) Z T x B U n J kinds funds
    a b y (u++v)) (hg : cycleSpace G ≤ H) :
    ∃ i, Region G A (silentSpace H A.waiting) Z T x B U n J kinds funds a i y u ∧
      Region G A (silentSpace H A.waiting) Z T x B U n J kinds funds i b
        (y+(moves (trail u)).sum) v := by
  obtain ⟨hs,hv,hp,hb,hl,hc,hr,hz,he,ht,hy,hw⟩ := h
  simp only [trail,List.map_append,moves_append,List.length_append] at hv hp hb hl hc hz he ht hy
  obtain ⟨i,h₁,h₂⟩ := hv.divide
  obtain ⟨p₁,p₂⟩ := hp.divide
  obtain ⟨b₁,b₂⟩ := hb.split
  have hshift := visits_silent hg h₁
  have hy' : (y+(moves (trail u)).sum)-x ∈ silentSpace H A.waiting := by
    rw [add_sub_right_comm]
    exact Submodule.add_mem _ hs hshift
  refine ⟨i,⟨hs,h₁,p₁,b₁,by omega,hc.left,hr.split.1,?_,he.first,first_travel ht,
    (split_roof hy).1,hw.sub (List.subset_append_left ..)⟩,
    hy',h₂,p₂,b₂,by omega,hc.right,hr.split.2,?_,he.last,last_travel ht,
    (split_roof hy).2,hw.sub (List.subset_append_right ..)⟩
  · exact part_ready hz le_rfl (Nat.sub_le_sub_right h₂.le _) (by simp)
      (omit_right (hc.right.total h₂))
  exact part_ready hz h₁.le le_rfl (by simpa using hshift) (omit_left (hc.left.total h₁))

theorem reassign (h : Region G A V Z T x B U n J kinds funds a b y w)
    {A' : Finset (Kind d P)} {funds' : List (Sponsor d P)}
    (hc : Covered V T x B A' funds' (fraction J) (creditSize J) w) :
    Region G A V Z T x B U n J A' funds' a b y w :=
  ⟨h.shift,h.visits,h.pools,h.blocks,h.length,h.cones,h.recorded,h.ready,h.paid,
    h.travel,h.roof,hc⟩

end Region

end VASS.Ordinary.Raw.Terminal.Redemption.Plain
