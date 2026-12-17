import Statements.CreditMarks
import Proofs.Upper.RepeatedGroups.Theorem

/-! A single later visit settles all requests of its kind.
The activation map excludes that kind on the next call. -/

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

theorem mem_active : τ ∈ active V T x B kinds Y ↔ τ ∈ kinds ∧ Request V T x B τ Y := by
  classical
  exact Finset.mem_filter

theorem Request.bound (h : Request V T x B τ Y) (hy : Y.entry-x ∈ V)
    (hp : ∀ i ∈ T, 0 ≤ Y.entry i) :
    charge V x τ ≤ B.small τ.2.1 0 := by
  have hrep : Represents V τ.1 (Y.entry - (1:ℝ) • x) :=
    ⟨_,hy,fun i _ => by simp⟩
  have he : gap V τ.1 Y.entry = gap V τ.1 x := by simpa using gap_move zero_lt_one hrep
  refine h.rating.le_gap.trans ?_
  rw [← he]
  exact (gap_mass (fun _ hi => hp _ (h.subset hi)) V).trans h.small

theorem Financed.add (h : Financed V T x funds δ L y F) (A : Sponsor d P) :
    Financed V T x (A::funds) δ L y F := by
  obtain ⟨R,hr,hg,hd⟩ := h
  refine ⟨R,hr,hg,hd.imp_right ?_⟩
  rintro ⟨he,B,hb,h⟩
  exact ⟨he,B,List.mem_cons_of_mem _ hb,h⟩

theorem assign_request : AssignRequest := by
  classical
  intro d P L V T x B D funds τ Y A δ ρ w hy ha hρ hρ' hl hcap hc Y' hY'
  rcases hc Y' hY' with h|⟨κ,hκ⟩
  · exact .inl (h.add A)
  obtain ⟨hk,hr⟩ := mem_active.mp hκ
  by_cases he : κ = τ
  · subst κ
    have hb := (mem_active.mp hy).2.bits.trans hr.bits.symm
    rw [← ha] at hb
    exact .inl ⟨τ.1,hr.subset,hr.free,.inr ⟨hr.drop.le,A,List.mem_cons_self,_,ρ,
      .of_equal hb,hr.rating,hρ,hρ',hl,hcap⟩⟩
  exact .inr ⟨κ,mem_active.mpr ⟨Finset.mem_erase.mpr ⟨he,hk⟩,hr⟩⟩

theorem Covered.sub (h : Covered V T x B kinds funds δ L w) (hu : u ⊆ w) :
    Covered V T x B kinds funds δ L u :=
  fun _ hi => h _ (hu hi)

theorem InOrder.lower {f : Stock d → Visit d P → Prop}
    (h : InOrder G A f y a b cs) (hi : i ≤ a) :
    InOrder G A f y i b cs := by
  cases h with
  | nil h => exact .nil (hi.trans h)
  | cons h hv hh hu => exact .cons (hi.trans h) hv hh hu

theorem Covered.inOrder (h : Covered V T x B kinds funds δ L w)
    (ha : Only (active V T x B kinds) ∅ w)
    (hr : Recorded y w) (hv : Visits G A a b (trail w)) :
    InOrder G A (Financed V T x funds δ L) y a b (trail w) := by
  induction w generalizing y a with
  | nil => exact .nil hv.le
  | cons Y w ih =>
    obtain ⟨rfl,hf,ht⟩ := hv.bounds
    have hs := List.tail_subset (Y::w)
    have hc := (h Y List.mem_cons_self).resolve_right (fun h' =>
      (Finset.not_nonempty_empty (h'.mono (ha Y List.mem_cons_self))))
    rw [hr.head] at hc
    have hu := ih (h.sub hs) (ha.part hs) hr.tail ht
    exact .cons le_rfl hf hc (hu.lower (Nat.le_succ _))

end VASS.Ordinary.Raw.Terminal.Redemption.Plain
