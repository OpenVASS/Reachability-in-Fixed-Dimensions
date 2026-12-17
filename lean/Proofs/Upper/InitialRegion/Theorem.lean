import Proofs.Upper.InitialRegion.Transfer

/-! The initial donors apply unchanged to all fragments.
The return to each donor is computed against the movements
of the input visits, before either kind of retention. -/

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

theorem initial_region : InitialRegion := by
  obtain ⟨e,hret⟩ := first_retention
  refine ⟨e,?_⟩
  intro d P L n a b J C W G A H Z T x B cs funds U β V
    sc hP hq hv hp hc hl hn hz hpaid hB hf hm hd
  obtain ⟨ds,p,hds,hp',hk,ht,he,hf',hcost⟩ :=
    hret G A H T x cs β sc hP hv hp hpaid hf
  obtain ⟨fs,hfs,hpo,ha,hr,hco,hbud⟩ := cut_offers G A ds sc.run hds hp'
  have hz' : Z.Ready G A V T x a (b-1) (moves fs) J :=
    part_ready (Kept.ready hk hc hz) le_rfl le_rfl (by simp)
      (change_budget hco.preserves (budget_iff.mpr le_rfl))
  have hp₁ := paid_coarsen hco he
  have hf₁ := cut_rank_floor hco hf'
  have hc₁ := (Kept.subcones hk hc).aligned ha
  have hd₁ : Supplied V x funds fs := ((show Supplied V x funds cs from hd).kept hk).aligned ha hbud
  have hn₁ : fs.length ≤ n := by rw [← ha.length,← hk.length_eq];exact hl
  have hm' : mass T x + travel Finset.univ (moves fs) ≤ U := by
    refine (add_le_add le_rfl ?_).trans hm
    exact (cut_travel hco _).trans hcost
  have hphys : travel Finset.univ (moves fs) ≤ U :=
    (le_add_of_nonneg_left (mass_nonneg (fun _ hi => hp₁.start hi))).trans hm'
  obtain ⟨qs,hqs,hpool,heq,hlen,hlb,hs⟩ :=
    visit_division G A T fs (B.high (d+1)) hfs hpo hr (hB.positive _).le
      (((travel_all T _).trans hphys).trans hB.cost)
  have hd₂ := hd₁.change (ds := qs) (fun _ h => (hs _ h).2.2)
  have hc₂ : Subcones Z.cone qs := by
    intro E hE
    obtain ⟨F,hF,hh,_⟩ := (hs E hE).2.2
    rw [← hh]
    exact hc₁ F hF
  obtain ⟨w,hw,rfl⟩ := view_exists x qs
  rw [← heq] at hf₁ hp₁ hz' hphys hm'
  have hmark := credit_marks (L := creditSize J) V T x B funds (fraction J) U β w hB
    (fraction.pos _).le hq hw hp₁ hf₁ (fun F hF => ⟨(hs F hF).1,hd₂ F hF⟩)
  have hlen' : w.length ≤ J := by
    rw [List.length_map] at hlen
    exact (hlen.trans (Nat.mul_le_mul_right _ hn₁)).trans hn
  exact ⟨fs,p,w,coarsen_changes ht ha hco,heq,by simp,hqs,hpool,hlb.mono hn₁,hlen',
    hc₂,hw,hz',hp₁,hphys,roof_of_travel hm',hmark⟩

end VASS.Ordinary.Raw.Terminal.Redemption.Plain
